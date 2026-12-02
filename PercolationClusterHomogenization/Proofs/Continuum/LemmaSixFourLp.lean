import PercolationClusterHomogenization.Proofs.Continuum.CellKernelWeights
import PercolationClusterHomogenization.Proofs.Continuum.MollifiedLp
import PercolationClusterHomogenization.Proofs.Continuum.BoundaryDatumLp
import PercolationClusterHomogenization.Proofs.Continuum.CubeCellCover
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralLemmaSixTwo

/-!
# Lemma 6.4 (iv) for the mollified boundary datum

On the continuum cube, the cell weights form a partition of unity
and have integrals at most one. Jensen's inequality therefore transfers
the mean-zero lattice estimate to the mollification.
-/

open MeasureTheory LatticeProb.Percolation
open Rigidity.Dirichlet Rigidity.External Rigidity.Percolation

namespace Rigidity.Continuum

variable {d : ℕ}

/-- The continuum cube is measurable. -/
theorem measurableSet_closedCube (m : ℕ) : MeasurableSet (closedCube (d := d) m) := by
  have hset : closedCube (d := d) m =
      ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | |y i| ≤ ((3 : ℝ) ^ m - 1) / 2} := by
    ext y
    simp only [closedCube, Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  apply MeasurableSet.iInter
  intro i
  have h : Continuous (fun y : EuclideanSpace ℝ (Fin d) => |y i|) := by fun_prop
  exact measurableSet_le h.measurable measurable_const

/-- At every point of the source cube, the kernel sees only cells indexed by the lattice cube. -/
theorem donorCellCover_closedCube (m : ℕ) (ρ : CellKernel d) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedCube m) :
    DonorCellCover (originCube d m).toIntegerCube.vertices ρ.toFun y := by
  apply donorCellCover_of_exists
  intro x hx
  have ht : y - x ∈ halfUnitBox := ρ.tsupport_subset (subset_closure (Function.mem_support.2 hx))
  obtain ⟨z, hz, hzCell⟩ := exists_latticeCell_of_sub_mem_halfUnitBox m hy ht
  exact ⟨z, hz, by simpa only [unitCell, Set.mem_setOf_eq, sub_sub_cancel] using hzCell⟩

/-- Mollification on the source cube contracts the normalized power norm
of the lattice datum for all exponents at least one. -/
theorem normalized_cellMollification_rpow_le (m : ℕ) (ρ : CellKernel d) (f : Vertex d → ℝ)
    {s : ℝ} (hs : 1 ≤ s) :
    let D := (originCube d m).toIntegerCube.vertices
    IntegrableOn (fun y => |cellMollification D f ρ.toFun y| ^ s) (closedCube m) ∧
      ((∫ y in closedCube m, |cellMollification D f ρ.toFun y| ^ s) / D.card) ^ (1 / s) ≤
        ((∑ z ∈ D, |f z| ^ s) / D.card) ^ (1 / s) := by
  dsimp only
  let D := (originCube d m).toIntegerCube.vertices
  let μ := volume.restrict (closedCube (d := d) m)
  have hμ : ∀ᵐ y ∂μ, y ∈ closedCube m := ae_restrict_mem (measurableSet_closedCube m)
  have hnonneg : ∀ᵐ y ∂μ, ∀ z ∈ D, 0 ≤ cellKernelWeight z ρ.toFun y :=
    Filter.Eventually.of_forall fun y z _ => cellKernelWeight_nonneg z ρ.nonneg y
  have hsum : ∀ᵐ y ∂μ, ∑ z ∈ D, cellKernelWeight z ρ.toFun y = 1 := by
    filter_upwards [hμ] with y hy
    exact sum_cellKernelWeight_eq_one D ρ.smooth.continuous ρ.compactSupport ρ.integral_one y
      (donorCellCover_closedCube m ρ hy)
  have h := normalized_integral_abs_sum_mul_rpow_le μ D (fun z => cellKernelWeight z ρ.toFun) f hs
    (fun z _ => integrableOn_cellKernelWeight z ρ.smooth.continuous ρ.compactSupport _)
    hnonneg hsum (fun z _ => setIntegral_cellKernelWeight_le_one z ρ.smooth.continuous
      ρ.compactSupport ρ.nonneg ρ.integral_one _)
  have he (y : EuclideanSpace ℝ (Fin d)) :
      ∑ z ∈ D, cellKernelWeight z ρ.toFun y * f z = cellMollification D f ρ.toFun y := by
    rw [cellMollification_eq_sum_cellKernelWeight D f ρ.smooth.continuous ρ.compactSupport y]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  simpa only [he, D, μ, IntegrableOn] using h

/-- **Armstrong–Dario, Lemma 6.4 (iv)**, with the partition moment on the resolved cube.
The constant is common to the whole exponent interval and independent of the
configuration, scale, kernel and lattice datum. -/
theorem exists_normalized_mollifiedBoundaryDatum_le_of_partitionMoment
    (hd : 2 ≤ d) {p H : ℝ} (hp : 2 < p) (hH : 1 ≤ H) :
    let q := (p + 2) / 2
    let τ := q * d * (p / (p - q)) + d
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (ω : Configuration d) (hP : PartitionEvent ω) (m : ℕ)
        (hU : PartitionResolved ω (originCube d m)) (u : Vertex d → ℝ)
        (_hmean : ∑ x ∈ (originCube d m).toIntegerCube.vertices, u (partitionAnchor ω x) = 0)
        (_hmoment : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
          ((3 : ℝ) ^ (partitionCube ω x).scale) ^ τ) / (3 : ℝ) ^ (d * m) ≤ H)
        (ρ : CellKernel d) {s : ℝ}, 2 ≤ s → s ≤ q →
        let U := originCube d m
        let w := cellMollification U.toIntegerCube.vertices
          (boundaryInterpolation (partitionCoarseData (by omega : 0 < d) hP U hU)
            (cubeClusterBoundary ω m) u) ρ.toFun
        IntegrableOn (fun y => |w y| ^ s) (closedCube m) ∧
          ((∫ y in closedCube m, |w y| ^ s) / (3 : ℝ) ^ (d * m)) ^ (1 / s) ≤
          K * (3 : ℝ) ^ m *
            ((∑ z ∈ crossingClusterVertices ω U,
              gradNormIn (openGraph ω) (crossingClusterVertices ω U) u z ^ p) /
              (3 : ℝ) ^ (d * m)) ^ (1 / p) := by
  dsimp only
  have hd0 : 0 < d := by omega
  obtain ⟨K, hK, hfinite⟩ := exists_normalized_boundaryInterpolation_rpow_le_of_partitionMoment hd0 hp hH
  refine ⟨K, hK, ?_⟩
  intro ω hP m hU u hmean hmoment ρ s hs hsq
  let U := originCube d m
  have hside : (U.toIntegerCube.size : ℝ) = (3 : ℝ) ^ m := by
    change (((3 : ℕ) ^ m : ℕ) : ℝ) = (3 : ℝ) ^ m
    norm_cast
  have hcard : (U.toIntegerCube.vertices.card : ℝ) = (3 : ℝ) ^ (d * m) := by
    rw [U.card_toIntegerCube_vertices]
    unfold TriadicCube.latticeVolume
    change ((3 : ℝ) ^ m) ^ d = (3 : ℝ) ^ (d * m)
    rw [← pow_mul, Nat.mul_comm]
  rw [← hcard] at hmoment ⊢
  have hf := hfinite ω hP U hU (cubeClusterBoundary_subset ω m) u hmean hmoment hs hsq
  rw [hside] at hf
  have hJ := normalized_cellMollification_rpow_le m ρ
    (boundaryInterpolation (partitionCoarseData hd0 hP U hU) (cubeClusterBoundary ω m) u)
    (show 1 ≤ s by linarith)
  exact ⟨hJ.1, hJ.2.trans hf⟩

end Rigidity.Continuum
