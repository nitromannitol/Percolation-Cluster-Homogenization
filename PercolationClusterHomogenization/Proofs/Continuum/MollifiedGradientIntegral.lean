import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientComparison
import PercolationClusterHomogenization.Proofs.Continuum.LemmaSixFourLp

/-!
# Integral bound for the mollified boundary gradient

The unit-cell cover transfers the forward-edge power sum of the boundary datum
to the gradient of its mollification on the continuum cube.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical

namespace Rigidity.Continuum

variable {d m : ℕ} {ω : Configuration d}

/-- The gradient power of the mollified boundary datum is integrable and is
bounded by the unit-neighborhood sums of the lattice gradient powers. -/
theorem integral_gradient_mollifiedCubeDatum_rpow_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {s : ℝ} (hs : 1 ≤ s) :
    let D := (originCube d m).toIntegerCube.vertices
    let f := cubeDatum hd hP m hU u
    let w := cellMollification D f ρ.toFun
    IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
      (∫ y in closedCube m, ‖gradient w y‖ ^ s) ≤
        ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) *
          ∑ x ∈ D, ∑ z ∈ donorUnitVertices m x,
            gradNormIn (nearestNeighborGraph d) D f z ^ s := by
  let D := (originCube d m).toIntegerCube.vertices
  let f := cubeDatum hd hP m hU u
  let w := cellMollification D f ρ.toFun
  let μ := volume.restrict (closedCube (d := d) m)
  let c := ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1)
  let b (x : Vertex d) := c * ∑ z ∈ donorUnitVertices m x,
    gradNormIn (nearestNeighborGraph d) D f z ^ s
  let a (x : Vertex d) := (unitCell x).indicator (fun _ => b x)
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg ρ.gradientSup_nonneg _) (by positivity)
  have hb (x : Vertex d) : 0 ≤ b x := by
    exact mul_nonneg hc (Finset.sum_nonneg fun z _ =>
      Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _)
  have ha (x : Vertex d) : Integrable (a x) := by
    dsimp only [a]
    rw [integrable_indicator_iff (measurableSet_unitCell x)]
    exact integrableOn_const (by rw [volume_unitCell x]; exact ENNReal.one_ne_top)
  have hnonneg (x : Vertex d) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ a x y := by
    dsimp only [a]
    by_cases hy : y ∈ unitCell x
    · rw [Set.indicator_of_mem hy]
      exact hb x
    · rw [Set.indicator_of_notMem hy]
  have hdom : Integrable (fun y => ∑ x ∈ D, a x y) μ :=
    (integrable_finsetSum D (fun x _ => ha x)).integrableOn
  have hcont : Continuous (fun y => ‖gradient w y‖ ^ s) := by
    have hder : Continuous (fun y => ‖fderiv ℝ w y‖ ^ s) :=
      (Real.continuous_rpow_const (by linarith)).comp
        ((contDiff_cellMollification D f ρ.smooth ρ.compactSupport).continuous_fderiv
          (by simp)).norm
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hder
  have hpoint : ∀ᵐ y ∂μ, ‖gradient w y‖ ^ s ≤ ∑ x ∈ D, a x y := by
    filter_upwards [ae_restrict_mem (measurableSet_closedCube (d := d) m)] with y hy
    obtain ⟨x, hx, hxy⟩ := exists_latticeCell_of_sub_mem_halfUnitBox m hy
      (show (0 : EuclideanSpace ℝ (Fin d)) ∈ halfUnitBox by intro i; simp)
    have hxy' : y ∈ unitCell x := by
      change ∀ i, (x i : ℝ) - 1 / 2 < y i ∧ y i ≤ (x i : ℝ) + 1 / 2
      simpa only [sub_zero] using hxy
    have hyx (i : Fin d) : |y i - (x i : ℝ)| ≤ 1 / 2 := by
      have h := hxy' i
      rw [abs_le]
      constructor <;> linarith
    have hp := norm_gradient_mollifiedCubeDatum_rpow_le hd hP hU u ρ hx hy hyx hs
    have hcard : ((donorUnitVertices m x).card : ℝ) ≤ (3 : ℝ) ^ d := by
      exact_mod_cast card_donorUnitVertices_le m x
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith : 0 ≤ s - 1)
    have hsum : 0 ≤ ∑ z ∈ donorUnitVertices m x,
        gradNormIn (nearestNeighborGraph d) D f z ^ s :=
      Finset.sum_nonneg fun z _ => Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _
    have hlocal : ‖gradient w y‖ ^ s ≤ b x := by
      refine hp.trans ?_
      dsimp only [b, c]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ρ.gradientSup_nonneg _)) hsum
    refine hlocal.trans ?_
    calc b x = a x y := by simp only [a, Set.indicator_of_mem hxy']
      _ ≤ ∑ z ∈ D, a z y := Finset.single_le_sum (fun z _ => hnonneg z y) hx
  have hi : Integrable (fun y => ‖gradient w y‖ ^ s) μ :=
    hdom.mono_nonneg hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hpoint
  refine ⟨hi, (integral_mono_ae hi hdom hpoint).trans ?_⟩
  have hint : Integrable (fun y => ∑ x ∈ D, a x y) :=
    integrable_finsetSum D fun x _ => ha x
  have hle := integral_mono_measure (Measure.restrict_le_self : μ ≤ volume)
    (Filter.Eventually.of_forall fun y => Finset.sum_nonneg fun x _ => hnonneg x y) hint
  refine hle.trans_eq ?_
  rw [integral_finsetSum D (fun x _ => ha x)]
  have he (x : Vertex d) : (∫ y, a x y) = b x := by
    dsimp only [a]
    rw [integral_indicator_const _ (measurableSet_unitCell x), measureReal_def, volume_unitCell]
    simp only [ENNReal.toReal_one, one_smul]
  simp only [he, b, c, Finset.mul_sum, D, f]

/-- The continuum gradient power is bounded by the forward-edge power sum
of the boundary datum, with a constant depending only on the dimension,
the exponent and the mollifying kernel. -/
theorem integral_gradient_mollifiedCubeDatum_rpow_le_edges (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {s : ℝ} (hs : 1 ≤ s) :
    let D := (originCube d m).toIntegerCube.vertices
    let f := cubeDatum hd hP m hU u
    let w := cellMollification D f ρ.toFun
    IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
      (∫ y in closedCube m, ‖gradient w y‖ ^ s) ≤
        (ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
          (2 * (2 * (d : ℝ)) ^ (s - 1))) *
            ∑ x ∈ D, ∑ j : Fin d, (if x + LatticeProb.unit j ∈ D then
              |f (x + LatticeProb.unit j) - f x| ^ s else 0) := by
  let D := (originCube d m).toIntegerCube.vertices
  let f := cubeDatum hd hP m hU u
  let w := cellMollification D f ρ.toFun
  let g (z : Vertex d) := gradNormIn (nearestNeighborGraph d) D f z ^ s
  let c := ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1)
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg ρ.gradientSup_nonneg _) (by positivity)
  have hg (z : Vertex d) : 0 ≤ g z := Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _
  have ⟨hi, hI⟩ := integral_gradient_mollifiedCubeDatum_rpow_le hd hP hU u ρ hs
  have hN := sum_donorUnitVertices_le m g hg
  have hG := sum_gradNormIn_cubeDatum_rpow_le hd hP hU u hs
  refine ⟨hi, hI.trans ?_⟩
  calc
    _ ≤ c * ((3 : ℝ) ^ d * ∑ z ∈ D, g z) := mul_le_mul_of_nonneg_left hN hc
    _ ≤ c * ((3 : ℝ) ^ d * ((2 * (2 * (d : ℝ)) ^ (s - 1)) *
        ∑ x ∈ D, ∑ j : Fin d, (if x + LatticeProb.unit j ∈ D then
          |f (x + LatticeProb.unit j) - f x| ^ s else 0))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity)) hc
    _ = _ := by ring

end Rigidity.Continuum
