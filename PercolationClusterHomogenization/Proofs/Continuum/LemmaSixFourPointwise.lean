import PercolationClusterHomogenization.Proofs.Continuum.CellMollification
import PercolationClusterHomogenization.Proofs.Continuum.CubeCellCover
import PercolationClusterHomogenization.Proofs.Continuum.DonorAnchorPath

/-!
# Lemma 6.4 (i) and (ii) on the continuum cube

The donor estimates control the value and derivative of the mollification
by the lattice gradient in the unit neighborhood and the open gradients
in neighboring cells at the boundary.
-/

open LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical

namespace Rigidity.Continuum

variable {d m : ℕ} {ω : Configuration d}

/-- The pointwise value and gradient estimates of Lemma 6.4 (i) and (ii)
for the mollified boundary datum of a resolved cube. -/
theorem mollifiedCubeDatum_pointwise_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {x : Vertex d}
    (hx : x ∈ (originCube d m).toIntegerCube.vertices) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedCube m) (hyx : ∀ i, |y i - (x i : ℝ)| ≤ 1 / 2) :
    let U := originCube d m
    let D := U.toIntegerCube.vertices
    let g := (partitionCoarseData hd hP U hU).coarsen u
    let w := cellMollification D (cubeDatum hd hP m hU u) ρ.toFun
    let A := ∑ z ∈ donorUnitVertices m x, gradNormIn (nearestNeighborGraph d) D g z
    let B := if x ∈ cubeLayer U.toIntegerCube 2 then donorBoundaryGradientSum ω m u x else 0
    |w y - g x| ≤ A + B ∧ ‖gradient w y‖ ≤ ρ.gradientSup * (A + B) := by
  let U := originCube d m
  let D := U.toIntegerCube.vertices
  let g := (partitionCoarseData hd hP U hU).coarsen u
  let A := ∑ z ∈ donorUnitVertices m x, gradNormIn (nearestNeighborGraph d) D g z
  let B := if x ∈ cubeLayer U.toIntegerCube 2 then donorBoundaryGradientSum ω m u x else 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _
  have hB : 0 ≤ B := by
    dsimp only [B]
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _
    · exact le_rfl
  have hcover : ∀ t ∈ Function.support ρ.toFun, ∃ z ∈ D, y - t ∈ unitCell z := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ :=
      exists_latticeCell_of_sub_mem_halfUnitBox m hy (ρ.tsupport_subset (subset_closure ht))
    exact ⟨z, hz, hzt⟩
  have hdonor : ∀ z ∈ D, (∀ i, |(z i : ℝ) - (x i : ℝ)| ≤ 1) →
      |cubeDatum hd hP m hU u z - g x| ≤ A + B := by
    intro z hz hzx
    have hzxi (i : Fin d) : |z i - x i| ≤ 1 := by exact_mod_cast hzx i
    exact boundaryInterpolation_le_donorSums_of_support hd hP hU u hx hz hzxi
      (fun hzB => donorAnchorSupport_of_near hd hP hU (cubeClusterBoundary_subset ω m hzB) hzxi)
  refine ⟨abs_cellMollification_sub_le_of_donors D _ ρ x y hyx hcover hdonor, ?_⟩
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    norm_fderiv_cellMollification_le_of_donors D _ ρ x y (add_nonneg hA hB) hyx hcover hdonor

end Rigidity.Continuum
