import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientIntegral
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralDatumBounds

/-!
# Partition moment bound for the mollified gradient

The normalized lattice edge estimate and the cell integral comparison bound the
continuum gradient by the open-gradient moment of the original datum.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical

namespace Rigidity.Continuum

variable {d m : ℕ} {ω : Configuration d}

/-- A pair of partition moments controls the normalized power integral of the
gradient of the mollified boundary datum. -/
theorem normalized_integral_gradient_mollifiedCubeDatum_rpow_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {s p H : ℝ} (hs : 1 ≤ s) (hsp : s < p)
    (hmom3 : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ ((s * d - 1) * (p / (p - s)))) /
        ((3 : ℝ) ^ m) ^ d ≤ H)
    (hmom2 : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ ((s * d) * (p / (p - s)) + d)) /
        ((3 : ℝ) ^ m) ^ d ≤ H) :
    let D := (originCube d m).toIntegerCube.vertices
    let w := cellMollification D (cubeDatum hd hP m hU u) ρ.toFun
    IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
      (∫ y in closedCube m, ‖gradient w y‖ ^ s) / ((3 : ℝ) ^ m) ^ d ≤
        (ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
          (2 * (2 * (d : ℝ)) ^ (s - 1)) * cubeDatumConst d s p H) *
            cubeGradNorm ω m p u ^ s := by
  let C := ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
    (2 * (2 * (d : ℝ)) ^ (s - 1))
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ρ.gradientSup_nonneg _)
      (by positivity)) (by positivity)) (by positivity)
  have hV : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  have ⟨hi, hI⟩ := integral_gradient_mollifiedCubeDatum_rpow_le_edges hd hP hU u ρ hs
  have hE := sum_abs_grad_cubeDatum_rpow_div_le hd hP hU hs hsp hmom3 hmom2 u
  refine ⟨hi, ?_⟩
  calc
    _ ≤ (C * (∑ x ∈ (originCube d m).toIntegerCube.vertices, ∑ j : Fin d,
        (if x + LatticeProb.unit j ∈ (originCube d m).toIntegerCube.vertices then
          |cubeDatum hd hP m hU u (x + LatticeProb.unit j) - cubeDatum hd hP m hU u x| ^ s
        else 0))) / ((3 : ℝ) ^ m) ^ d := div_le_div_of_nonneg_right hI hV.le
    _ = C * ((∑ x ∈ (originCube d m).toIntegerCube.vertices, ∑ j : Fin d,
        (if x + LatticeProb.unit j ∈ (originCube d m).toIntegerCube.vertices then
          |cubeDatum hd hP m hU u (x + LatticeProb.unit j) - cubeDatum hd hP m hU u x| ^ s
        else 0)) / ((3 : ℝ) ^ m) ^ d) := by ring
    _ ≤ C * (cubeDatumConst d s p H * cubeGradNorm ω m p u ^ s) :=
      mul_le_mul_of_nonneg_left hE hC
    _ = _ := by ring

/-- The normalized gradient norm is bounded by the open-gradient norm under
the partition moment hypotheses. -/
theorem normalized_gradient_mollifiedCubeDatum_le (hd : 0 < d)
    (hP : PartitionEvent ω) (hU : PartitionResolved ω (originCube d m))
    (u : Vertex d → ℝ) (ρ : CellKernel d) {s p H : ℝ}
    (hs : 1 ≤ s) (hsp : s < p) (hH : 1 ≤ H)
    (hmom3 : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ ((s * d - 1) * (p / (p - s)))) /
        ((3 : ℝ) ^ m) ^ d ≤ H)
    (hmom2 : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ ((s * d) * (p / (p - s)) + d)) /
        ((3 : ℝ) ^ m) ^ d ≤ H) :
    let D := (originCube d m).toIntegerCube.vertices
    let w := cellMollification D (cubeDatum hd hP m hU u) ρ.toFun
    IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
      ((∫ y in closedCube m, ‖gradient w y‖ ^ s) / ((3 : ℝ) ^ m) ^ d) ^ (1 / s) ≤
        (ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
          (2 * (2 * (d : ℝ)) ^ (s - 1)) * cubeDatumConst d s p H) ^ (1 / s) *
            cubeGradNorm ω m p u := by
  have hs0 : 0 < s := by linarith
  have h2 := cubeConstTwo_nonneg d
  have h3 := cubeConstThree_nonneg d
  have hH0 : 0 ≤ H := by linarith
  have hρ := ρ.gradientSup_nonneg
  have hcoeff : 0 ≤ ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
      (2 * (2 * (d : ℝ)) ^ (s - 1)) * cubeDatumConst d s p H := by
    unfold cubeDatumConst
    positivity
  have ⟨hi, hbound⟩ :=
    normalized_integral_gradient_mollifiedCubeDatum_rpow_le hd hP hU u ρ hs hsp hmom3 hmom2
  have hleft : 0 ≤ (∫ y in closedCube m,
      ‖gradient (cellMollification (originCube d m).toIntegerCube.vertices
        (cubeDatum hd hP m hU u) ρ.toFun) y‖ ^ s) / ((3 : ℝ) ^ m) ^ d := by
    apply div_nonneg
    · exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    · positivity
  have h := Real.rpow_le_rpow hleft hbound (by positivity : 0 ≤ 1 / s)
  refine ⟨hi, h.trans_eq ?_⟩
  rw [Real.mul_rpow hcoeff (Real.rpow_nonneg (cubeGradNorm_nonneg _ _ _ _) _),
    ← Real.rpow_mul (cubeGradNorm_nonneg _ _ _ _), mul_one_div_cancel hs0.ne', Real.rpow_one]

end Rigidity.Continuum
