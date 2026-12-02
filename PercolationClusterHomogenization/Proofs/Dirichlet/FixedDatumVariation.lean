import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDatumEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralTheoremOne

/-!
# First moment of the anchored gradient
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The fixed datum partition moment also controls the first moment of the
anchored gradient on interior edges. -/
theorem sum_interior_anchor_grad_le_of_fixed_datum_moment (hd : 2 ≤ d) (hP : PartitionEvent ω)
    {m : ℕ} (hU : PartitionResolved ω ⟨m, 0⟩) (u : Vertex d → ℝ) (B : Finset (Vertex d))
    (hB : ∀ y ∈ B, y ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube ∧
      ∀ j : Fin d, y + unit j ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
    {CM M : ℝ} (hCM : 0 ≤ CM)
    (hmom : (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ (datumPartitionMomentOrder d : ℝ)) /
        ((3 : ℝ) ^ m) ^ d ≤ CM)
    (hM : cubeGradNorm ω m 2 u ≤ M) :
    (∑ y ∈ B, ∑ j : Fin d, |u (partitionAnchor ω (y + unit j)) - u (partitionAnchor ω y)|) ≤
      cubeDatumConst d 1 2 CM * ((3 : ℝ) ^ m) ^ d * M := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 3 * (d : ℝ) ≤ datumPartitionMomentOrder d := by
    unfold datumPartitionMomentOrder
    push_cast
    nlinarith only [hdR, sq_nonneg ((d : ℝ) - 1)]
  have hbound (a : ℝ) (ha : a ≤ 3 * (d : ℝ)) :
      (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
        ((3 : ℝ) ^ (partitionCube ω x).scale) ^ a) / ((3 : ℝ) ^ m) ^ d ≤ CM := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)).trans hmom
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (ha.trans hD)
  have h₁ : (1 * (d : ℝ) - 1) * (2 / (2 - 1)) ≤ 3 * d := by norm_num; linarith
  have h₂ : (1 * (d : ℝ)) * (2 / (2 - 1)) + d ≤ 3 * d := by ring_nf; exact le_rfl
  have hnorm := sum_abs_grad_cubeDatum_rpow_div_le (by omega : 0 < d) hP hU
    (s := 1) (p' := 2) le_rfl (by norm_num) (hbound _ h₁) (hbound _ h₂) u
  have hnorm' : innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
      (cubeDatum (by omega) hP m hU u) 1 / ((3 : ℝ) ^ m) ^ d ≤ cubeDatumConst d 1 2 CM * M := by
    change innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube
      (cubeDatum (by omega) hP m hU u) 1 / ((3 : ℝ) ^ m) ^ d ≤ _ at hnorm
    rw [Real.rpow_one] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left hM (cubeDatumConst_nonneg hCM))
  have hg := sum_interior_anchor_grad_rpow_le (by omega : 0 < d) hP hU u B hB 1
  simp only [Real.rpow_one] at hg
  have := (div_le_iff₀ (show 0 < ((3 : ℝ) ^ m) ^ d by positivity)).1 hnorm'
  exact hg.trans (this.trans_eq (by ring))

end Rigidity.Dirichlet
