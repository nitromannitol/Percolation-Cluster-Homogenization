import PercolationClusterHomogenization.Proofs.Conductance.RestrictQuadEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.PolynomialBoundaryRate

/-!
# A rate for the boundary variation of a weighted cluster Dirichlet solution

The weighted version of `PolynomialBoundaryRate`: the boundary error `cubeBoundaryError` does not
involve the conductances, and `cubeBoundaryError_le` bounds it by the unit Dirichlet energy, which
is at most `λ⁻¹` times the weighted one (`cubeForm_le_inv_lam_mul_envForm`). The constant of the
unit statement acquires the factor `λ⁻¹` in its last term.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- With partition cells of side at most S and S raised to the power 2d+1 at most the
side of U, the boundary error is bounded by a dimension-dependent constant times
the Lipschitz constant, the volume and the inverse of S; with conductances the last term of the
constant carries `d λ⁻¹` in place of `d`. -/
theorem envCubeBoundaryError_le_of_lipschitz_energy (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {n : ℕ} (hSize : PartitionSizeLe (openEdges a) U n)
    (hScale : ((3 : ℝ) ^ n) ^ (2 * d + 1) ≤ 3 ^ U.scale)
    (v : CubeFun (openEdges a) U) {Λ : ℝ} (hΛ : 0 < Λ)
    (hB : envForm a (crossingClusterVertices (openEdges a) U) v v ≤
      (d : ℝ) * Λ ^ 2 * ((3 : ℝ) ^ U.scale) ^ d) :
    cubeBoundaryError (openEdges a) U (fun _ => Λ) v ≤
      (2 * (d : ℝ) ^ 2 + 8 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 + d * (lam : ℝ)⁻¹) *
        Λ * ((3 : ℝ) ^ U.scale) ^ d / (3 : ℝ) ^ n := by
  let S : ℝ := (3 : ℝ) ^ n
  let R : ℝ := (3 : ℝ) ^ U.scale
  let M := marginSizeSum (openEdges a) U
  let W := ∑ x ∈ crossingClusterVertices (openEdges a) U, cubeBoundaryWeight (openEdges a) U x ^ 2
  let F := faceSizeSum (openEdges a) U
  have hS : 0 < S := by dsimp [S]; positivity
  have hS₁ : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hR : 0 < R := by dsimp [R]; positivity
  have hd₁ : 1 ≤ d := hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs₂ : S ^ 2 ≤ R :=
    (pow_le_pow_right₀ hS₁ (show 2 ≤ 2 * d + 1 by omega)).trans hScale
  have hRpow : R * R ^ (d - 1) = R ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd₁]
  have hW : W ≤ 4 * d * M := by
    calc
      _ ≤ ∑ x ∈ U.toIntegerCube.vertices, cubeBoundaryWeight (openEdges a) U x ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ x ∈ U.toIntegerCube.vertices, 4 * d * ∑ i : Fin d,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (2 * (d - 1)) *
           (if (U.margin x i : ℝ) <
              TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x then 1 else 0) :=
        sum_le_sum fun x _ => cubeBoundaryWeight_sq_le hP U x
      _ = _ := by rw [show M = marginSizeSum (openEdges a) U from rfl, marginSizeSum, mul_sum]
  have hFmul : F * S ≤ 2 * d * R ^ d := by
    calc
      _ ≤ (2 * d * S * R ^ (d - 1)) * S :=
        mul_le_mul_of_nonneg_right (faceSizeSum_le_of_sizeLe hSize) hS.le
      _ = 2 * d * (S ^ 2 * R ^ (d - 1)) := by ring
      _ ≤ 2 * d * (R * R ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs₂ (by positivity)) (by positivity)
      _ = _ := by rw [hRpow]
  have hM' : M ≤ 4 * d * Real.exp 1 * S ^ (2 * (d - 1) + 1) * R ^ (d - 1) := by
    calc
      _ ≤ S ^ (2 * (d - 1)) * (d * (Real.exp 1 * (2 * R ^ (d - 1) * (S + 1)))) :=
        marginSizeSum_le_of_sizeLe hSize
      _ ≤ S ^ (2 * (d - 1)) * (d * (Real.exp 1 * (2 * R ^ (d - 1) * (2 * S)))) := by
        gcongr
        linarith only [hS₁]
      _ = _ := by rw [pow_succ]; ring
  have hWmul : W * S ^ 2 ≤ 16 * (d : ℝ) ^ 2 * Real.exp 1 * R ^ d := by
    calc
      _ ≤ 4 * d * (4 * d * Real.exp 1 * S ^ (2 * (d - 1) + 1) * R ^ (d - 1)) * S ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hW.trans (mul_le_mul_of_nonneg_left hM' (by positivity))) (sq_nonneg _)
      _ = 16 * (d : ℝ) ^ 2 * Real.exp 1 * (S ^ (2 * d + 1) * R ^ (d - 1)) := by
        rw [show 2 * d + 1 = (2 * (d - 1) + 1) + 2 by omega, pow_add]
        ring
      _ ≤ 16 * (d : ℝ) ^ 2 * Real.exp 1 * (R * R ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScale (by positivity))
          (by positivity)
      _ = _ := by rw [hRpow]
  let τ := (S * Λ)⁻¹
  have hτ : 0 < τ := inv_pos.mpr (mul_pos hS hΛ)
  have h := cubeBoundaryError_le hd hP hU (fun _ => Λ) v hτ
  have hFace :
      (∑ i : Fin d, (∑ x ∈ U.toIntegerCube.upperFace i,
            (∑ j : Fin d, |Λ|) * 3 ^ (partitionCube (openEdges a) x).scale +
          ∑ x ∈ U.toIntegerCube.lowerFace i,
            (∑ j : Fin d, |Λ|) * 3 ^ (partitionCube (openEdges a) x).scale)) = d * Λ * F := by
    simp only [abs_of_pos hΛ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show F = faceSizeSum (openEdges a) U from rfl, faceSizeSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun x _ => by rw [stoppingSize_goodCubes_eq hP x]
    · exact sum_congr rfl fun x _ => by rw [stoppingSize_goodCubes_eq hP x]
  have hFace' : d * Λ * F ≤ 2 * (d : ℝ) ^ 2 * Λ * R ^ d / S := by
    have hf := (le_div_iff₀ hS).2 hFmul
    refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (d : ℝ) * Λ)).trans_eq ?_
    ring
  have hWeight' : 3 ^ d * W / τ ≤ 16 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 * Λ * R ^ d / S := by
    have hw := (le_div_iff₀ (sq_pos_of_pos hS)).2 hWmul
    dsimp [τ]
    rw [div_inv_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ (3 : ℝ) ^ d)) (mul_nonneg hS.le hΛ.le)
    refine h₁.trans_eq ?_
    field_simp [hS.ne']
  have hc : cubeForm (openEdges a) U v v ≤ (lam : ℝ)⁻¹ * ((d : ℝ) * Λ ^ 2 * R ^ d) :=
    (cubeForm_le_inv_lam_mul_envForm a U v).trans
      (mul_le_mul_of_nonneg_left hB (inv_nonneg.2 lam.2.1.le))
  have hEnergy' : τ * (2 * cubeForm (openEdges a) U v v) ≤ 2 * d * (lam : ℝ)⁻¹ * Λ * R ^ d / S := by
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) hτ.le
    refine hb.trans_eq ?_
    dsimp [τ]
    field_simp [hS.ne', hΛ.ne']
  have h' : cubeBoundaryError (openEdges a) U (fun _ => Λ) v ≤ d * Λ * F +
      (3 ^ d * W / τ + τ * (2 * cubeForm (openEdges a) U v v)) / 2 := by
    rw [hFace] at h
    exact h
  change cubeBoundaryError (openEdges a) U (fun _ => Λ) v ≤ _ * Λ * R ^ d / S
  calc
    _ ≤ 2 * (d : ℝ) ^ 2 * Λ * R ^ d / S +
        (16 * 3 ^ d * (d : ℝ) ^ 2 * Real.exp 1 * Λ * R ^ d / S +
          2 * d * (lam : ℝ)⁻¹ * Λ * R ^ d / S) / 2 :=
      h'.trans (add_le_add hFace'
        (div_le_div_of_nonneg_right (add_le_add hWeight' hEnergy') (by norm_num)))
    _ = _ := by ring

end Rigidity.Conductance
