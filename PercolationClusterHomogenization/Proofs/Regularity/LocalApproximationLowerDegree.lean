import PercolationClusterHomogenization.Proofs.Regularity.BallExcess

/-!
# Local approximation after removing the highest homogeneous degree

A projection to a lower degree removes a function whose ball norm decays at the top degree.
This gives the sharp integer exponent from the preliminary estimate at the next degree.
-/

namespace Rigidity.Proofs.Regularity

variable {F : Type*} [AddCommGroup F]

/-- Project a preliminary degree-`j` approximation onto degree `j - 1` while retaining a
single approximant on the whole range of radii. -/
theorem exists_mem_forall_le_of_higher_degree_approximation (N : ℝ → AddGroupSeminorm F)
    (P Q : AddSubgroup F) (j : ℕ) {X R CV γ β K C : ℝ} (hX : 0 < X) (hXR : 2 * X ≤ R)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hC : 0 ≤ C) (hmono : RadiusMonotone N X R CV γ)
    (hTop : ∀ v ∈ Q, ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 →
      N r (v - w) ≤ C * (r / (R / 2)) ^ j * N (R / 2) v)
    (u : F) (hApprox : ∃ v ∈ Q, ∀ r, X ≤ r → r ≤ R / 2 →
      N r (u - v) ≤ K * (r / R) ^ ((j : ℝ) + β) * N R u) :
    ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 →
      N r (u - w) ≤ (K + C * 2 ^ j * (CV * 2 ^ γ + K)) * (r / R) ^ j * N R u := by
  obtain ⟨v, hv, hV⟩ := hApprox
  obtain ⟨w, hw, hW⟩ := hTop v hv
  have hR : 0 < R := by linarith
  have hhalf : X ≤ R / 2 := by linarith
  have hRatio : R / (R / 2) = 2 := by field_simp
  have hHalf := hmono u (R / 2) R hhalf (by linarith) le_rfl
  rw [hRatio] at hHalf
  have hSmall (r : ℝ) (hr : X ≤ r) (hrR : r ≤ R / 2) :
      N r (u - v) ≤ K * (r / R) ^ j * N R u := by
    have hr₀ := hX.trans_le hr
    have hbase : r / R ≤ 1 := (div_le_one hR).2 (by linarith)
    have hp : (r / R) ^ ((j : ℝ) + β) ≤ (r / R) ^ j := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by positivity) hbase hβ)
    exact (hV r hr hrR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) (apply_nonneg _ _))
  have hDiff : N (R / 2) (u - v) ≤ K * N R u := by
    have h := hSmall (R / 2) hhalf le_rfl
    have hp : (R / 2 / R) ^ j ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hR).2 (by linarith))
    exact h.trans (by
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) (apply_nonneg (N R) u)
      simpa only [mul_one] using h₁)
  have hVN : N (R / 2) v ≤ (CV * 2 ^ γ + K) * N R u := by
    have h := map_add_le_add (N (R / 2)) (v - u) u
    rw [sub_add_cancel, ← neg_sub u v, map_neg_eq_map] at h
    rw [add_mul]
    linarith only [h, hHalf, hDiff]
  refine ⟨w, hw, fun r hr hrR => ?_⟩
  have hr₀ := hX.trans_le hr
  have hz : r / (R / 2) = 2 * (r / R) := by field_simp
  have hW' := hW r hr hrR
  rw [hz, mul_pow] at hW'
  calc
    N r (u - w) = N r ((u - v) + (v - w)) := by rw [sub_add_sub_cancel]
    _ ≤ N r (u - v) + N r (v - w) := map_add_le_add _ _ _
    _ ≤ K * (r / R) ^ j * N R u +
        C * (2 ^ j * (r / R) ^ j) * ((CV * 2 ^ γ + K) * N R u) :=
      add_le_add (hSmall r hr hrR) (hW'.trans (mul_le_mul_of_nonneg_left hVN (by positivity)))
    _ = _ := by ring


end Rigidity.Proofs.Regularity
