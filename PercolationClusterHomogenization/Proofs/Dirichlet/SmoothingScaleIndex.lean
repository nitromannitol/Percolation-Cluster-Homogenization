import PercolationClusterHomogenization.Proofs.Dirichlet.ChainSums

/-!
# Scale separation for the moving average
-/

namespace Rigidity.Dirichlet

/-- The scale of the moving average leaves a fraction of the side that decays at
a dimension-dependent power. -/
def smoothingScaleIndex (d m : ℕ) : ℕ :=
  m - (m / (256 * d) + 1)

/-- The samples fit inside the parent, dominate squared tile size, and the
loss from using the parent gradient moment is bounded by a small tile power. -/
theorem smoothingScaleIndex_bounds {d m : ℕ} (hd : 2 ≤ d) (hm : 16 ≤ m) :
    let n := smoothingScaleIndex d m
    let k := (m + 8) / 8
    2 * k ≤ n ∧ n + 1 ≤ m ∧ 3 ^ n + 2 ≤ (3 : ℕ) ^ m ∧
      (((3 : ℝ) ^ (m + 1)) / (3 : ℝ) ^ n) ^ d ≤
        (3 : ℝ) ^ (2 * d) * ((3 : ℝ) ^ k) ^ (1 / 16 : ℝ) := by
  dsimp only
  let n := smoothingScaleIndex d m
  let k := (m + 8) / 8
  let b := m / (256 * d)
  have hdiv : b * (256 * d) ≤ m := Nat.div_mul_le_self _ _
  have hb4 : 4 * b ≤ m := by
    calc 4 * b = b * 4 := Nat.mul_comm _ _
      _ ≤ b * (256 * d) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := hdiv
  have hn₀ : n + (b + 1) = m := by
    change m - (b + 1) + (b + 1) = m
    omega
  have hk₀ : 8 * k ≤ m + 8 := by dsimp [k]; omega
  have hk₁ : m + 1 ≤ 8 * k := by dsimp [k]; omega
  have hk : 2 * k ≤ n := by omega
  have hn : n + 1 ≤ m := by omega
  have hside : (3 : ℕ) ^ n + 2 ≤ 3 ^ m := by
    have hp : (3 : ℕ) ^ (n + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ] at hp
    have hp' : 1 ≤ (3 : ℕ) ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  refine ⟨hk, hn, hside, ?_⟩
  have hbd : 256 * (b * d) ≤ 8 * k := by
    calc 256 * (b * d) = b * (256 * d) := by ring
      _ ≤ m := hdiv
      _ ≤ _ := by omega
  have hbd' : (b : ℝ) * d ≤ (k : ℝ) * (1 / 16) := by
    have h : (256 : ℝ) * ((b : ℝ) * d) ≤ 8 * (k : ℝ) := by exact_mod_cast hbd
    have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith only [h, hkR]
  have hr : (3 : ℝ) ^ (m + 1) / (3 : ℝ) ^ n = (3 : ℝ) ^ (b + 2) := by
    rw [show m + 1 = (b + 2) + n by omega, pow_add, mul_div_cancel_right₀ _ (by positivity)]
  change ((3 : ℝ) ^ (m + 1) / (3 : ℝ) ^ n) ^ d ≤
    (3 : ℝ) ^ (2 * d) * ((3 : ℝ) ^ k) ^ (1 / 16 : ℝ)
  rw [hr, pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm ((3 : ℝ) ^ (b * d))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
  simpa only [Nat.cast_mul] using hbd'

end Rigidity.Dirichlet
