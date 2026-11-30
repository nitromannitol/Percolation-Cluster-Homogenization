import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Triadic cube sizes with scales in an arithmetic progression
-/

namespace Rigidity.Dirichlet

/-- There is a multiple of J whose triadic side is between 27r and 27·3^J r. -/
theorem exists_triadic_scale_mul_between {J : ℕ} (hJ : 0 < J) {r : ℝ} (hr : 1 ≤ r) :
    ∃ n : ℕ, 0 < n ∧ 27 * r ≤ (3 : ℝ) ^ (J * n) ∧
      (3 : ℝ) ^ (J * n) < 27 * (3 : ℝ) ^ J * r := by
  let a : ℝ := (3 : ℝ) ^ J
  have ha : 1 < a := one_lt_pow₀ (by norm_num) hJ.ne'
  have ex : ∃ n : ℕ, 27 * r ≤ a ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (27 * r) ha
    exact ⟨n, hn.le⟩
  let n := Nat.find ex
  have hn : 27 * r ≤ a ^ n := Nat.find_spec ex
  have hn₀ : 0 < n := by
    by_contra hne
    have hz : n = 0 := by omega
    rw [hz, pow_zero] at hn
    linarith
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlt : a ^ k < 27 * r := lt_of_not_ge (Nat.find_min ex (by omega : k < n))
  have hUpper : a ^ n < 27 * a * r := by
    rw [hk, pow_succ]
    exact (mul_lt_mul_of_pos_right hlt (zero_lt_one.trans ha)).trans_eq (by ring)
  exact ⟨n, hn₀, by simpa only [a, ← pow_mul] using hn,
    by simpa only [a, ← pow_mul] using hUpper⟩

end Rigidity.Dirichlet
