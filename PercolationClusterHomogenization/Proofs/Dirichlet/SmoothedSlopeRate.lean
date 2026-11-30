import PercolationClusterHomogenization.Proofs.Dirichlet.ChainSums

/-!
# Decay of the subquadratic slope error
-/

namespace Rigidity.Dirichlet

/-- The block of tiles leaves out a fraction at most (d/K) when the
sample side is at least the square of the tile side. -/
theorem one_sub_pow_tile_ratio_le {K N : ℝ} (hK : 1 ≤ K) (hNK : K ^ 2 ≤ N) (d : ℕ) :
    1 - (1 - K / N) ^ d ≤ (d : ℝ) / K := by
  have hK0 : 0 < K := by linarith
  have hN0 : 0 < N := (sq_pos_of_pos hK0).trans_le hNK
  have hKN : K ≤ N := (by nlinarith only [hK, sq_nonneg (K - 1)] : K ≤ K ^ 2).trans hNK
  have hKdiv : K / N ≤ 1 / K := by
    rw [div_le_div_iff₀ hN0 hK0, one_mul, ← sq]
    exact hNK
  have h0 : 0 ≤ 1 - K / N := sub_nonneg.2 ((div_le_one hN0).2 hKN)
  have h1 : 1 - K / N ≤ 1 := sub_le_self _ (div_nonneg hK0.le hN0.le)
  have hp : (1 - K / N) ^ d ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 d
  have h := abs_pow_sub_pow_le (1 : ℝ) (1 - K / N) d
  rw [one_pow, abs_of_nonneg (sub_nonneg.2 hp), abs_one, abs_of_nonneg h0,
    max_eq_left h1, one_pow, mul_one, sub_sub_cancel, abs_of_nonneg (div_nonneg hK0.le hN0.le)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hKdiv (Nat.cast_nonneg _)).trans_eq (by ring))

/-- The squared slope defect, including the reciprocal Young parameter,
still decays geometrically when the local datum moment grows as (K^{1/16}). -/
theorem subquadratic_slope_error_le {d : ℕ} (hd : 0 < d) {K r t F A M σ : ℝ}
    (hK : 1 ≤ K) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hdef : 1 - r ^ d ≤ (d : ℝ) / K)
    (ht : 3 / 2 ≤ t) (hF : 0 ≤ F) (hA : 0 ≤ A) (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hFM : F ≤ A * K ^ (1 / 16 : ℝ) * M ^ t) :
    let β := (1 - r ^ d) ^ (1 - 1 / t) + (1 / K) ^ (1 - 1 / t)
    (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 / K ^ (-(1 / 4 : ℝ)) ≤
      (d : ℝ) * σ * ((d : ℝ) + 1) ^ 2 * A ^ (2 / t) * M ^ 2 * K ^ (-(1 / 4 : ℝ)) := by
  dsimp only
  let a := 1 - 1 / t
  let β := (1 - r ^ d) ^ a + (1 / K) ^ a
  have hK0 : 0 < K := by linarith
  have ht0 : 0 < t := by linarith
  have ha : 1 / 3 ≤ a := by
    dsimp [a]
    have h := (div_le_iff₀ ht0).2 (show (1 : ℝ) ≤ 2 / 3 * t by linarith)
    linarith
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith [one_div_nonneg.mpr ht0.le]
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdef₀ : 0 ≤ 1 - r ^ d := sub_nonneg.2 (by simpa using pow_le_pow_left₀ hr hr1 d)
  have hβ₀ : 0 ≤ β := add_nonneg (Real.rpow_nonneg hdef₀ _) (Real.rpow_nonneg (by positivity) _)
  have hβ : β ≤ ((d : ℝ) + 1) * K ^ (-(1 / 3 : ℝ)) := by
    have hD' : (d : ℝ) ^ a ≤ d := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD ha₁
    have hK' := rpow_neg_le_rpow_neg hK ha
    have he : (1 / K) ^ a = K ^ (-a) := by rw [one_div, Real.inv_rpow hK0.le, Real.rpow_neg hK0.le]
    have hp : (1 - r ^ d) ^ a ≤ (d : ℝ) * K ^ (-(1 / 3 : ℝ)) := by
      refine (Real.rpow_le_rpow hdef₀ hdef (by linarith only [ha])).trans ?_
      rw [Real.div_rpow (Nat.cast_nonneg _) hK0.le, div_eq_mul_inv, ← Real.rpow_neg hK0.le]
      exact mul_le_mul hD' hK' (by positivity) (Nat.cast_nonneg _)
    calc β ≤ (d : ℝ) * K ^ (-(1 / 3 : ℝ)) + K ^ (-(1 / 3 : ℝ)) :=
      add_le_add hp (by rwa [he])
      _ = _ := by ring
  have hβsq : β ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * K ^ (-(2 / 3 : ℝ)) := by
    refine (pow_le_pow_left₀ hβ₀ hβ 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (K ^ (-(1 / 3 : ℝ))) (2 : ℕ), ← Real.rpow_mul hK0.le]
    norm_num
  have hFsq : (F ^ (1 / t)) ^ 2 ≤ A ^ (2 / t) * K ^ (1 / 8 : ℝ) * M ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF, one_div_mul_eq_div]
    push_cast
    refine (Real.rpow_le_rpow hF hFM (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _),
      Real.mul_rpow hA (Real.rpow_nonneg hK0.le _), ← Real.rpow_mul hM,
      show t * (2 / t) = 2 by field_simp, Real.rpow_two, ← Real.rpow_mul hK0.le]
    gcongr
    have h : 2 / t ≤ 2 := (div_le_iff₀ ht0).2 (by linarith)
    linarith
  change (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 / K ^ (-(1 / 4 : ℝ)) ≤ _
  have hmul := mul_le_mul hβsq hFsq (sq_nonneg _) (by positivity)
  rw [mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmul (show 0 ≤ (d : ℝ) * σ by positivity)) (by positivity)).trans ?_
  have hpow : K ^ (-(2 / 3 : ℝ)) * K ^ (1 / 8 : ℝ) / K ^ (-(1 / 4 : ℝ)) ≤
      K ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hK0, ← Real.rpow_sub hK0]
    exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  calc
    _ = (d : ℝ) * σ * ((d : ℝ) + 1) ^ 2 * A ^ (2 / t) * M ^ 2 *
        (K ^ (-(2 / 3 : ℝ)) * K ^ (1 / 8 : ℝ) / K ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end Rigidity.Dirichlet
