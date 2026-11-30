import PercolationClusterHomogenization.Proofs.Regularity.HarmonicCoarseningFixedMoments

/-!
# Rates for harmonic comparison in the normalized norm
-/

namespace Rigidity.Proofs.Regularity

/-- The fixed-moment coarsening bound preserves a positive decay power once a
quadratic homogenization estimate is available. -/
theorem le_mul_rpow_neg_of_sq_coarsening_bound {L D M H C K s a : ℝ}
    (hL : 1 ≤ L) (hM : 0 ≤ M) (hH : 0 ≤ H) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hs : 0 < 2 + s)
    (hHrate : H ^ 2 ≤ C * L ^ (-a))
    (hD : D ^ 2 ≤ K * ((L * M) ^ 2 * H ^ (4 / (2 + s)) + M ^ 2)) :
    let b := min (a / (2 + s)) 1
    D ≤ √(K * (C ^ (2 / (2 + s)) + 1)) * (L * M) * L ^ (-b) := by
  dsimp only
  let b := min (a / (2 + s)) 1
  have hL₀ := zero_lt_one.trans_le hL
  have hHH : H ^ (4 / (2 + s)) ≤ C ^ (2 / (2 + s)) * L ^ (-(2 * (a / (2 + s)))) := by
    have h := Real.rpow_le_rpow (sq_nonneg H) hHrate (show 0 ≤ 2 / (2 + s) by positivity)
    rw [← Real.rpow_natCast H, ← Real.rpow_mul hH,
      show ((2 : ℕ) : ℝ) * (2 / (2 + s)) = 4 / (2 + s) by push_cast; ring,
      Real.mul_rpow hC (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le] at h
    refine h.trans_eq ?_
    congr 2
    ring
  have hpow {t : ℝ} (hb : b ≤ t) : L ^ (-(2 * t)) ≤ (L ^ (-b)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
  have hHbound := hHH.trans (mul_le_mul_of_nonneg_left (hpow (min_le_left _ _)) (by positivity))
  have hMsq : M ^ 2 ≤ (L * M) ^ 2 * (L ^ (-b)) ^ 2 := by
    have he : M ^ 2 = (L * M) ^ 2 * L ^ (-(2 * (1 : ℝ))) := by
      norm_num
      rw [mul_pow]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (hpow (min_le_right _ _)) (sq_nonneg _)
  have hD' : D ^ 2 ≤ (√(K * (C ^ (2 / (2 + s)) + 1)) * (L * M) * L ^ (-b)) ^ 2 := by
    refine hD.trans ?_
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ K * (C ^ (2 / (2 + s)) + 1) by positivity)]
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hHbound (sq_nonneg (L * M))) hMsq) hK
    linarith only [h]
  exact le_of_sq_le_sq hD' (by positivity)

end Rigidity.Proofs.Regularity
