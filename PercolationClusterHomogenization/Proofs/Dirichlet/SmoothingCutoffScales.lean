import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingScaleIndex

/-!
# Side ratios for smoothing and the cutoff layer
-/

namespace Rigidity.Dirichlet

/-- Removing one plus the integer part of a small fraction of the scale gives
the corresponding power of the side, up to a factor of three. -/
theorem three_pow_sub_div_bounds {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) :
    let t := m - (m / a + 1)
    let L := (3 : ℝ) ^ m
    let η := 1 / (a : ℝ)
    L ^ (1 - η) / 3 ≤ (3 : ℝ) ^ t ∧
      (3 : ℝ) ^ t ≤ L ^ (1 - η) ∧
      (3 : ℝ) ^ t / L ≤ L ^ (-η) := by
  dsimp only
  let b := m / a
  let t := m - (b + 1)
  have ha₀ : 0 < a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
  have hb : b < m := Nat.div_lt_self (by omega) (by omega)
  have ht : t + (b + 1) = m := Nat.sub_add_cancel (by omega)
  have hl : b * a ≤ m := Nat.div_mul_le_self m a
  have hu : m < (b + 1) * a := by
    have h := Nat.mod_lt m ha₀
    have he := Nat.mod_add_div m a
    change m % a + a * b = m at he
    rw [Nat.add_mul, Nat.mul_comm b a, Nat.one_mul]
    omega
  have hlR : (b : ℝ) * a ≤ m := by exact_mod_cast hl
  have huR : (m : ℝ) ≤ ((b : ℝ) + 1) * a := by exact_mod_cast hu.le
  have h₁ : (b : ℝ) ≤ (m : ℝ) / a := (le_div_iff₀ haR).2 hlR
  have h₂ : (m : ℝ) / a ≤ (b : ℝ) + 1 := (div_le_iff₀ haR).2 huR
  have htR : (t : ℝ) + ((b : ℝ) + 1) = m := by exact_mod_cast ht
  have he : ((3 : ℝ) ^ m) ^ (1 - 1 / (a : ℝ)) = (3 : ℝ) ^ ((m : ℝ) - m / a) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  change _ ≤ (3 : ℝ) ^ t ∧ (3 : ℝ) ^ t ≤ _ ∧ _
  rw [he]
  have hlo : (3 : ℝ) ^ ((m : ℝ) - m / a) / 3 ≤ (3 : ℝ) ^ t := by
    rw [← Real.rpow_sub_one (by norm_num : (3 : ℝ) ≠ 0), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hhi : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ ((m : ℝ) - m / a) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨hlo, hhi, ?_⟩
  have hr := div_le_div_of_nonneg_right hhi (show 0 ≤ (3 : ℝ) ^ m by positivity)
  rw [← he, sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one] at hr
  simpa only [mul_div_cancel_left₀ _ (show (3 : ℝ) ^ m ≠ 0 by positivity)] using hr

/-- The cutoff side is chosen larger than the smoothing side so that dividing
the squared mismatch by the squared cutoff width preserves power decay. -/
def smoothingCutoffIndex (d m : ℕ) : ℕ :=
  m - (m / (1024 * d * (2 * d + 1)) + 1)

/-- The smoothing side, cutoff width, and two tile sizes satisfy the power
separations used in the partial Dirichlet comparison. -/
theorem smoothingCutoffIndex_bounds {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    let L := (3 : ℝ) ^ m
    let N := (3 : ℝ) ^ smoothingScaleIndex d m
    let r := (3 : ℝ) ^ smoothingCutoffIndex d m
    let η := 1 / (256 * (d : ℝ))
    let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
    N / L ≤ L ^ (-η) ∧ L ^ (1 - ζ) / 3 ≤ r ∧
      r ≤ L ∧ (r + 1) / L ≤ 2 * L ^ (-ζ) ∧
      L ^ 2 / r ^ 2 * (N / L) ^ (1 / (2 * (d : ℝ) + 1)) ≤ 9 * L ^ (-2 * ζ) := by
  dsimp only
  let L := (3 : ℝ) ^ m
  let N := (3 : ℝ) ^ smoothingScaleIndex d m
  let r := (3 : ℝ) ^ smoothingCutoffIndex d m
  let η := 1 / (256 * (d : ℝ))
  let θ := 1 / (2 * (d : ℝ) + 1)
  let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hN : 0 < N := by dsimp [N]; positivity
  have hr₁ : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζeq : η * θ = 4 * ζ := by dsimp [η, θ, ζ]; field_simp; ring
  have hηrate : N / L ≤ L ^ (-η) := by
    simpa only [smoothingScaleIndex, N, L, η, Nat.cast_mul, Nat.cast_ofNat] using
      (three_pow_sub_div_bounds (a := 256 * d) (by omega) hm).2.2
  have ha : 2 ≤ 1024 * d * (2 * d + 1) :=
    (show 2 ≤ 1024 * d by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hSc := three_pow_sub_div_bounds (a := 1024 * d * (2 * d + 1)) ha hm
  have hra : L ^ (1 - ζ) / 3 ≤ r := by
    simpa only [smoothingCutoffIndex, r, L, ζ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] using hSc.1
  have hrb : r / L ≤ L ^ (-ζ) := by
    simpa only [smoothingCutoffIndex, r, L, ζ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] using hSc.2.2
  have hrL : r ≤ L := by
    apply (div_le_one hL).1
    exact hrb.trans (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (neg_nonpos.2 hζ.le))
  have hrlayer : (r + 1) / L ≤ 2 * L ^ (-ζ) := by
    refine (div_le_div_of_nonneg_right (show r + 1 ≤ 2 * r by linarith) hL.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hrb (by norm_num)
  refine ⟨hηrate, hra, hrL, hrlayer, ?_⟩
  have hLr : L / r ≤ 3 * L ^ ζ := by
    apply (div_le_iff₀ hr).2
    calc
      L = (3 * L ^ ζ) * (L ^ (1 - ζ) / 3) := by
        rw [mul_assoc, ← mul_div_assoc, ← Real.rpow_add hL,
          show ζ + (1 - ζ) = 1 by ring, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hra (by positivity)
  have hθrate := Real.rpow_le_rpow (div_nonneg hN.le hL.le) hηrate (show 0 ≤ θ by dsimp [θ]; positivity)
  rw [← Real.rpow_mul hL.le, neg_mul, hζeq] at hθrate
  rw [← div_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hLr 2) hθrate (by positivity)
    (by positivity)).trans_eq ?_
  calc
    _ = 9 * ((L ^ ζ) ^ (2 : ℕ) * L ^ (-(4 * ζ))) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast (L ^ ζ), ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
      congr 2
      push_cast
      ring

end Rigidity.Dirichlet
