import PercolationClusterHomogenization.Proofs.Regularity.BallExcess

/-!
# Norm comparison and growth for a space of polynomial lifts
-/

namespace Rigidity.Proofs.Regularity

universe u v

variable {P F : Type*} [AddCommGroup F]

/-- If the polynomial norm is comparable to the norm of its restriction, a relative
lifting error gives two-sided norm comparison at all sufficiently large radii.
The minimum radius depends only on the constants in the comparisons. -/
theorem exists_lift_norm_comparison {L CU CL δ : ℝ}
    (hL : 0 ≤ L) (_hCU : 0 ≤ CU) (hCL : 0 < CL) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {P : Type u} {F : Type v} [AddCommGroup F]
      (N : ℝ → AddGroupSeminorm F) (A : ℝ → P → ℝ) (restrict lift : P → F) (X : ℝ), 1 ≤ X →
      (∀ r p, X ≤ r → 0 ≤ A r p) →
      (∀ r p, X ≤ r → N r (restrict p) ≤ CU * A r p) →
      (∀ r p, X ≤ r → A r p ≤ CL * N r (restrict p)) →
      (∀ r p, X ≤ r → N r (lift p - restrict p) ≤ L * r ^ (-δ) * A r p) →
      ∀ r p, B * X ≤ r → N r (lift p) ≤ (CU + L) * A r p ∧
        A r p ≤ (2 * CL) * N r (lift p) := by
  let B := max 1 ((2 * CL * L) ^ (1 / δ))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  intro P F _ N A restrict lift X hX hA hup hlower hErr r p hr
  have hXr : X ≤ r := (le_mul_of_one_le_left (zero_le_one.trans hX) hB).trans hr
  have hr₁ := hX.trans hXr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hBr : B ≤ r := (le_mul_of_one_le_right (zero_le_one.trans hB) hX).trans hr
  have hSmall : CL * L * r ^ (-δ) ≤ 1 / 2 := by
    have hs := Real.rpow_le_rpow
      (Real.rpow_nonneg (by positivity : 0 ≤ 2 * CL * L) (1 / δ))
      ((le_max_right 1 ((2 * CL * L) ^ (1 / δ))).trans hBr) hδ.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at hs
    rw [Real.rpow_neg hr₀.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr₀ _)]
    linarith only [hs]
  have hδr : r ^ (-δ) ≤ 1 := by
    rw [← Real.rpow_zero r]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)
  have h₁ := map_add_le_add (N r) (lift p - restrict p) (restrict p)
  rw [sub_add_cancel] at h₁
  have h₂ := map_add_le_add (N r) (restrict p - lift p) (lift p)
  rw [sub_add_cancel, ← neg_sub (lift p) (restrict p), map_neg_eq_map] at h₂
  constructor
  · have hBound : L * r ^ (-δ) * A r p ≤ L * A r p := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδr hL) (hA r p hXr)
    calc
      _ ≤ N r (lift p - restrict p) + N r (restrict p) := h₁
      _ ≤ L * A r p + CU * A r p := add_le_add ((hErr r p hXr).trans hBound) (hup r p hXr)
      _ = _ := by ring
  · have hN := (hlower r p hXr).trans (mul_le_mul_of_nonneg_left h₂ hCL.le)
    have hE := mul_le_mul_of_nonneg_left (hErr r p hXr) hCL.le
    have hS := mul_le_mul_of_nonneg_right hSmall (hA r p hXr)
    nlinarith only [hN, hE, hS]

/-- The target norm of a lifted polynomial has the same power growth as the continuum
polynomial norm on the radii where the two norms are comparable. -/
theorem lift_norm_growth (N : ℝ → AddGroupSeminorm F) (A : ℝ → P → ℝ) (lift : P → F)
    (k : ℕ) {X CU CL CG : ℝ} (hX : 0 < X)
    (hCU : 0 ≤ CU) (hCG : 0 ≤ CG)
    (hNorm : ∀ r p, X ≤ r → N r (lift p) ≤ CU * A r p ∧ A r p ≤ CL * N r (lift p))
    (hGrowth : ∀ s r p, X ≤ s → s ≤ r → A r p ≤ CG * (r / s) ^ k * A s p) :
    ∀ s r p, X ≤ s → s ≤ r → N r (lift p) ≤
      (CU * CG * CL) * (r / s) ^ k * N s (lift p) := by
  intro s r p hs hrs
  have hs₀ := hX.trans_le hs
  have hr₀ := hs₀.trans_le hrs
  calc
    _ ≤ CU * A r p := (hNorm r p (hs.trans hrs)).1
    _ ≤ CU * (CG * (r / s) ^ k * A s p) :=
      mul_le_mul_of_nonneg_left (hGrowth s r p hs hrs) hCU
    _ ≤ CU * (CG * (r / s) ^ k * (CL * N s (lift p))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hNorm s p hs).2 (by positivity)) hCU
    _ = _ := by ring

end Rigidity.Proofs.Regularity
