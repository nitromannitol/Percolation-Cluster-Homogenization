import PercolationClusterHomogenization.Proofs.Regularity.BallExcess
import Mathlib.Tactic

/-!
# Radius comparisons for excess decay

Harmonic excess decay gives the comparison between successive polynomial spaces.
A deterministic enlargement of the minimal radius can be absorbed into the
constant in the excess estimate.
-/

namespace Rigidity.Proofs.Regularity

/-- Harmonic excess decay implies the successive-degree comparison when the higher-degree
polynomials belong to the harmonic class. -/
theorem HarmonicRegularity.polynomialComparison {F : Type*} [AddCommGroup F]
    {N : ℝ → AddGroupSeminorm F} {P Q : AddSubgroup F} {Abar : ℝ → Set F}
    {k : ℕ} {X R CH CV γ : ℝ} (hreg : HarmonicRegularity N Abar P k X R CH)
    (hX : 0 < X) (hCV : 0 ≤ CV) (hγ : 0 ≤ γ) (hmono : RadiusMonotone N X R CV γ)
    (hmem : ∀ w ∈ Q, ∀ r ≤ R, w ∈ Abar r) :
    PolynomialComparison N P Q (k + 1) X R (max CH (CV * (2 : ℝ) ^ γ * 2 ^ (k + 1))) := by
  intro w hw s r hs hsr hr
  have hs0 : 0 < s := hX.trans_le hs
  have hr0 : 0 < r := hs0.trans_le hsr
  have hD := ballExcess_nonneg N P r w
  have hpow : 0 ≤ (s / r) ^ (k + 1) := by positivity
  by_cases hsmall : s ≤ r / 2
  · exact (hreg r hr w (hmem w hw r hr) s hs hsmall).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow) hD)
  · have hratio : r / s ≤ 2 := by rw [div_le_iff₀ hs0]; linarith only [lt_of_not_ge hsmall]
    have hratio' : 1 ≤ 2 * (s / r) := by
      rw [← mul_div_assoc, le_div_iff₀ hr0]
      linarith only [lt_of_not_ge hsmall]
    have h1 : (r / s) ^ γ ≤ (2 : ℝ) ^ γ :=
      Real.rpow_le_rpow (by positivity) hratio hγ
    have h2 : 1 ≤ (2 : ℝ) ^ (k + 1) * (s / r) ^ (k + 1) := by
      rw [← mul_pow]
      exact one_le_pow₀ hratio'
    calc
      _ ≤ CV * (r / s) ^ γ * ballExcess N P r w :=
        ballExcess_le_of_radiusMonotone N P hCV hmono hs hsr hr hs0 w
      _ ≤ CV * (2 : ℝ) ^ γ * ballExcess N P r w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCV) hD
      _ ≤ (CV * (2 : ℝ) ^ γ * ballExcess N P r w) * (2 ^ (k + 1) * (s / r) ^ (k + 1)) :=
        le_mul_of_one_le_right (by positivity) h2
      _ = (CV * (2 : ℝ) ^ γ * 2 ^ (k + 1)) * (s / r) ^ (k + 1) * ballExcess N P r w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow) hD

/-- A deterministic enlargement of the minimum radius can be absorbed into the excess
decay constant. -/
theorem excessDecay_of_enlarged_scale (D : ℝ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    {γ δ X c C R r V : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hX : 0 < X) (hc : 1 ≤ c) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hD : ∀ t : ℝ, 0 ≤ D t)
    (hmono : ∀ {s t : ℝ}, 0 < s → s ≤ t → D s ≤ (t / s) ^ γ * D t)
    (hdecay : 2 * (c * X) ≤ R → ∀ {t : ℝ}, c * X ≤ t → t ≤ R / 2 →
      D t ≤ C * (t / R) ^ j * D R + C * t ^ (-δ) * (t / R) * V)
    (hrX : X ≤ r) (hrR : r ≤ R / 2) :
    let K := (2 * c) ^ γ * (2 * c) ^ j * max C 1
    D r ≤ K * (r / R) ^ j * D R + K * r ^ (-δ) * (r / R) * V := by
  dsimp only
  have hr : 0 < r := hX.trans_le hrX
  have hR : 0 < R := by linarith only [hrR, hr]
  have hc0 : 0 ≤ c := by linarith only [hc]
  have h2c : 1 ≤ 2 * c := by linarith only [hc]
  have hpow : c ≤ (2 * c) ^ j := by
    calc
      c ≤ 2 * c := by linarith only [hc]
      _ = (2 * c) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h2c hj
  let P := (2 * c) ^ j
  let Q := (2 * c) ^ γ
  let K := Q * P * max C 1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hrR' : r ≤ R := by linarith only [hrR, hR]
  change D r ≤ K * (r / R) ^ j * D R + K * r ^ (-δ) * (r / R) * V
  by_cases hlarge : 2 * (c * X) ≤ R
  · let ρ := max r (c * X)
    have hrρ : r ≤ ρ := le_max_left _ _
    have hρX : c * X ≤ ρ := le_max_right _ _
    have hρR : ρ ≤ R / 2 := max_le hrR (by linarith only [hlarge])
    have hρ : 0 < ρ := hr.trans_le hrρ
    have hρr : ρ / r ≤ c := by
      rw [div_le_iff₀ hr]
      exact max_le (le_mul_of_one_le_left hr.le hc) (mul_le_mul_of_nonneg_left hrX hc0)
    have hratio : ρ / r ≤ 2 * c := hρr.trans (by linarith only [hc])
    have hQρ : (ρ / r) ^ γ ≤ Q := Real.rpow_le_rpow (div_nonneg hρ.le hr.le) hratio hγ
    have hPρ : (ρ / r) ^ j ≤ P := pow_le_pow_left₀ (div_nonneg hρ.le hr.le) hratio j
    have hmain : (ρ / R) ^ j ≤ P * (r / R) ^ j := by
      have he : ρ / R = (ρ / r) * (r / R) := by field_simp
      rw [he, mul_pow]
      exact mul_le_mul_of_nonneg_right hPρ (by positivity)
    have herror : ρ ^ (-δ) * (ρ / R) ≤ P * (r ^ (-δ) * (r / R)) := by
      have hpow' := Real.rpow_le_rpow_of_nonpos hr hrρ (neg_nonpos.mpr hδ)
      have hρR' : ρ / R ≤ P * (r / R) := by
        have he : ρ / R = (ρ / r) * (r / R) := by field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_right (hρr.trans hpow) (by positivity)
      calc
        _ ≤ r ^ (-δ) * (P * (r / R)) :=
          mul_le_mul hpow' hρR' (by positivity) (by positivity)
        _ = _ := by ring
    have hmono' : D r ≤ Q * D ρ :=
      (hmono hr hrρ).trans (mul_le_mul_of_nonneg_right hQρ (hD ρ))
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain hC) (hD R)
    have h2 : C * ρ ^ (-δ) * (ρ / R) * V ≤ C * (P * (r ^ (-δ) * (r / R))) * V := by
      calc
        _ = C * (ρ ^ (-δ) * (ρ / R)) * V := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herror hC) hV
    have hCP : Q * P * C ≤ K := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    calc
      D r ≤ Q * (C * (ρ / R) ^ j * D R + C * ρ ^ (-δ) * (ρ / R) * V) :=
        hmono'.trans (mul_le_mul_of_nonneg_left (hdecay hlarge hρX hρR) hQ)
      _ ≤ Q * (C * (P * (r / R) ^ j) * D R + C * (P * (r ^ (-δ) * (r / R))) * V) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hQ
      _ = Q * P * C * (r / R) ^ j * D R + Q * P * C * r ^ (-δ) * (r / R) * V := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP (by positivity)) (hD R))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCP (by positivity)) (by positivity)) hV)
  · have hratio : R / r ≤ 2 * c := by
      rw [div_le_iff₀ hr]
      have h := mul_le_mul_of_nonneg_left hrX (show 0 ≤ 2 * c by positivity)
      nlinarith only [lt_of_not_ge hlarge, h]
    have hQ' : (R / r) ^ γ ≤ Q := Real.rpow_le_rpow (div_nonneg hR.le hr.le) hratio hγ
    have hP' : (R / r) ^ j ≤ P := pow_le_pow_left₀ (div_nonneg hR.le hr.le) hratio j
    have hunit : 1 ≤ P * (r / R) ^ j := by
      calc
        1 = (R / r) ^ j * (r / R) ^ j := by
          have he : (R / r) * (r / R) = 1 := by field_simp
          rw [← mul_pow, he, one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_right hP' (by positivity)
    have hcoef : Q ≤ K * (r / R) ^ j := by
      calc
        Q ≤ Q * max C 1 := le_mul_of_one_le_right hQ (le_max_right _ _)
        _ = (Q * max C 1) * 1 := (mul_one _).symm
        _ ≤ (Q * max C 1) * (P * (r / R) ^ j) :=
          mul_le_mul_of_nonneg_left hunit (by positivity)
        _ = _ := by dsimp [K]; ring
    calc
      D r ≤ (R / r) ^ γ * D R := hmono hr hrR'
      _ ≤ Q * D R := mul_le_mul_of_nonneg_right hQ' (hD R)
      _ ≤ K * (r / R) ^ j * D R := mul_le_mul_of_nonneg_right hcoef (hD R)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

end Rigidity.Proofs.Regularity
