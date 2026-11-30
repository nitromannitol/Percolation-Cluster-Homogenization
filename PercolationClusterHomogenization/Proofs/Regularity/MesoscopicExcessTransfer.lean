import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Rigidity.Proofs.Regularity

/-- A top-scale coarsening error of order `R^(1-α)` fits the lower-scale error
after multiplication by the polynomial excess factor. -/
theorem scale_mul_top_coarsening_error (k : ℕ) {α r R : ℝ}
    (hα : 0 ≤ α) (hr : 0 < r) (hrR : r ≤ R) :
    (r / R) ^ (k + 1) * R ^ (1 - α) ≤ r ^ (1 - α) := by
  have hR : 0 < R := hr.trans_le hrR
  have hpow : (r / R) ^ (k + 1) ≤ r / R := by
    simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hr.le hR.le)
      ((div_le_one hR).mpr hrR) (Nat.succ_le_succ (Nat.zero_le k))
  calc
    _ ≤ (r / R) * R ^ (1 - α) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = r * R ^ (-α) := by rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]; field_simp
    _ ≤ r * r ^ (-α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hrR (neg_nonpos.mpr hα)) hr.le
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]

/-- Insert the top-scale and coarsening bounds into the lattice excess inequality. -/
theorem clusterExcess_le_of_coarsened_decay_of_rate (k : ℕ) {α q r R T G D D' e U L H B Z J N M : ℝ}
    (hα : 0 ≤ α) (hr : 1 ≤ r) (hrR : r ≤ R) (hT : 0 < T) (hRT : R / T = q)
    (hG : 0 ≤ G) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hD : D' ≤ H * D + B * R ^ (1 - α) * G)
    (hL : L ≤ J * (r / T) ^ (k + 1) * D' + J * r ^ (1 - α) * U)
    (hU : U ≤ Z * G) (he : e ≤ N * (r ^ (1 - α) * G)) (hM : 0 ≤ M)
    {f : ℝ} (hf : f ≤ e + M * L) :
    f ≤ M * J * q ^ (k + 1) * H * ((r / R) ^ (k + 1) * D) +
      (N + M * J * q ^ (k + 1) * B + M * J * Z) * (r ^ (1 - α) * G) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hR₀ := hr₀.trans_le hrR
  have hq : 0 ≤ q := hRT ▸ div_nonneg hR₀.le hT.le
  have hqeq : (r / T) ^ (k + 1) = q ^ (k + 1) * (r / R) ^ (k + 1) := by
    rw [← mul_pow, ← hRT]
    congr 1
    field_simp
  have hrate := scale_mul_top_coarsening_error k hα hr₀ hrR
  have h₁ := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ J * (r / T) ^ (k + 1) by positivity)
  rw [hqeq] at h₁ hL
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate
    (show 0 ≤ J * q ^ (k + 1) * B by positivity)) hG
  have h₃ := mul_le_mul_of_nonneg_left hU (show 0 ≤ J * r ^ (1 - α) by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (hL.trans (add_le_add h₁ h₃)) hM
  have h₆ := mul_le_mul_of_nonneg_left h₂ hM
  linarith only [he, h₅, h₆, hf]

/-- Insert the top-scale and coarsening bounds into the lattice excess inequality. -/
theorem clusterExcess_le_of_coarsened_decay (k : ℕ) {α q r R T G D D' e U L H B Z J N M : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hr : 1 ≤ r) (hrR : r ≤ R) (hT : 0 < T) (hRT : R / T = q)
    (hG : 0 ≤ G) (hJ : 0 ≤ J) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hD : D' ≤ H * D + B * R ^ (1 - α) * G)
    (hL : L ≤ J * (r / T) ^ (k + 1) * D' + J * r ^ (1 - α) * U)
    (hU : U ≤ Z * G) (he : e ≤ N * G) (hM : 0 ≤ M)
    {f : ℝ} (hf : f ≤ e + M * L) :
    f ≤ M * J * q ^ (k + 1) * H * ((r / R) ^ (k + 1) * D) +
      (N + M * J * q ^ (k + 1) * B + M * J * Z) * (r ^ (1 - α) * G) := by
  have hrpow : 1 ≤ r ^ (1 - α) := Real.one_le_rpow hr (by linarith)
  have he' : e ≤ N * (r ^ (1 - α) * G) := by
    refine he.trans ?_
    simpa only [mul_left_comm N] using
      (le_mul_of_one_le_left (mul_nonneg hN hG) hrpow)
  exact clusterExcess_le_of_coarsened_decay_of_rate k hα hr hrR hT hRT hG hJ hB hD hL hU he' hM hf

end Rigidity.Proofs.Regularity

namespace Rigidity.Proofs.Regularity

/-- Changing polynomial bases at both radii preserves the excess decay rate. -/
theorem excessDecay_le_of_basis_change (k : ℕ) {α K C L : ℝ}
    (hα : α ≤ 1) (hK : 0 ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ {r R F F' W W' O O' : ℝ}, 1 ≤ r → r ≤ R →
      0 ≤ F' → 0 ≤ W → 0 ≤ O' →
      (F ≤ (1 + L / r) * W + L / r * O) →
      (W' ≤ (1 + L / R) * F' + L / R * O') →
      (W ≤ C * ((r / R) ^ (k + 1) * W' + r ^ (1 - α) * (O' / R))) →
      (O ≤ K * (r / R) * O') →
      F ≤ D * ((r / R) ^ (k + 1) * F' + r ^ (1 - α) * (O' / R)) := by
  let P := (1 + L) * C * (1 + L)
  let Q := (1 + L) * C * (L + 1) + L * K
  refine ⟨P + Q + 1, by dsimp [P, Q]; positivity, ?_⟩
  intro r R F F' W W' O O' hr hrR hF' hW hO' hFr hWR hWr hOr
  have hR := hr.trans hrR
  have hr₀ := zero_lt_one.trans_le hr
  have hR₀ := zero_lt_one.trans_le hR
  let G := O' / R
  let p := (r / R) ^ (k + 1)
  let q := r ^ (1 - α)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 1 ≤ q := Real.one_le_rpow hr (by linarith)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hp₁ : p ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hR₀).mpr hrR)
  have hs := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) (div_le_self hL hr)) hW
  have ht := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) (div_le_self hL hR)) hF'
  have h₁ : F ≤ (1 + L) * W + L * K * G := by
    have h := mul_le_mul_of_nonneg_left hOr (by positivity : 0 ≤ L / r)
    have he : L / r * (K * (r / R) * O') = L * K * G := by dsimp [G]; field_simp
    rw [he] at h
    exact hFr.trans (add_le_add hs h)
  have h₂ : W' ≤ (1 + L) * F' + L * G := by
    have h := hWR.trans (add_le_add ht (le_refl (L / R * O')))
    simpa only [G, mul_div_assoc, div_mul_eq_mul_div] using h
  have h₃ : W ≤ C * (1 + L) * (p * F') + C * (L + 1) * (q * G) := by
    have hh := mul_le_mul_of_nonneg_left h₂ hp
    have hh' := mul_le_mul_of_nonneg_left (add_le_add hh (le_refl (q * G))) hC
    have hk := mul_le_mul_of_nonneg_right (hp₁.trans hq) (show 0 ≤ C * L * G by positivity)
    change W ≤ C * (p * W' + q * G) at hWr
    linarith only [hWr, hh', hk]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1 + L)
  have h₅ := mul_le_mul_of_nonneg_right hq (show 0 ≤ L * K * G by positivity)
  have hp₀ : 0 ≤ P := by dsimp [P]; positivity
  have hq₀ : 0 ≤ Q := by dsimp [Q]; positivity
  have h₆ := mul_le_mul_of_nonneg_right (show P ≤ P + Q + 1 by linarith) (mul_nonneg hp hF')
  have h₇ := mul_le_mul_of_nonneg_right (show Q ≤ P + Q + 1 by linarith)
    (mul_nonneg (zero_le_one.trans hq) hG)
  dsimp only [P, Q] at h₆ h₇ ⊢
  change F ≤ _ * (p * F' + q * G)
  linarith only [h₁, h₄, h₅, h₆, h₇]

end Rigidity.Proofs.Regularity
