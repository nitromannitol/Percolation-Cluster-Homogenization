import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZero

/-!
# Radius iteration with inverse-square-root errors

A geometric radius recursion with a half-power coefficient has the same order-zero decay when
the initial radius dominates the square of the contraction threshold.
-/

namespace Rigidity.Proofs.Regularity

open Finset

/-- Iterating a half-power radius step up to the top scale gives linear decay. -/
theorem le_of_geometric_sqrt_step_top {Γ : ℝ → ℝ} {A K X₁ R D V : ℝ} (hA : 1 < A) (hK : 0 ≤ K)
    (hX₁ : 0 < X₁) (hKA : (2 * K * A) ^ 2 ≤ X₁) (hD : 0 ≤ D) (hV : 0 ≤ V) (hR : 0 < R)
    (hΓ0 : ∀ t, 0 ≤ Γ t) (htop : ∀ t, R / (2 * A) < t → t ≤ R → Γ t ≤ R / t * V)
    (hstep : ∀ t, X₁ ≤ t → t ≤ R / (2 * A) → Γ t ≤ D * (t / R) + K / √t * Γ (A * t))
    {s : ℝ} (hs : X₁ ≤ s) (hsR : s ≤ R / (2 * A)) :
    Γ s ≤ s / R * (2 * D + 4 * A ^ 2 * V) := by
  classical
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := hA.le
  have hs0 : 0 < s := hX₁.trans_le hs
  have hsR2 : s ≤ R / 2 :=
    hsR.trans (div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith))
  have hexn : ∃ n : ℕ, R / 2 < A ^ (n + 1) * s := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / 2 / s) hA
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hs0] at hn
    have h1 : A ^ n ≤ A ^ (n + 1) := pow_le_pow_right₀ hA1 (by omega)
    have := mul_le_mul_of_nonneg_right h1 hs0.le
    linarith
  obtain ⟨n, hnspec, hnmin⟩ : ∃ n : ℕ, R / 2 < A ^ (n + 1) * s ∧
      ∀ k < n, ¬ R / 2 < A ^ (k + 1) * s :=
    ⟨Nat.find hexn, Nat.find_spec hexn, fun k hk => Nat.find_min hexn hk⟩
  have hnle : A ^ n * s ≤ R / 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact hsR2
    · have h := hnmin (n - 1) (by omega)
      push Not at h
      rwa [show n - 1 + 1 = n by omega] at h
  have hpowpos : ∀ i : ℕ, 0 < A ^ i * s := fun i => by positivity
  have hstepi : ∀ i < n, Γ (A ^ i * s) ≤
      D * (A ^ i * s / R) + K / √(A ^ i * s) * Γ (A ^ (i + 1) * s) := by
    intro i hi
    have hi1 : X₁ ≤ A ^ i * s := hs.trans (le_mul_of_one_le_left hs0.le (one_le_pow₀ hA1))
    have hi2 : A ^ i * s ≤ R / (2 * A) := by
      have h1 : A ^ (i + 1) * s ≤ A ^ n * s :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) hs0.le
      have e : A ^ (i + 1) * s = A * (A ^ i * s) := by ring
      rw [e] at h1
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h := hstep (A ^ i * s) hi1 hi2
    have e : A * (A ^ i * s) = A ^ (i + 1) * s := by ring
    rw [e] at h
    exact h
  have hρ0 : ∀ i, 0 ≤ K / √(A ^ i * s) := fun i => div_nonneg hK (Real.sqrt_nonneg _)
  have hit := le_sum_prod_of_step (Γ := fun i => Γ (A ^ i * s))
    (D := fun i => D * (A ^ i * s / R)) (ρ := fun i => K / √(A ^ i * s)) hρ0 n hstepi
  simp only [pow_zero, one_mul] at hit
  have hq0 : 0 ≤ K * A / √s := by positivity
  have hsroot : 0 < √s := Real.sqrt_pos.2 hs0
  have hroot : 2 * K * A ≤ √s :=
    (Real.le_sqrt (by positivity) hs0.le).2 (hKA.trans hs)
  have hq : K * A / √s ≤ 1 / 2 := by
    rw [div_le_iff₀ hsroot]; linarith
  have hρle : ∀ i, K / √(A ^ i * s) ≤ K / √s := fun i =>
    div_le_div_of_nonneg_left hK hsroot
      (Real.sqrt_le_sqrt (le_mul_of_one_le_left hs0.le (one_le_pow₀ hA1)))
  have hsum : ∑ k ∈ range n, (∏ i ∈ range k, K / √(A ^ i * s)) * (D * (A ^ k * s / R)) ≤
      2 * D * (s / R) := by
    calc ∑ k ∈ range n, (∏ i ∈ range k, K / √(A ^ i * s)) * (D * (A ^ k * s / R))
        ≤ ∑ k ∈ range n, (K / √s) ^ k * (D * (A ^ k * s / R)) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            (prod_range_le_pow hρ0 hρle k) (by positivity)
      _ = D * (s / R) * ∑ k ∈ range n, (K * A / √s) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          ring
      _ ≤ D * (s / R) * 2 :=
          mul_le_mul_of_nonneg_left (sum_pow_le_two hq0 hq n) (by positivity)
      _ = 2 * D * (s / R) := by ring
  have hlast : (∏ i ∈ range n, K / √(A ^ i * s)) * Γ (A ^ n * s) ≤ 4 * A ^ 2 * (s / R) * V := by
    have hT0 := hpowpos n
    have hTR : A ^ n * s ≤ R := hnle.trans (by linarith)
    have hRT : R < 2 * A * (A ^ n * s) := by
      have e : A ^ (n + 1) * s = A * (A ^ n * s) := by ring
      rw [e] at hnspec; linarith
    have hRT' : R / (2 * A) < A ^ n * s := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hΓT := htop _ hRT' hTR
    have hP := prod_range_le_pow hρ0 hρle n
    have hKs : (K / √s) ^ n * A ^ n ≤ 1 := by
      rw [← mul_pow]
      have e : K / √s * A = K * A / √s := by ring
      rw [e]
      exact pow_le_one₀ hq0 (by linarith)
    have hKs0 : 0 ≤ (K / √s) ^ n := by positivity
    have hRR : R * R ≤ (2 * A * (A ^ n * s)) * (2 * A * (A ^ n * s)) :=
      mul_self_le_mul_self hR.le hRT.le
    have key : (K / √s) ^ n * R * V * R ≤ 4 * A ^ 2 * s * V * (A ^ n * s) := by
      calc (K / √s) ^ n * R * V * R = (K / √s) ^ n * V * (R * R) := by ring
        _ ≤ (K / √s) ^ n * V * ((2 * A * (A ^ n * s)) * (2 * A * (A ^ n * s))) := by gcongr
        _ = 4 * A ^ 2 * V * (A ^ n * s) * ((K / √s) ^ n * A ^ n * s) := by ring
        _ ≤ 4 * A ^ 2 * V * (A ^ n * s) * (1 * s) := by gcongr
        _ = 4 * A ^ 2 * s * V * (A ^ n * s) := by ring
    have hlhs : (K / √s) ^ n * (R / (A ^ n * s) * V) =
        (K / √s) ^ n * R * V * R / ((A ^ n * s) * R) := by
      rw [show (K / √s) ^ n * R * V * R / ((A ^ n * s) * R) =
        (K / √s) ^ n * (R / (A ^ n * s) * V) * (R / R) by ring, div_self hR.ne', mul_one]
    have hrhs : 4 * A ^ 2 * (s / R) * V =
        4 * A ^ 2 * s * V * (A ^ n * s) / ((A ^ n * s) * R) := by
      rw [show 4 * A ^ 2 * s * V * (A ^ n * s) / ((A ^ n * s) * R) =
        4 * A ^ 2 * (s / R) * V * ((A ^ n * s) / (A ^ n * s)) by ring, div_self hT0.ne', mul_one]
    calc (∏ i ∈ range n, K / √(A ^ i * s)) * Γ (A ^ n * s)
        ≤ (K / √s) ^ n * (R / (A ^ n * s) * V) := mul_le_mul hP hΓT (hΓ0 _) hKs0
      _ ≤ 4 * A ^ 2 * (s / R) * V := by
          rw [hlhs, hrhs]
          exact div_le_div_of_nonneg_right key (by positivity)
  calc Γ s ≤ _ := hit
    _ ≤ 2 * D * (s / R) + 4 * A ^ 2 * (s / R) * V := add_le_add hsum hlast
    _ = s / R * (2 * D + 4 * A ^ 2 * V) := by ring

/-- The small-radius bound for an inverse-square-root recursion coefficient. -/
theorem small_radius_sqrt_bound {K A r R D V G Γa : ℝ} (hK : 0 ≤ K) (hA : 0 < A)
    (hr1 : 1 ≤ r) (hR : 0 < R) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hG : G ≤ K / √r * Γa + D * (r / R))
    (hΓa : Γa ≤ A * r / R * (2 * D + 4 * A ^ 2 * V)) :
    G ≤ r / R * (K * A * (2 * D + 4 * A ^ 2 * V) + D) := by
  have hroot : 1 ≤ √r := (Real.le_sqrt (by norm_num) (by linarith)).2 (by simpa using hr1)
  have hcoef : K / √r ≤ K := div_le_self hK hroot
  have hZ : 0 ≤ A * r / R * (2 * D + 4 * A ^ 2 * V) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hΓa (div_nonneg hK (Real.sqrt_nonneg r))
  have h2 := mul_le_mul_of_nonneg_right hcoef hZ
  calc G ≤ K / √r * Γa + D * (r / R) := hG
    _ ≤ K * (A * r / R * (2 * D + 4 * A ^ 2 * V)) + D * (r / R) :=
      add_le_add (h1.trans h2) le_rfl
    _ = _ := by ring

end Rigidity.Proofs.Regularity
