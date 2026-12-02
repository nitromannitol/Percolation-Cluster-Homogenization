import PercolationClusterHomogenization.Proofs.Cluster.OsTailCalculus

/-!
# Stochastic bounds with an exceptional event

A bound on the complement of an exceptional event and a separate bound
on the event combine by multiplying the latter by its indicator.
-/

namespace Rigidity.Proofs.Cluster

open LatticeProb MeasureTheory
open scoped ENNReal

theorem osBound_const_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s θ a : ℝ} {X : Ω → ℝ} (ha : 0 ≤ a) (hX : OsBound μ s θ X) :
    OsBound μ s (a * θ) (fun ω => a * X ω) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simpa only [zero_mul] using osBound_const μ s 0 le_rfl
  · exact Rigidity.Proofs.Cluster.OsBound.const_mul h hX

theorem osBound_sqrt_of_nonneg_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s a : ℝ} {X : Ω → ℝ} (ha : 0 ≤ a) (hX : OsBound μ s a X) :
    OsBound μ (2 * s) (√a) (fun ω => √(X ω)) := by
  intro t ht
  have ht₀ := zero_le_one.trans ht
  have ht₂ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hpow : (t ^ 2) ^ s = t ^ (2 * s) := by rw [← Real.rpow_two, ← Real.rpow_mul ht₀]
  rw [← hpow]
  refine (measure_mono ?_).trans (hX _ ht₂)
  intro ω hω
  change t * √a < max (√(X ω)) 0 at hω
  rw [max_eq_left (Real.sqrt_nonneg _)] at hω
  have hsquare := (Real.lt_sqrt (mul_nonneg ht₀ (Real.sqrt_nonneg _))).1 hω
  rw [mul_pow, Real.sq_sqrt ha] at hsquare
  exact hsquare.trans_le (le_max_left _ _)

/-- Combine good and exceptional-event majorants with a constant
independent of the two deterministic decay factors. -/
theorem exists_osBound_of_rare_event_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {s r θg θb A B c : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hsp : s ≤ r * 1 / (r + 1))
    (hθg : 0 ≤ θg) (hθb : 0 ≤ θb) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b H : ℝ} {E : Set Ω} {X G M : Ω → ℝ},
      0 ≤ a → 0 < b → 0 ≤ H →
      (∀ ω, 0 ≤ G ω) → (∀ ω, 0 ≤ M ω) →
      OsBound μ s θg G → OsBound μ r θb M →
      μ E ≤ ENNReal.ofReal (Real.exp (-(c / b))) →
      (∀ᵐ ω ∂μ, ω ∉ E → X ω ≤ H * (A * a * G ω)) →
      (∀ᵐ ω ∂μ, ω ∈ E → X ω ≤ H * (B * M ω)) →
      OsBound μ s (C * H * (a + b)) X := by
  let L : ℝ := 2 ^ ((r + 1) / (r * 1))
  let F : ℝ := 2 ^ (1 / s)
  let A' := A * θg
  let B' := B * L * θb / c
  let C := F * (A' + B' + 1)
  have hA' : 0 ≤ A' := mul_nonneg hA hθg
  have hB' : 0 ≤ B' := by dsimp only [B', L]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b H E X G M ha hb hH hG hM hg hm hrare hgood hbad
  let I := E.indicator (fun _ => (1 : ℝ))
  let τ := b / c
  have hτ : 0 < τ := div_pos hb hc
  have hI : OsBound μ 1 τ I := by
    apply osBound_indicator μ hτ
    dsimp only [τ]
    rw [one_div_div]
    exact hrare
  have hI₀ (ω : Ω) : 0 ≤ I ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hprod : OsBound μ s (L * (θb * τ)) (fun ω => M ω * I ω) :=
    LatticeProb.OsBound.of_exponent_le hsp
      (Rigidity.Proofs.Cluster.OsBound.mul hr one_pos hθb hM hI₀ hm hI)
  have hsum := osBound_const_mul_of_nonneg hH
    (Rigidity.Proofs.Cluster.OsBound.add hs
      (osBound_const_mul_of_nonneg (mul_nonneg hA ha) hg)
      (osBound_const_mul_of_nonneg hB hprod))
  refine OsBound.mono_ae ?_ ?_ hsum
  · change H * (F * (A * a * θg + B * (L * (θb * τ)))) ≤ C * H * (a + b)
    have hscale : A' * a + B' * b ≤ (A' + B' + 1) * (a + b) := by
      nlinarith only [mul_nonneg hA' hb.le, mul_nonneg hB' ha, ha, hb.le]
    calc
      _ = H * F * (A' * a + B' * b) := by dsimp only [A', B', τ]; ring
      _ ≤ H * F * ((A' + B' + 1) * (a + b)) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hH hF.le)
      _ = _ := by dsimp only [C]; ring
  · filter_upwards [hgood, hbad] with ω hgoodω hbadω
    by_cases hω : ω ∈ E
    · rw [show I ω = 1 from Set.indicator_of_mem hω _, mul_one]
      exact (hbadω hω).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hA ha) (hG ω))) hH)
    · rw [show I ω = 0 from Set.indicator_of_notMem hω _, mul_zero, mul_zero, add_zero]
      exact hgoodω hω

end Rigidity.Proofs.Cluster
