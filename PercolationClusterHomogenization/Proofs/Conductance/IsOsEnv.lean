import PercolationClusterHomogenization.Proofs.Conductance.Occupation
import PercolationClusterHomogenization.Proofs.Density.ScaleInputsFaithful

/-!
# The calculus of the bounds `O_s` for a general probability measure

`IsOs μ X s θ` (`X ≤ O_s(θ)`, AD18.tex:341–344) is the exponential-moment bound
`E[exp((X/θ ∨ 0)^s)] ≤ 2`. The calculus of `IsOsBond` in `Density/ScaleInputsFaithful.lean`
(Bernoulli step `isOs_of_integral_le`, the constant multiple `IsOs.const_mul`, the maximum
`IsOs.max` and the decrease of the exponent `IsOs.mono_exponent`) is stated there for the Bernoulli
bond law only; here it is proved for every probability measure, in particular the law of the
environment. The constants are those of the unit statements: `IsOs.max` has scale
`max θ θ' · 4^{1/s}` and `IsOs.mono_exponent` has scale `θ · 6^{1/s'}`, and `IsOs.exists_max`
combines two bounds with different exponents (AD18.tex's combination of two minimal scales).
-/

open MeasureTheory

namespace Rigidity.Conductance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Measurability of the integrand `exp ((X/θ)₊ ^ s)`. -/
theorem measurable_exp_rpow_max_div_gen {X : Ω → ℝ} {θ : ℝ} (s : ℝ) (hX : Measurable X) :
    Measurable (fun ω => Real.exp (Real.rpow (max (X ω / θ) 0) s)) := by
  have h : Measurable (fun ω => max (X ω / θ) 0) := (hX.div_const θ).max measurable_const
  exact (h.pow_const s).exp

/-- `E[exp((X/θ ∨ 0)^s)] ≤ A` with `A ≥ 1` gives `X ≤ O_s(θ A^{1/s})` (Bernoulli:
`y^{1/A} ≤ 1 + (y - 1)/A` for `y ≥ 0`). -/
theorem isOs_of_integral_le {X : Ω → ℝ} {s θ A : ℝ} (hs : 0 < s) (hA : 1 ≤ A)
    (hint : Integrable (fun ω => Real.exp (Real.rpow (max (X ω / θ) 0) s)) μ)
    (hle : (∫ ω, Real.exp (Real.rpow (max (X ω / θ) 0) s) ∂μ) ≤ A) :
    IsOs μ X s (θ * A ^ (1 / s)) := by
  have hAp : 0 < A := lt_of_lt_of_le one_pos hA
  have hB : 0 < A ^ (1 / s) := Real.rpow_pos_of_pos hAp _
  have hBs : (A ^ (1 / s)) ^ s = A := by
    rw [← Real.rpow_mul hAp.le, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hexp : ∀ ω, Real.exp (Real.rpow (max (X ω / (θ * A ^ (1 / s))) 0) s)
      = (Real.exp (Real.rpow (max (X ω / θ) 0) s)) ^ (1 / A) := by
    intro ω
    rw [← Real.exp_mul]
    congr 1
    have hm : max (X ω / θ / A ^ (1 / s)) 0 = max (X ω / θ) 0 / A ^ (1 / s) := by
      rw [← max_div_div_right hB.le, zero_div]
    rw [← div_div, hm]
    change (max (X ω / θ) 0 / A ^ (1 / s)) ^ s = Real.rpow (max (X ω / θ) 0) s * (1 / A)
    rw [Real.div_rpow (le_max_right _ _) hB.le, hBs]
    exact (mul_one_div _ _).symm
  have hA0 : (0 : ℝ) ≤ 1 / A := by positivity
  have hA1 : 1 / A ≤ 1 := by rw [div_le_one hAp]; exact hA
  have hbern : ∀ ω, Real.exp (Real.rpow (max (X ω / (θ * A ^ (1 / s))) 0) s) ≤
      1 + (1 / A) * (Real.exp (Real.rpow (max (X ω / θ) 0) s) - 1) := by
    intro ω
    rw [hexp]
    have h := rpow_one_add_le_one_add_mul_self
      (s := Real.exp (Real.rpow (max (X ω / θ) 0) s) - 1) (by
        have := Real.exp_pos (Real.rpow (max (X ω / θ) 0) s); linarith) hA0 hA1
    rwa [add_sub_cancel] at h
  have hpos : ∀ ω, 0 < Real.exp (Real.rpow (max (X ω / (θ * A ^ (1 / s))) 0) s) :=
    fun ω => Real.exp_pos _
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ω => Real.exp (Real.rpow (max (X ω / (θ * A ^ (1 / s))) 0) s))
      μ := by
    have h := (Real.continuous_rpow_const hA0).comp_aestronglyMeasurable hint.aestronglyMeasurable
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (hexp ω).symm
  have hint2 : Integrable (fun ω => Real.exp (Real.rpow (max (X ω / (θ * A ^ (1 / s))) 0) s))
      μ := by
    refine Integrable.mono' hint hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hpos ω).le]
    rw [hexp ω]
    calc (Real.exp (Real.rpow (max (X ω / θ) 0) s)) ^ (1 / A)
        ≤ (Real.exp (Real.rpow (max (X ω / θ) 0) s)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (Real.rpow_nonneg (le_max_right _ _) _))
            hA1
      _ = _ := Real.rpow_one _
  refine ⟨hint2, ?_⟩
  have hrhs : Integrable (fun ω => 1 + (1 / A) * (Real.exp (Real.rpow (max (X ω / θ) 0) s) - 1))
      μ :=
    (integrable_const (1 : ℝ)).add ((hint.sub (integrable_const (1 : ℝ))).const_mul _)
  calc (∫ ω, Real.exp (Real.rpow (max (X ω / (θ * A ^ (1 / s))) 0) s) ∂μ)
      ≤ ∫ ω, (1 + (1 / A) * (Real.exp (Real.rpow (max (X ω / θ) 0) s) - 1)) ∂μ :=
        integral_mono hint2 hrhs hbern
    _ = 1 + (1 / A) * ((∫ ω, Real.exp (Real.rpow (max (X ω / θ) 0) s) ∂μ) - 1) := by
        have h1 : Integrable (fun ω => (1 / A) * (Real.exp (Real.rpow (max (X ω / θ) 0) s) - 1))
            μ := (hint.sub (integrable_const (1 : ℝ))).const_mul _
        rw [integral_add (integrable_const _) h1, integral_const_mul,
          integral_sub hint (integrable_const _)]
        simp
    _ ≤ 1 + (1 / A) * (A - 1) := by gcongr
    _ ≤ 2 := by
        have : (1 / A) * (A - 1) = 1 - 1 / A := by field_simp
        rw [this]; linarith

omit [IsProbabilityMeasure μ] in
/-- The bound `O_s(θ)` is stable under multiplication by a positive constant. -/
theorem IsOs.const_mul {X : Ω → ℝ} {s θ c : ℝ} (hc : 0 < c)
    (h : IsOs μ X s θ) : IsOs μ (fun ω => c * X ω) s (c * θ) := by
  have e : ∀ ω, (c * X ω) / (c * θ) = X ω / θ := fun ω => mul_div_mul_left _ _ hc.ne'
  unfold IsOs
  simp only [e]
  exact h

/-- The maximum of two `O_s` variables is `O_s`. -/
theorem IsOs.max {X Y : Ω → ℝ} {s θ θ' : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (hθ' : 0 < θ') (hX : Measurable X) (hY : Measurable Y) (h : IsOs μ X s θ)
    (h' : IsOs μ Y s θ') :
    IsOs μ (fun ω => Max.max (X ω) (Y ω)) s (Max.max θ θ' * 4 ^ (1 / s)) := by
  obtain ⟨hi, hb⟩ := h
  obtain ⟨hi', hb'⟩ := h'
  have hpt : ∀ ω, Real.exp (Real.rpow (Max.max (Max.max (X ω) (Y ω) / Max.max θ θ') 0) s) ≤
      Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) +
        Real.exp (Real.rpow (Max.max (Y ω / θ') 0) s) := by
    intro ω
    rcases max_choice (X ω) (Y ω) with hm | hm
    · rw [hm]
      exact (Rigidity.Proofs.S2.exp_rpow_max_div_mono hs hθ (le_max_left θ θ')).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [hm]
      exact (Rigidity.Proofs.S2.exp_rpow_max_div_mono hs hθ' (le_max_right θ θ')).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hmeas : Measurable (fun ω =>
      Real.exp (Real.rpow (Max.max (Max.max (X ω) (Y ω) / Max.max θ θ') 0) s)) :=
    measurable_exp_rpow_max_div_gen (X := fun ω => Max.max (X ω) (Y ω)) s (hX.max hY)
  have hsum : Integrable (fun ω => Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) +
      Real.exp (Real.rpow (Max.max (Y ω / θ') 0) s)) μ := hi.add hi'
  have hi2 : Integrable (fun ω =>
      Real.exp (Real.rpow (Max.max (Max.max (X ω) (Y ω) / Max.max θ θ') 0) s))
      μ := by
    refine Integrable.mono' hsum hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  refine isOs_of_integral_le hs (by norm_num) hi2 ?_
  calc (∫ ω, Real.exp (Real.rpow (Max.max (Max.max (X ω) (Y ω) / Max.max θ θ') 0) s) ∂μ)
      ≤ ∫ ω, (Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) +
          Real.exp (Real.rpow (Max.max (Y ω / θ') 0) s)) ∂μ :=
        integral_mono hi2 hsum hpt
    _ = (∫ ω, Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) ∂μ) +
          ∫ ω, Real.exp (Real.rpow (Max.max (Y ω / θ') 0) s) ∂μ :=
        integral_add hi hi'
    _ ≤ 4 := by linarith

/-- An `O_s` bound implies an `O_{s'}` bound for a smaller exponent `s' ≤ s`. -/
theorem IsOs.mono_exponent {X : Ω → ℝ} {s s' θ : ℝ} (hs' : 0 < s')
    (hss' : s' ≤ s) (hX : Measurable X) (h : IsOs μ X s θ) :
    IsOs μ X s' (θ * 6 ^ (1 / s')) := by
  obtain ⟨hi, hb⟩ := h
  have hpt : ∀ ω, Real.exp (Real.rpow (Max.max (X ω / θ) 0) s') ≤
      3 * Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) := by
    intro ω
    set t := Max.max (X ω / θ) 0 with ht
    have ht0 : 0 ≤ t := le_max_right _ _
    have hts : 0 ≤ t ^ s := Real.rpow_nonneg ht0 s
    have h1 : Real.rpow t s' ≤ 1 + Real.rpow t s := by
      rcases le_or_gt t 1 with h1 | h1
      · have := Real.rpow_le_one ht0 h1 hs'.le
        change t ^ s' ≤ 1 + t ^ s
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h1.le hss'
        change t ^ s' ≤ 1 + t ^ s
        linarith
    calc Real.exp (Real.rpow t s') ≤ Real.exp (1 + Real.rpow t s) := Real.exp_le_exp.mpr h1
      _ = Real.exp 1 * Real.exp (Real.rpow t s) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (Real.rpow t s) :=
          mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  have hmeas := measurable_exp_rpow_max_div_gen (X := X) (θ := θ) s' hX
  have hi3 : Integrable (fun ω => 3 * Real.exp (Real.rpow (Max.max (X ω / θ) 0) s))
      μ := hi.const_mul 3
  have hi2 : Integrable (fun ω => Real.exp (Real.rpow (Max.max (X ω / θ) 0) s'))
      μ := by
    refine Integrable.mono' hi3 hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  refine isOs_of_integral_le hs' (by norm_num) hi2 ?_
  calc (∫ ω, Real.exp (Real.rpow (Max.max (X ω / θ) 0) s') ∂μ)
      ≤ ∫ ω, 3 * Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) ∂μ :=
        integral_mono hi2 hi3 hpt
    _ = 3 * ∫ ω, Real.exp (Real.rpow (Max.max (X ω / θ) 0) s) ∂μ :=
        integral_const_mul _ _
    _ ≤ 6 := by linarith

/-- The maximum of two scales with stretched exponential moments has such moments. -/
theorem IsOs.exists_max {X Y : Ω → ℝ} {s s' θ θ' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (hθ : 0 < θ) (hθ' : 0 < θ') (hX : Measurable X) (hY : Measurable Y) (h : IsOs μ X s θ)
    (h' : IsOs μ Y s' θ') :
    ∃ θ'' : ℝ, 0 < θ'' ∧ IsOs μ (fun ω => Max.max (X ω) (Y ω)) (min s s') θ'' :=
  ⟨_, by positivity, IsOs.max (lt_min hs hs') (by positivity) (by positivity) hX hY
    (IsOs.mono_exponent (lt_min hs hs') (min_le_left _ _) hX h)
    (IsOs.mono_exponent (lt_min hs hs') (min_le_right _ _) hY h')⟩

end Rigidity.Conductance
