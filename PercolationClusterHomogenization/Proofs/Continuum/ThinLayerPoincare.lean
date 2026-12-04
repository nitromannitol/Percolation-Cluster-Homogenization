import PercolationClusterHomogenization.Proofs.Continuum.ZeroTracePoincare
import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy

/-!
# A Poincaré inequality in thin layers for the zero-trace closure

Let `U` be a measurable set in the half-space `c < s xᵢ` (`s² = 1`) and `h > 0`. Every graph `w`
in the zero-trace closure satisfies
`∫_{U ∩ {s xᵢ < c + h/2}} (w₀)² ≤ 4 e² h² ∫_{U ∩ {s xᵢ < c + h}} (wᵢ)²`.

For a supported test `φ` this follows from one integration by parts against the weight
`Ψ(x) = -h E((h - ℓ(x))/h)`, `ℓ(x) = s xᵢ - c`, `E = expNegInvGlue`. Its derivative is `s Ω` with
`Ω = E'((h - ℓ)/h) ≥ 0`; where `ℓ > 0` one has `Ψ² ≤ h² Ω`, where `0 < ℓ < h/2` one has
`Ω ≥ e⁻²`, and `Ψ = 0` where `ℓ ≥ h`. Hence
`∫ Ω φ² = -2s ∫ Ψ φ ∂ᵢφ ≤ ½ ∫ Ω φ² + 2h² ∫_{ℓ<h} (∂ᵢφ)²`. Both sides of
`∫ Ω (w₀)² ≤ 4h² ∫_{ℓ<h} (wᵢ)²` are continuous on the graph space, which passes the inequality
to the closure.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ### The glue function -/

private theorem hasDerivAt_glue_of_pos {y : ℝ} (hy : 0 < y) :
    HasDerivAt expNegInvGlue (Real.exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-y⁻¹) * -(-(y ^ 2)⁻¹)) y :=
    ((hasDerivAt_inv hy.ne').neg).exp
  have heq : expNegInvGlue =ᶠ[𝓝 y] fun t => Real.exp (-t⁻¹) := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    simp [expNegInvGlue, not_le.mpr ht]
  rw [neg_neg] at hd
  exact hd.congr_of_eventuallyEq heq

private theorem deriv_glue_of_neg {y : ℝ} (hy : y < 0) : deriv expNegInvGlue y = 0 := by
  have h : expNegInvGlue =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [eventually_lt_nhds hy] with t ht
    exact expNegInvGlue.zero_of_nonpos ht.le
  rw [h.deriv_eq]
  simp

private theorem continuous_deriv_glue : Continuous (deriv expNegInvGlue) :=
  (expNegInvGlue.contDiff (n := ⊤)).continuous_deriv (by simp)

private theorem glue_eq_of_pos {y : ℝ} (hy : 0 < y) : expNegInvGlue y = Real.exp (-y⁻¹) := by
  simp [expNegInvGlue, not_le.mpr hy]

/-- The glue function `expNegInvGlue` is nondecreasing: its derivative is nonnegative. -/
theorem deriv_expNegInvGlue_nonneg (y : ℝ) : 0 ≤ deriv expNegInvGlue y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [deriv_glue_of_neg hy]
  · subst hy
    exact ge_of_tendsto (continuous_deriv_glue.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) => by
        rw [(hasDerivAt_glue_of_pos ht).deriv]
        positivity)
  · rw [(hasDerivAt_glue_of_pos hy).deriv]
    positivity

private theorem deriv_glue_le_two (y : ℝ) : deriv expNegInvGlue y ≤ 2 := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [deriv_glue_of_neg hy]
    norm_num
  · subst hy
    exact le_of_tendsto (continuous_deriv_glue.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Iio (0 : ℝ)) => by
        rw [deriv_glue_of_neg ht]
        norm_num)
  · rw [(hasDerivAt_glue_of_pos hy).deriv]
    have hu : 0 < y⁻¹ := inv_pos.mpr hy
    have hq := Real.quadratic_le_exp_of_nonneg hu.le
    rw [Real.exp_neg, ← inv_pow, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith

private theorem exp_neg_two_le_deriv_glue {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 1) :
    Real.exp (-2) ≤ deriv expNegInvGlue y := by
  have hy : 0 < y := by linarith
  rw [(hasDerivAt_glue_of_pos hy).deriv]
  have h1 : Real.exp (-2) ≤ Real.exp (-y⁻¹) := by
    apply Real.exp_le_exp.mpr
    have : y⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hy (by norm_num)]
      linarith
    linarith
  have h2 : 1 ≤ (y ^ 2)⁻¹ := by
    rw [one_le_inv₀ (by positivity)]
    nlinarith
  calc Real.exp (-2) = Real.exp (-2) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-y⁻¹) * (y ^ 2)⁻¹ := mul_le_mul h1 h2 zero_le_one (Real.exp_pos _).le

private theorem glue_sq_le_deriv {y : ℝ} (hy : y < 1) :
    expNegInvGlue y ^ 2 ≤ deriv expNegInvGlue y := by
  rcases le_or_gt y 0 with h0 | h0
  · rw [expNegInvGlue.zero_of_nonpos h0]
    simpa using deriv_expNegInvGlue_nonneg y
  · rw [(hasDerivAt_glue_of_pos h0).deriv, glue_eq_of_pos h0, sq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 : Real.exp (-y⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := inv_pos.mpr h0; linarith)
    have h2 : 1 ≤ (y ^ 2)⁻¹ := by
      rw [one_le_inv₀ (by positivity)]
      nlinarith
    linarith

/-! ### The layer weight -/

/-- The weight `Ψ(x) = -h E((h - (s xᵢ - c))/h)`. -/
private def layerWeight (i : Fin d) (s c h : ℝ) (x : Point d) : ℝ :=
  -h * expNegInvGlue ((h - (s * x i - c)) / h)

/-- The density `Ω(x) = E'((h - (s xᵢ - c))/h)`. -/
private def layerDensity (i : Fin d) (s c h : ℝ) (x : Point d) : ℝ :=
  deriv expNegInvGlue ((h - (s * x i - c)) / h)

private theorem partialDeriv_comp_apply' {β : ℝ → ℝ} (hβ : Differentiable ℝ β) (i : Fin d)
    (x : Point d) : partialDeriv i (fun y : Point d => β (y i)) x = deriv β (x i) := by
  have h := ((hβ (x i)).hasDerivAt).comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  change fderiv ℝ (β ∘ fun y : Point d => y i) x (Pi.single i 1) = _
  rw [h.fderiv]
  change deriv β (x i) * (Pi.single i (1 : ℝ) : Point d) i = _
  simp

private theorem contDiff_layerProfile (s c h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => -h * expNegInvGlue ((h - (s * t - c)) / h)) :=
  contDiff_const.mul ((expNegInvGlue.contDiff (n := ⊤)).comp
    ((contDiff_const.sub ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const h))

private theorem contDiff_layerWeight (i : Fin d) (s c h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (layerWeight i s c h) :=
  (contDiff_layerProfile s c h).comp (contDiff_apply ℝ ℝ i)

private theorem partialDeriv_layerWeight (i : Fin d) {s c h : ℝ} (hh : h ≠ 0) (x : Point d) :
    partialDeriv i (layerWeight i s c h) x = s * layerDensity i s c h x := by
  have hβ := contDiff_layerProfile s c h
  refine (partialDeriv_comp_apply'
    (β := fun t : ℝ => -h * expNegInvGlue ((h - (s * t - c)) / h))
    (hβ.differentiable (by simp)) i x).trans ?_
  have hg : HasDerivAt (fun t : ℝ => (h - (s * t - c)) / h) (-(s * 1) / h) (x i) :=
    ((((hasDerivAt_id (x i)).const_mul s).sub_const c).const_sub h).div_const h
  have hE : HasDerivAt expNegInvGlue (deriv expNegInvGlue ((h - (s * x i - c)) / h))
      ((h - (s * x i - c)) / h) :=
    ((expNegInvGlue.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => -h * expNegInvGlue ((h - (s * t - c)) / h))
      (-h * (deriv expNegInvGlue ((h - (s * x i - c)) / h) * (-(s * 1) / h))) (x i) :=
    (hE.comp (x i) hg).const_mul (-h)
  rw [hcomp.deriv]
  unfold layerDensity
  have e : -h * (deriv expNegInvGlue ((h - (s * x i - c)) / h) * (-(s * 1) / h)) =
      (h * h⁻¹) * (s * deriv expNegInvGlue ((h - (s * x i - c)) / h)) := by
    ring
  rw [e, mul_inv_cancel₀ hh, one_mul]

private theorem continuous_layerDensity (i : Fin d) (s c h : ℝ) :
    Continuous (layerDensity i s c h) := by
  have hg : Continuous fun x : Point d => (h - (s * x i - c)) / h := by fun_prop
  exact continuous_deriv_glue.comp hg

/-! ### Tests -/

private theorem test_val_eq_zero {U : Set (Point d)} (φ : TestFunction U) {x : Point d}
    (hx : x ∉ U) : φ.val x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (φ.supported h))

private theorem test_partial_eq_zero {U : Set (Point d)} (φ : TestFunction U) (i : Fin d)
    {x : Point d} (hx : x ∉ U) : partialDeriv i φ.val x = 0 :=
  image_eq_zero_of_notMem_tsupport
    (fun h => hx (φ.supported ((tsupport_fderiv_apply_subset ℝ _) h)))

private theorem layer_pointwise {U : Set (Point d)} (i : Fin d) {s c h : ℝ} (hs : s * s = 1)
    (hh : 0 < h) (hU : ∀ x ∈ U, c < s * x i) (φ : TestFunction U) (x : Point d) :
    -s * (layerWeight i s c h x * (φ.val x * partialDeriv i φ.val x +
        φ.val x * partialDeriv i φ.val x)) ≤
      1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) +
        2 * h ^ 2 * {y : Point d | s * y i < c + h}.indicator
          (fun y => partialDeriv i φ.val y ^ 2) x := by
  have hΩ0 : 0 ≤ layerDensity i s c h x := deriv_expNegInvGlue_nonneg _
  have hind0 : 0 ≤ {y : Point d | s * y i < c + h}.indicator
      (fun y => partialDeriv i φ.val y ^ 2) x :=
    indicator_nonneg (fun y _ => sq_nonneg _) x
  have hR0 : 0 ≤ 1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) +
      2 * h ^ 2 * {y : Point d | s * y i < c + h}.indicator
        (fun y => partialDeriv i φ.val y ^ 2) x :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hΩ0 (sq_nonneg _)))
      (mul_nonneg (by positivity) hind0)
  by_cases hx : x ∈ U
  · by_cases hl : s * x i < c + h
    · rw [indicator_of_mem (show x ∈ {y : Point d | s * y i < c + h} from hl)]
      show -s * (layerWeight i s c h x * (φ.val x * partialDeriv i φ.val x +
          φ.val x * partialDeriv i φ.val x)) ≤
        1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) + 2 * h ^ 2 * partialDeriv i φ.val x ^ 2
      have hσ : (h - (s * x i - c)) / h < 1 := by
        rw [div_lt_one hh]
        linarith [hU x hx]
      have hΨ2 : layerWeight i s c h x ^ 2 ≤ h ^ 2 * layerDensity i s c h x := by
        unfold layerWeight layerDensity
        rw [mul_pow, neg_sq]
        exact mul_le_mul_of_nonneg_left (glue_sq_le_deriv hσ) (sq_nonneg h)
      have hsq : (s * (layerWeight i s c h x * φ.val x) + 2 * h ^ 2 * partialDeriv i φ.val x) ^ 2 =
          (layerWeight i s c h x * φ.val x) ^ 2 +
            4 * h ^ 2 * s * (layerWeight i s c h x * φ.val x) * partialDeriv i φ.val x +
            4 * h ^ 4 * partialDeriv i φ.val x ^ 2 := by
        linear_combination (layerWeight i s c h x * φ.val x) ^ 2 * hs
      have hsq0 := sq_nonneg
        (s * (layerWeight i s c h x * φ.val x) + 2 * h ^ 2 * partialDeriv i φ.val x)
      have ha2 : (layerWeight i s c h x * φ.val x) ^ 2 ≤
          h ^ 2 * (layerDensity i s c h x * φ.val x ^ 2) := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hΨ2 (sq_nonneg _)
      have h2pos : 0 < 2 * h ^ 2 := by positivity
      have hkey : -s * (layerWeight i s c h x * (φ.val x * partialDeriv i φ.val x +
            φ.val x * partialDeriv i φ.val x)) * (2 * h ^ 2) ≤
          (1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) +
            2 * h ^ 2 * partialDeriv i φ.val x ^ 2) * (2 * h ^ 2) := by
        have e1 : -s * (layerWeight i s c h x * (φ.val x * partialDeriv i φ.val x +
            φ.val x * partialDeriv i φ.val x)) * (2 * h ^ 2) =
            -(4 * h ^ 2 * s * (layerWeight i s c h x * φ.val x) * partialDeriv i φ.val x) := by
          ring
        have e2 : (1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) +
            2 * h ^ 2 * partialDeriv i φ.val x ^ 2) * (2 * h ^ 2) =
            h ^ 2 * (layerDensity i s c h x * φ.val x ^ 2) +
              4 * h ^ 4 * partialDeriv i φ.val x ^ 2 := by
          ring
        rw [e1, e2]
        linarith
      exact le_of_mul_le_mul_right hkey h2pos
    · have hσ : (h - (s * x i - c)) / h ≤ 0 := by
        rw [div_le_iff₀ hh, zero_mul]
        linarith [not_lt.mp hl]
      have hΨ : layerWeight i s c h x = 0 := by
        rw [layerWeight, expNegInvGlue.zero_of_nonpos hσ, mul_zero]
      rw [hΨ, zero_mul, mul_zero]
      exact hR0
  · have h0 : φ.val x = 0 := test_val_eq_zero φ hx
    have hL : -s * (layerWeight i s c h x * (φ.val x * partialDeriv i φ.val x +
        φ.val x * partialDeriv i φ.val x)) = 0 := by
      rw [h0]
      ring
    rw [hL]
    exact hR0

private theorem integral_layerDensity_le {U : Set (Point d)} (i : Fin d) {s c h : ℝ}
    (hs : s * s = 1) (hh : 0 < h) (hU : ∀ x ∈ U, c < s * x i) (φ : TestFunction U) :
    ∫ x, layerDensity i s c h x * φ.val x ^ 2 ≤
      4 * h ^ 2 * ∫ x, {y : Point d | s * y i < c + h}.indicator
        (fun y => partialDeriv i φ.val y ^ 2) x := by
  have hΨ := contDiff_layerWeight i s c h
  have hdΨ : Continuous (partialDeriv i (layerWeight i s c h)) :=
    ((hΨ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hdφ : Continuous (partialDeriv i φ.val) :=
    ((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hdψ : Continuous (partialDeriv i (φ.mulSmooth φ.val φ.smooth).val) :=
    (((φ.mulSmooth φ.val φ.smooth).smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous
  have hIBP : (∫ x, layerWeight i s c h x * partialDeriv i (φ.mulSmooth φ.val φ.smooth).val x) =
      -(∫ x, partialDeriv i (layerWeight i s c h) x * (φ.mulSmooth φ.val φ.smooth).val x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdΨ.mul (φ.mulSmooth φ.val φ.smooth).smooth.continuous).integrable_of_hasCompactSupport
        (φ.mulSmooth φ.val φ.smooth).compact.mul_left)
      ((hΨ.continuous.mul hdψ).integrable_of_hasCompactSupport
        (((φ.mulSmooth φ.val φ.smooth).compact.fderiv_apply ℝ (Pi.single i 1)).mul_left))
      ((hΨ.continuous.mul (φ.mulSmooth φ.val φ.smooth).smooth.continuous).integrable_of_hasCompactSupport
        (φ.mulSmooth φ.val φ.smooth).compact.mul_left)
      (fun x _ => hΨ.differentiable (by simp) x)
      (fun x _ => (φ.mulSmooth φ.val φ.smooth).smooth.differentiable (by simp) x)
  have hl : (fun x => layerWeight i s c h x * partialDeriv i (φ.mulSmooth φ.val φ.smooth).val x) =
      fun x => layerWeight i s c h x *
        (φ.val x * partialDeriv i φ.val x + φ.val x * partialDeriv i φ.val x) := by
    funext x
    rw [partialDeriv_mulSmooth]
  have hr : (fun x => partialDeriv i (layerWeight i s c h) x *
      (φ.mulSmooth φ.val φ.smooth).val x) =
      fun x => s * (layerDensity i s c h x * φ.val x ^ 2) := by
    funext x
    rw [partialDeriv_layerWeight i hh.ne']
    change s * layerDensity i s c h x * (φ.val x * φ.val x) = _
    ring
  rw [hl, hr, integral_const_mul] at hIBP
  have hA : ∫ x, layerDensity i s c h x * φ.val x ^ 2 =
      ∫ x, -s * (layerWeight i s c h x *
        (φ.val x * partialDeriv i φ.val x + φ.val x * partialDeriv i φ.val x)) := by
    rw [integral_const_mul, hIBP]
    linear_combination (-(∫ x, layerDensity i s c h x * φ.val x ^ 2)) * hs
  have hsuppφ : ∀ {g : Point d → ℝ}, (∀ x, φ.val x = 0 → g x = 0) → HasCompactSupport g :=
    fun {g} hg => φ.compact.mono' fun x hx =>
      subset_tsupport _ (fun h0 => hx (hg x h0))
  have hint1 : Integrable fun x => -s * (layerWeight i s c h x *
      (φ.val x * partialDeriv i φ.val x + φ.val x * partialDeriv i φ.val x)) :=
    (continuous_const.mul (hΨ.continuous.mul ((φ.smooth.continuous.mul hdφ).add
      (φ.smooth.continuous.mul hdφ)))).integrable_of_hasCompactSupport
      (hsuppφ fun x h0 => by simp [h0])
  have hint2 : Integrable fun x => 1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) :=
    (continuous_const.mul ((continuous_layerDensity i s c h).mul
      (φ.smooth.continuous.pow 2))).integrable_of_hasCompactSupport
      (hsuppφ fun x h0 => by simp [h0])
  have hsq : Integrable fun y => partialDeriv i φ.val y ^ 2 :=
    (hdφ.pow 2).integrable_of_hasCompactSupport
      ((φ.compact.fderiv_apply ℝ (Pi.single i 1)).mono' fun x hx =>
        subset_tsupport _ (fun h0 => hx (by
          change partialDeriv i φ.val x ^ 2 = 0
          rw [show partialDeriv i φ.val x = 0 from h0]
          ring)))
  have hint3 : Integrable fun x => 2 * h ^ 2 * {y : Point d | s * y i < c + h}.indicator
      (fun y => partialDeriv i φ.val y ^ 2) x :=
    (hsq.indicator ((isOpen_lt (continuous_const.mul (continuous_apply i))
      continuous_const).measurableSet)).const_mul _
  have hmono : ∫ x, -s * (layerWeight i s c h x *
      (φ.val x * partialDeriv i φ.val x + φ.val x * partialDeriv i φ.val x)) ≤
      ∫ x, (1 / 2 * (layerDensity i s c h x * φ.val x ^ 2) +
        2 * h ^ 2 * {y : Point d | s * y i < c + h}.indicator
          (fun y => partialDeriv i φ.val y ^ 2) x) :=
    integral_mono hint1 (hint2.add hint3) (fun x => layer_pointwise i hs hh hU φ x)
  rw [← hA, integral_add hint2 hint3, integral_const_mul, integral_const_mul] at hmono
  linarith

/-! ### Passing to the zero-trace closure -/

private theorem continuous_weighted_sq {U : Set (Point d)} {ω : Point d → ℝ}
    (hωm : Measurable ω) (hω0 : ∀ x, 0 ≤ ω x) {K : ℝ} (hωK : ∀ x, ω x ≤ K) :
    Continuous fun v : Lp ℝ 2 (volume.restrict U) => ∫ x in U, ω x * (v x) ^ 2 := by
  have hmem : ∀ v : Lp ℝ 2 (volume.restrict U),
      MemLp (fun x => √(ω x) * v x) 2 (volume.restrict U) := fun v =>
    (Lp.memLp v).of_le_mul (c := √K)
      (hωm.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hωK x)) (abs_nonneg _))
  have hT : LipschitzWith (Real.toNNReal √K)
      (fun v : Lp ℝ 2 (volume.restrict U) => (hmem v).toLp (fun x => √(ω x) * v x)) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub ((hmem v).toLp (fun x => √(ω x) * v x))
        ((hmem w).toLp (fun x => √(ω x) * w x)), Lp.coeFn_sub v w, (hmem v).coeFn_toLp,
      (hmem w).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hωK x)) (norm_nonneg _)
  have heq : (fun v : Lp ℝ 2 (volume.restrict U) => ∫ x in U, ω x * (v x) ^ 2) =
      fun v => ‖(hmem v).toLp (fun x => √(ω x) * v x)‖ ^ 2 := by
    funext v
    rw [l2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hmem v).coeFn_toLp] with x hx
    rw [hx, mul_pow, Real.sq_sqrt (hω0 x)]
  rw [heq]
  exact (continuous_norm.comp hT.continuous).pow 2

private theorem indicator_one_mul_eq (S : Set (Point d)) (f : Point d → ℝ) (x : Point d) :
    S.indicator (fun _ => (1 : ℝ)) x * f x = S.indicator f x := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- **Poincaré inequality in a thin layer** for the zero-trace closure: on a measurable set in
the half-space `c < s xᵢ` (`s² = 1`),
`∫_{U ∩ {s xᵢ < c + h/2}} (w₀)² ≤ 4 e² h² ∫_{U ∩ {s xᵢ < c + h}} (wᵢ)²`. -/
theorem setIntegral_layer_sq_le {U : Set (Point d)} (hUm : MeasurableSet U) (i : Fin d)
    {s c h : ℝ} (hs : s * s = 1) (hh : 0 < h) (hU : ∀ x ∈ U, c < s * x i)
    {w : H1Product U} (hw : w ∈ zeroTraceSubmodule U) :
    ∫ x in U, {y : Point d | s * y i < c + h / 2}.indicator (fun y => (w 0 y) ^ 2) x ≤
      4 * Real.exp 2 * h ^ 2 *
        ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun y => (w i.succ y) ^ 2) x := by
  have hSm : MeasurableSet {y : Point d | s * y i < c + h} :=
    (isOpen_lt (continuous_const.mul (continuous_apply i)) continuous_const).measurableSet
  have hS2m : MeasurableSet {y : Point d | s * y i < c + h / 2} :=
    (isOpen_lt (continuous_const.mul (continuous_apply i)) continuous_const).measurableSet
  have hA := continuous_weighted_sq (U := U) (continuous_layerDensity i s c h).measurable
    (fun x => deriv_expNegInvGlue_nonneg _) (fun x => deriv_glue_le_two _)
  have hB := continuous_weighted_sq (U := U)
    (ω := {y : Point d | s * y i < c + h}.indicator fun _ => (1 : ℝ))
    (measurable_const.indicator hSm) (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (K := 1) (fun x => by
      by_cases hx : x ∈ {y : Point d | s * y i < c + h}
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact zero_le_one)
  have hc : IsClosed {v : H1Product U |
      ∫ x in U, layerDensity i s c h x * (v 0 x) ^ 2 ≤
        4 * h ^ 2 * ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x *
          (v i.succ x) ^ 2} :=
    isClosed_le (hA.comp (PiLp.continuous_apply 2 _ 0))
      (continuous_const.mul (hB.comp (PiLp.continuous_apply 2 _ i.succ)))
  have hsub : Set.range (testGraph (U := U)) ⊆ {v : H1Product U |
      ∫ x in U, layerDensity i s c h x * (v 0 x) ^ 2 ≤
        4 * h ^ 2 * ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x *
          (v i.succ x) ^ 2} := by
    rintro _ ⟨φ, rfl⟩
    show ∫ x in U, layerDensity i s c h x * (testGraph φ 0 x) ^ 2 ≤
      4 * h ^ 2 * ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x *
        (testGraph φ i.succ x) ^ 2
    simp only [testGraph, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ]
    have e1 : ∫ x in U, layerDensity i s c h x * ((test_memLp φ).toLp φ.val x) ^ 2 =
        ∫ x, layerDensity i s c h x * φ.val x ^ 2 := by
      calc ∫ x in U, layerDensity i s c h x * ((test_memLp φ).toLp φ.val x) ^ 2
          = ∫ x in U, layerDensity i s c h x * φ.val x ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(test_memLp φ).coeFn_toLp] with x hx
            rw [hx]
        _ = ∫ x, layerDensity i s c h x * φ.val x ^ 2 :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
              rw [test_val_eq_zero φ hx]
              ring
    have e2 : ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x *
        ((test_partial_memLp φ i).toLp (partialDeriv i φ.val) x) ^ 2 =
        ∫ x, {y : Point d | s * y i < c + h}.indicator
          (fun y => partialDeriv i φ.val y ^ 2) x := by
      calc ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x *
            ((test_partial_memLp φ i).toLp (partialDeriv i φ.val) x) ^ 2
          = ∫ x in U, {y : Point d | s * y i < c + h}.indicator
              (fun y => partialDeriv i φ.val y ^ 2) x := by
            refine integral_congr_ae ?_
            filter_upwards [(test_partial_memLp φ i).coeFn_toLp] with x hx
            rw [hx]
            exact indicator_one_mul_eq _ (fun y => partialDeriv i φ.val y ^ 2) x
        _ = ∫ x, {y : Point d | s * y i < c + h}.indicator
              (fun y => partialDeriv i φ.val y ^ 2) x :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
              by_cases hxS : x ∈ {y : Point d | s * y i < c + h}
              · rw [indicator_of_mem hxS]
                show partialDeriv i φ.val x ^ 2 = 0
                rw [test_partial_eq_zero φ i hx]
                ring
              · rw [indicator_of_notMem hxS]
    rw [e1, e2]
    exact integral_layerDensity_le i hs hh hU φ
  have hwi := closure_minimal hsub hc (mem_zeroTraceSubmodule.mp hw)
  have hw0 : Integrable (fun x => (w 0 x) ^ 2) (volume.restrict U) :=
    (Lp.memLp (w 0)).integrable_sq
  have hwΩ : Integrable (fun x => layerDensity i s c h x * (w 0 x) ^ 2) (volume.restrict U) :=
    (hw0.const_mul 2).mono'
      ((continuous_layerDensity i s c h).aestronglyMeasurable.mul hw0.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ layerDensity i s c h x from deriv_expNegInvGlue_nonneg _),
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (deriv_glue_le_two _) (sq_nonneg _))
  have hexp : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc ∫ x in U, {y : Point d | s * y i < c + h / 2}.indicator (fun y => (w 0 y) ^ 2) x
      ≤ ∫ x in U, Real.exp 2 * (layerDensity i s c h x * (w 0 x) ^ 2) := by
        refine setIntegral_mono_on (hw0.indicator hS2m) (hwΩ.const_mul _) hUm fun x hx => ?_
        have hΩ0 : 0 ≤ layerDensity i s c h x := deriv_expNegInvGlue_nonneg _
        by_cases hx2 : x ∈ {y : Point d | s * y i < c + h / 2}
        · rw [indicator_of_mem hx2]
          have hx2' : s * x i < c + h / 2 := hx2
          have hσ1 : 1 / 2 ≤ (h - (s * x i - c)) / h := by
            rw [le_div_iff₀ hh]
            linarith
          have hσ2 : (h - (s * x i - c)) / h ≤ 1 := by
            rw [div_le_one hh]
            linarith [hU x hx]
          have hΩ : Real.exp (-2) ≤ layerDensity i s c h x := exp_neg_two_le_deriv_glue hσ1 hσ2
          have h1 : 1 ≤ Real.exp 2 * layerDensity i s c h x := by
            rw [← hexp]
            exact mul_le_mul_of_nonneg_left hΩ (Real.exp_pos 2).le
          calc (w 0 x) ^ 2 = 1 * (w 0 x) ^ 2 := (one_mul _).symm
            _ ≤ (Real.exp 2 * layerDensity i s c h x) * (w 0 x) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = Real.exp 2 * (layerDensity i s c h x * (w 0 x) ^ 2) := by ring
        · rw [indicator_of_notMem hx2]
          exact mul_nonneg (Real.exp_pos 2).le (mul_nonneg hΩ0 (sq_nonneg _))
    _ = Real.exp 2 * ∫ x in U, layerDensity i s c h x * (w 0 x) ^ 2 := integral_const_mul _ _
    _ ≤ Real.exp 2 * (4 * h ^ 2 * ∫ x in U,
          {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x * (w i.succ x) ^ 2) :=
        mul_le_mul_of_nonneg_left hwi (Real.exp_pos 2).le
    _ = 4 * Real.exp 2 * h ^ 2 *
          ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun y => (w i.succ y) ^ 2) x := by
        have he : ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun _ => (1 : ℝ)) x *
            (w i.succ x) ^ 2 =
            ∫ x in U, {y : Point d | s * y i < c + h}.indicator (fun y => (w i.succ y) ^ 2) x :=
          integral_congr_ae (Eventually.of_forall fun x =>
            indicator_one_mul_eq _ (fun y => (w i.succ y) ^ 2) x)
        rw [he]
        ring

end
end PercolationClusterHomogenization.Continuum
