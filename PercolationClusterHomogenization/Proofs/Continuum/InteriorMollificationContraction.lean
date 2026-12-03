import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationL2
import PercolationClusterHomogenization.Proofs.Continuum.KernelJensen

/-!
# Square-integrable interior mollification

A probability kernel contracts the square integral of a zero extension.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal Convolution

/-- Almost every translated square is integrable against the kernel density. -/
theorem ae_integrable_translated_sq_withDensity {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {f ρ : Point d → ℝ} (hf : Measurable f)
    (hfLp : MemLp f 2 (volume.restrict U)) (hρ : Measurable ρ)
    (hρ_mass : (∫⁻ y, ENNReal.ofReal (ρ y)) = 1) :
    ∀ᵐ x : Point d, Integrable (fun y => (U.indicator f (x - y)) ^ 2)
      (volume.withDensity (fun y => ENNReal.ofReal (ρ y))) := by
  have hf_ind : MemLp (U.indicator f) 2 volume := by
    rwa [memLp_indicator_iff_restrict hU]
  have hsqi : Integrable (fun x => (U.indicator f x) ^ 2) :=
    (memLp_two_iff_integrable_sq (hf.indicator hU).aestronglyMeasurable).mp hf_ind
  have hsqfin : (∫⁻ x, ENNReal.ofReal ((U.indicator f x) ^ 2)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)).mp hsqi.2
  have hmeas : Measurable (fun p : Point d × Point d => ENNReal.ofReal (ρ p.2) *
      ENNReal.ofReal ((U.indicator f (p.1 - p.2)) ^ 2)) :=
    (hρ.ennreal_ofReal.comp measurable_snd).mul
      ((((hf.indicator hU).comp (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal)
  have htotal : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ y) *
      ENNReal.ofReal ((U.indicator f (x - y)) ^ 2)) ≠ ∞ := by
    rw [lintegral_interiorMollification_weighted_sq hU hf hρ, hρ_mass, one_mul]
    exact hsqfin.ne
  filter_upwards [ae_lt_top hmeas.lintegral_prod_right' htotal] with x hx
  have htrans : Measurable (fun y => (U.indicator f (x - y)) ^ 2) :=
    ((hf.indicator hU).comp (measurable_const.sub measurable_id)).pow_const 2
  refine ⟨htrans.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg _),
    lintegral_withDensity_eq_lintegral_mul volume hρ.ennreal_ofReal htrans.ennreal_ofReal]
  exact hx

/-- Mollification by a nonnegative probability kernel contracts the L² seminorm. -/
theorem eLpNorm_interiorMollification_le_of_measurable {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {f ρ : Point d → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (volume.restrict U))
    (hρm : Measurable ρ)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_mass : (∫⁻ y, ENNReal.ofReal (ρ y)) = 1) :
    eLpNorm (interiorMollification U f ρ) 2 volume ≤ eLpNorm f 2 (volume.restrict U) := by
  have hpoint : ∀ᵐ x : Point d,
      ENNReal.ofReal ((interiorMollification U f ρ x) ^ 2) ≤
        ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal ((U.indicator f (x - y)) ^ 2) := by
    filter_upwards [ae_integrable_translated_sq_withDensity hU hf hfLp hρm hρ_mass] with x hx
    have htrans : Measurable (fun y => U.indicator f (x - y)) :=
      (hf.indicator hU).comp (measurable_const.sub measurable_id)
    have hweighted : Integrable (fun y => ρ y * (U.indicator f (x - y)) ^ 2) := by
      refine ⟨(hρm.mul (htrans.pow_const 2)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
        mul_nonneg (hρ_nonneg y) (sq_nonneg _))]
      simp_rw [ENNReal.ofReal_mul (hρ_nonneg _)]
      have hi := (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun y => sq_nonneg _)).mp hx.2
      rw [lintegral_withDensity_eq_lintegral_mul volume hρm.ennreal_ofReal
        (htrans.pow_const 2).ennreal_ofReal] at hi
      exact hi
    have hj := sq_integral_mul_le_integral_mul_sq hρm hρ_nonneg hρ_mass htrans hx
    have hconv : interiorMollification U f ρ x =
        ∫ y, ρ y * U.indicator f (x - y) := by
      rw [interiorMollification, ← convolution_flip]
      simp [convolution_def]
    rw [hconv]
    calc
      ENNReal.ofReal ((∫ y, ρ y * U.indicator f (x - y)) ^ 2) ≤
          ENNReal.ofReal (∫ y, ρ y * (U.indicator f (x - y)) ^ 2) := ENNReal.ofReal_le_ofReal hj
      _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hweighted
          (Filter.Eventually.of_forall fun y => mul_nonneg (hρ_nonneg y) (sq_nonneg _))]
        simp_rw [ENNReal.ofReal_mul (hρ_nonneg _)]
  have hsq : (∫⁻ x, ENNReal.ofReal ((interiorMollification U f ρ x) ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal ((U.indicator f x) ^ 2) := by
    calc
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ y) *
          ENNReal.ofReal ((U.indicator f (x - y)) ^ 2) := lintegral_mono_ae hpoint
      _ = _ := by rw [lintegral_interiorMollification_weighted_sq hU hf hρm, hρ_mass, one_mul]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  have henorm (r : ℝ) : ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg r) 2, sq_abs]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ENNReal)) (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ENNReal)) (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, henorm]
  exact ENNReal.rpow_le_rpow hsq (by norm_num)

/-- Mollification contracts the L² seminorm for any representative. -/
theorem eLpNorm_interiorMollification_le {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {f ρ : Point d → ℝ}
    (hfLp : MemLp f 2 (volume.restrict U)) (hρ : Measurable ρ)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_mass : (∫⁻ y, ENNReal.ofReal (ρ y)) = 1) :
    eLpNorm (interiorMollification U f ρ) 2 volume ≤ eLpNorm f 2 (volume.restrict U) := by
  let g := hfLp.aestronglyMeasurable.mk f
  have hg : Measurable g := hfLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume.restrict U] g := hfLp.aestronglyMeasurable.ae_eq_mk
  have hgLp : MemLp g 2 (volume.restrict U) := MemLp.ae_eq hfg hfLp
  have hind : U.indicator f =ᵐ[volume] U.indicator g :=
    (ae_eq_restrict_iff_indicator_ae_eq hU).mp hfg
  have hconv : interiorMollification U f ρ = interiorMollification U g ρ :=
    convolution_congr (ContinuousLinearMap.mul ℝ ℝ) hind (Filter.EventuallyEq.rfl)
  rw [hconv, eLpNorm_congr_ae hfg]
  exact eLpNorm_interiorMollification_le_of_measurable hU hg hgLp hρ hρ_nonneg hρ_mass

end PercolationClusterHomogenization.Continuum
