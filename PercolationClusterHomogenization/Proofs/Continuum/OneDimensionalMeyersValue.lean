import PercolationClusterHomogenization.Proofs.Continuum.OneDimensionalMeyersGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-dimensional Sobolev values

The coordinate map transports a weak Sobolev graph to its interval.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The value and gradient of a one-dimensional Sobolev graph are integrable on the interval,
where they satisfy the usual distributional derivative identity. -/
theorem weakW1_coordinate_interval (m : ℕ) (a : Point 1)
    (u : WeakW1 (triadicOpenCube m a) 2) :
    let I := Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1))
    let v : ℝ → ℝ := fun x => u.value (coordinateEquiv.symm x)
    let g : ℝ → ℝ := fun x => u.grad 0 (coordinateEquiv.symm x)
    IntegrableOn v I ∧ IntegrableOn g I ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ I →
        (∫ x in I, v x * deriv φ x) = -(∫ x in I, g x * φ x) := by
  dsimp only
  have he (x : Point 1) : Function.const (Fin 1) (x 0) = x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  have hpres := measurePreserving_coordinate_triadicOpenCube m a
  letI := isFiniteMeasure_triadicOpenCube m a
  have hint (f : Point 1 → ℝ) (hf : MemLp f 2 (volume.restrict (triadicOpenCube m a))) :
      IntegrableOn (fun t => f (coordinateEquiv.symm t))
        (Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1))) := by
    apply (hpres.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp
    simpa [Function.comp_def, coordinateEquiv, he] using hf.integrable (by norm_num)
  refine ⟨hint u.value u.value_memLp, hint (u.grad 0) (u.grad_memLp 0), ?_⟩
  intro φ hφ hφc hφs
  let ψ := intervalTest m a φ hφ hφc hφs
  have hw := (u.weak_grad 0 ψ).2.2
  have hi (f : ℝ → ℝ) := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f
      (Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)))
  have hl := hi (fun t => u.value (coordinateEquiv.symm t) * deriv φ t)
  have hr := hi (fun t => u.grad 0 (coordinateEquiv.symm t) * φ t)
  change (∫ x in coordinateEquiv ⁻¹' Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)),
    u.value (coordinateEquiv.symm (coordinateEquiv x)) * deriv φ (coordinateEquiv x)) = _ at hl
  change (∫ x in coordinateEquiv ⁻¹' Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)),
    u.grad 0 (coordinateEquiv.symm (coordinateEquiv x)) * φ (coordinateEquiv x)) = _ at hr
  rw [coordinateEquiv_preimage_interval] at hl hr
  rw [← hl, ← hr]
  simp only [ψ, partialDeriv_intervalTest] at hw
  simpa [ψ, intervalTest, coordinateEquiv, he] using hw

/-- An interval integral is a weak primitive of its integrand. -/
theorem integral_primitive_mul_deriv {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b)) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : tsupport φ ⊆ Ioo a b) :
    (∫ x in Ioo a b, (∫ y in a..x, g y) * deriv φ x) =
      -(∫ x in Ioo a b, g x * φ x) := by
  let P : ℝ → ℝ := fun x => ∫ y in a..x, g y
  have hi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg
  have hP : AbsolutelyContinuousOnInterval P a b :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    ((hφ.of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφs h).1.ne rfl)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφs h).2.ne rfl)
  have hder : ∀ᵐ x ∂volume.restrict (Ioo a b), deriv P x = g x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi.ae_hasDerivAt_integral] with x hx hxi
    exact (hx (by simpa [uIcc_of_le hab.le] using Ioo_subset_Icc_self hxi)
      a (by simp)).deriv
  have heq : (∫ x in Ioo a b, deriv P x * φ x) = ∫ x in Ioo a b, g x * φ x :=
    integral_congr_ae (hder.mono fun x hx => congrArg (fun t => t * φ x) hx)
  have hparts := hP.integral_mul_deriv_eq_deriv_mul hφac
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, heq] at hparts
  simpa [P, hφa, hφb] using hparts


/-- An integrable weak derivative gives a bounded representative on a bounded interval. -/
theorem memLp_of_interval_weak_derivative {a b : ℝ} (hab : a < b) {v g : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo a b)) (hg : IntegrableOn g (Ioo a b))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ x in Ioo a b, v x * deriv φ x) = -(∫ x in Ioo a b, g x * φ x))
    (p : ℝ≥0∞) : MemLp v p (volume.restrict (Ioo a b)) := by
  let P : ℝ → ℝ := fun x => ∫ y in a..x, g y
  letI : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg
  have hP : AbsolutelyContinuousOnInterval P a b :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hPc : ContinuousOn P (Icc a b) := by
    simpa [uIcc_of_le hab.le] using hP.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hPc.norm
  have hPlp (q : ℝ≥0∞) : MemLp P q (volume.restrict (Ioo a b)) := by
    apply MemLp.of_bound ((hPc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact hC ⟨x, Ioo_subset_Icc_self hx, rfl⟩
  have hPi : IntegrableOn P (Ioo a b) := (hPlp 1).integrable (by norm_num)
  obtain ⟨c, hc⟩ := ae_eq_const_of_integral_mul_deriv_eq_zero hab (hv.sub hPi) (by
    intro φ hφ hφc hφs
    have hvφ : Integrable (fun x => v x * deriv φ x) (volume.restrict (Ioo a b)) := by
      simpa [smul_eq_mul, mul_comm] using
        hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (hφ.continuous_deriv (by simp)) hφc.deriv
    have hPφ : Integrable (fun x => P x * deriv φ x) (volume.restrict (Ioo a b)) := by
      simpa [smul_eq_mul, mul_comm] using
        hPi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (hφ.continuous_deriv (by simp)) hφc.deriv
    have hw := hweak φ hφ hφc hφs
    have hp := integral_primitive_mul_deriv hab hg φ hφ hφs
    change (∫ x in Ioo a b, P x * deriv φ x) = _ at hp
    change (∫ x in Ioo a b, (v x - P x) * deriv φ x) = 0
    simp_rw [sub_mul]
    rw [integral_sub hvφ hPφ, hw, hp, sub_self])
  have heq : (fun x => P x + c) =ᵐ[volume.restrict (Ioo a b)] v := by
    filter_upwards [hc] with x hx
    change v x - P x = c at hx
    linarith
  exact MemLp.ae_eq heq ((hPlp p).add (memLp_const c))

/-- A one-dimensional Sobolev value belongs to every Lebesgue space on the cube. -/
theorem memLp_value_one (m : ℕ) (a : Point 1)
    (u : WeakW1 (triadicOpenCube m a) 2) (p : ℝ≥0∞) :
    MemLp u.value p (volume.restrict (triadicOpenCube m a)) := by
  by_cases hm : m = 0
  · subst m
    exact memLp_triadicOpenCube_zero (by norm_num) a p _
  · have hab : a 0 < a 0 + ((3 : ℝ) ^ m - 1) := by
      have hp : (1 : ℝ) < 3 ^ m := one_lt_pow₀ (by norm_num) hm
      linarith
    have h := weakW1_coordinate_interval m a u
    have hv := memLp_of_interval_weak_derivative hab h.1 h.2.1 h.2.2 p
    have hpres := measurePreserving_coordinate_triadicOpenCube m a
    have he (x : Point 1) : Function.const (Fin 1) (x 0) = x := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
    simpa [Function.comp_def, coordinateEquiv, he] using hv.comp_measurePreserving hpres

/-- The one-dimensional scalar forced equation satisfies the cube Meyers estimate. -/
theorem oneDimensional_cubeDivergenceMeyers (t : ℝ) (ht : 2 < t) :
    CubeDivergenceMeyers 1 1 t := by
  obtain ⟨r, hr, hrt, K, hK, hgrad⟩ := oneDimensional_meyers_gradient t ht
  refine ⟨r, hr, hrt, K, hK, ?_⟩
  intro m a u F hF2 htrace hu hFr
  obtain ⟨hgradLp, hbound⟩ := hgrad m a u F hF2 htrace hu hFr
  exact ⟨memLp_value_one m a u _, hgradLp, hbound⟩

end
end PercolationClusterHomogenization.Continuum
