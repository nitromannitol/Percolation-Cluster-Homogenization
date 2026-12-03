import PercolationClusterHomogenization.Proofs.Continuum.OneDimensionalForcedResidual
import PercolationClusterHomogenization.Proofs.Continuum.IntervalWeakConstancy
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev

/-!
# One-dimensional forced residual on a cube

The one-dimensional forced residual is constant almost everywhere on a nonempty cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The unique coordinate identifies one-dimensional points with the real line. -/
def coordinateEquiv : Point 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

/-- The coordinate map identifies a cube with its open interval. -/
theorem coordinateEquiv_preimage_interval (m : ℕ) (a : Point 1) :
    coordinateEquiv ⁻¹' Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)) =
      triadicOpenCube m a := by
  ext x
  simp only [mem_preimage, mem_Ioo, triadicOpenCube, mem_setOf_eq]
  change (a 0 < x 0 ∧ x 0 < a 0 + ((3 : ℝ) ^ m - 1)) ↔ _
  constructor
  · intro h i
    have : i = 0 := Subsingleton.elim _ _
    simpa only [this] using h
  · intro h
    exact h 0

/-- Evaluation at the unique coordinate preserves the restricted cube measure. -/
theorem measurePreserving_coordinate_triadicOpenCube (m : ℕ) (a : Point 1) :
    MeasurePreserving (fun x : Point 1 => x 0) (volume.restrict (triadicOpenCube m a))
      (volume.restrict (Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)))) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).restrict_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)))
  change MeasurePreserving coordinateEquiv
    (volume.restrict (coordinateEquiv ⁻¹' Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)))) _ at h
  rw [coordinateEquiv_preimage_interval] at h
  exact h

/-- Pull back a smooth interval test to the one-dimensional cube. -/
def intervalTest (m : ℕ) (a : Point 1) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1))) :
    TestFunction (triadicOpenCube m a) where
  val := φ ∘ coordinateEquiv
  smooth := hφ.comp coordinateEquiv.toContinuousLinearMap.contDiff
  compact := hφc.comp_homeomorph coordinateEquiv.toHomeomorph
  supported := by
    change tsupport (φ ∘ coordinateEquiv.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage φ coordinateEquiv.toHomeomorph,
      ← coordinateEquiv_preimage_interval m a]
    exact preimage_mono hφs

/-- The derivative of a pulled-back interval test is its ordinary derivative. -/
theorem partialDeriv_intervalTest (m : ℕ) (a : Point 1) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1))) (x : Point 1) :
    partialDeriv 0 (intervalTest m a φ hφ hφc hφs).val x = deriv φ (x 0) := by
  change fderiv ℝ (φ ∘ coordinateEquiv) x (Pi.single 0 1) = deriv φ (x 0)
  rw [fderiv_comp x (hφ.differentiable (by simp) _)
    coordinateEquiv.differentiableAt, coordinateEquiv.fderiv]
  simp [coordinateEquiv, ContinuousLinearMap.comp_apply]

/-- The gradient minus the forcing is almost everywhere constant on a nonempty cube. -/
theorem ae_scalarForced_residual_eq_const {m : ℕ} (hm : 0 < m) (a : Point 1)
    (u : WeakW1 (triadicOpenCube m a) 2) (F : Fin 1 → Point 1 → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m a)))
    (hu : IsScalarForced 1 u F hF) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (triadicOpenCube m a), u.grad 0 x - F 0 x = c := by
  have he (x : Point 1) : Function.const (Fin 1) (x 0) = x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  let r := scalarForcedResidual u F hF hu
  let g : ℝ → ℝ := fun t => r.value (coordinateEquiv.symm t)
  have hpres := measurePreserving_coordinate_triadicOpenCube m a
  letI := isFiniteMeasure_triadicOpenCube m a
  have hr : Integrable r.value (volume.restrict (triadicOpenCube m a)) :=
    r.value_memLp.integrable (by norm_num)
  have hg : IntegrableOn g (Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1))) := by
    apply (hpres.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mp
    simpa [Function.comp_def, g, coordinateEquiv, he] using hr
  have hab : a 0 < a 0 + ((3 : ℝ) ^ m - 1) := by
    have hp : (1 : ℝ) < 3 ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hm)
    linarith
  obtain ⟨c, hc⟩ := ae_eq_const_of_integral_mul_deriv_eq_zero hab hg (by
    intro φ hφ hφc hφs
    let ψ := intervalTest m a φ hφ hφc hφs
    have hw := (r.weak_grad 0 ψ).2.2
    have hi := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
      (fun t : ℝ => g t * deriv φ t) (Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)))
    change (∫ x in coordinateEquiv ⁻¹' Ioo (a 0) (a 0 + ((3 : ℝ) ^ m - 1)),
      g (coordinateEquiv x) * deriv φ (coordinateEquiv x)) = _ at hi
    rw [coordinateEquiv_preimage_interval] at hi
    have hzero : (∫ x in triadicOpenCube m a, r.value x * deriv φ (x 0)) = 0 := by
      simpa only [ψ, partialDeriv_intervalTest, r, scalarForcedResidual, zero_mul, integral_zero,
        neg_zero] using hw
    rw [← hi]
    simpa [g, coordinateEquiv, he] using hzero)
  refine ⟨c, ?_⟩
  have hc' := hpres.quasiMeasurePreserving.ae hc
  simpa [g, r, scalarForcedResidual, coordinateEquiv, he] using hc'

end
end PercolationClusterHomogenization.Continuum
