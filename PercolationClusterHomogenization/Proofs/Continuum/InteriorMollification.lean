import PercolationClusterHomogenization.Proofs.Continuum.InteriorWeakEquation

/-!
# Interior mollification of weak harmonic functions

Translated compact kernels test the original weak gradient at points where their
support lies in the domain.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators Convolution Topology

noncomputable section

/-- A reflected and translated kernel is a test when its support fits in the domain. -/
def translatedKernelTest {d : ℕ} {U : Set (Point d)} (ρ : Point d → ℝ)
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Point d)
    (hfit : ∀ y, x - y ∈ tsupport ρ → y ∈ U) : TestFunction U where
  val := fun y => ρ (x - y)
  smooth := hρ.comp (contDiff_const.sub contDiff_id)
  compact := hc.comp_homeomorph (Homeomorph.subLeft x)
  supported := by
    intro y hy
    apply hfit y
    have heq := tsupport_comp_eq_preimage ρ (Homeomorph.subLeft x)
    exact (Set.ext_iff.mp heq y).mp hy

/-- Differentiating the translated test in its integration variable changes the sign. -/
theorem partialDeriv_translatedKernelTest {d : ℕ} {U : Set (Point d)}
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (x : Point d)
    (hfit : ∀ y, x - y ∈ tsupport ρ → y ∈ U) (i : Fin d) (y : Point d) :
    partialDeriv i (translatedKernelTest ρ hρ hc x hfit).val y =
      -partialDeriv i ρ (x - y) := by
  change fderiv ℝ (fun z => ρ (x - z)) y (Pi.single i 1) =
    -(fderiv ℝ ρ (x - y) (Pi.single i 1))
  have h := ((hρ.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)
  change HasFDerivAt (fun z => ρ (x - z)) _ y at h
  rw [h.fderiv]
  simp

/-- The original weak derivative commutes with a translated compact kernel. -/
theorem IsWeakPartial.test_translated_kernel {d : ℕ} {U : Set (Point d)}
    {u g : Point d → ℝ} {i : Fin d} (hu : IsWeakPartial U u g i)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (x : Point d)
    (hfit : ∀ y, x - y ∈ tsupport ρ → y ∈ U) :
    (∫ y in U, u y * partialDeriv i ρ (x - y)) =
      ∫ y in U, g y * ρ (x - y) := by
  have h := (hu (translatedKernelTest ρ hρ hc x hfit)).2.2
  simp only [partialDeriv_translatedKernelTest, mul_neg, integral_neg, neg_inj] at h
  exact h

/-- The convolved original gradient has vanishing divergence at every fitting point. -/
theorem IsScalarHarmonic.test_translated_kernel {d : ℕ} {U : Set (Point d)}
    {a : ℝ} {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (x : Point d)
    (hfit : ∀ y, x - y ∈ tsupport ρ → y ∈ U) :
    (∑ i, ∫ y in U, v.grad i y * partialDeriv i ρ (x - y)) = 0 := by
  have h := hv.test ha (translatedKernelTest ρ hρ hc x hfit)
  simp only [partialDeriv_translatedKernelTest, mul_neg, integral_neg,
    Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

/-- Extend a function by zero on the complement and convolve it with a kernel. -/
def interiorMollification {d : ℕ} (U : Set (Point d)) (f ρ : Point d → ℝ) :
    Point d → ℝ :=
  (U.indicator f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ

/-- Zero extensions of square-integrable functions on a finite-measure domain are integrable. -/
theorem integrable_indicator_of_memLp {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) : Integrable (U.indicator f) := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite
  rw [integrable_indicator_iff hU]
  exact hf.integrable (by norm_num)

/-- Convolution of a finite-domain zero extension with a smooth compact kernel is smooth. -/
theorem contDiff_interiorMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f ρ : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) : ContDiff ℝ (⊤ : ℕ∞) (interiorMollification U f ρ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_indicator_of_memLp hU hfinite hf).locallyIntegrable hρ

/-- The derivative of the mollification is obtained by differentiating the kernel. -/
theorem partialDeriv_interiorMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) {f ρ : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i : Fin d) (x : Point d) :
    partialDeriv i (interiorMollification U f ρ) x =
      ∫ y in U, f y * partialDeriv i ρ (x - y) := by
  have hli := (integrable_indicator_of_memLp hU hfinite hf).locallyIntegrable
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hli (hρ.of_le (by simp)) x
  change fderiv ℝ (U.indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x
      (Pi.single i 1) = _
  rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hli
    (hc.fderiv ℝ) ((hρ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous)]
  change (∫ y, U.indicator f y * partialDeriv i ρ (x - y)) = _
  rw [← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U <;> simp [hy]

/-- The mollified function has the mollified weak gradient wherever the kernel fits. -/
theorem WeakW1.partialDeriv_interiorMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (v : WeakW1 U 2)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (i : Fin d) (x : Point d)
    (hfit : ∀ y, x - y ∈ tsupport ρ → y ∈ U) :
    partialDeriv i (interiorMollification U v.value ρ) x =
      interiorMollification U (v.grad i) ρ x := by
  rw [PercolationClusterHomogenization.Continuum.partialDeriv_interiorMollification
    hU hfinite v.value_memLp hρ hc]
  rw [(v.weak_grad i).test_translated_kernel ρ hρ hc x hfit]
  change _ = ∫ y, U.indicator (v.grad i) y * ρ (x - y)
  rw [← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U <;> simp [hy]

/-- The mollified original gradient has zero divergence at every fitting point. -/
theorem IsScalarHarmonic.div_interiorMollification {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤)
    {a : ℝ} {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (x : Point d)
    (hfit : ∀ y, x - y ∈ tsupport ρ → y ∈ U) :
    (∑ i, partialDeriv i (interiorMollification U (v.grad i) ρ) x) = 0 := by
  simp_rw [partialDeriv_interiorMollification hU hfinite (v.grad_memLp _) hρ hc]
  exact hv.test_translated_kernel ha ρ hρ hc x hfit

/-- The mollified value is pointwise harmonic on every open set where the kernel fits. -/
theorem IsScalarHarmonic.laplacian_interiorMollification {d : ℕ} {U V : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (hV : IsOpen V)
    {a : ℝ} {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ)
    (hfit : ∀ x ∈ V, ∀ y, x - y ∈ tsupport ρ → y ∈ U)
    {x : Point d} (hx : x ∈ V) :
    (∑ i, partialDeriv i (partialDeriv i (interiorMollification U v.value ρ)) x) = 0 := by
  have heq (i : Fin d) :
      partialDeriv i (partialDeriv i (interiorMollification U v.value ρ)) x =
        partialDeriv i (interiorMollification U (v.grad i) ρ) x := by
    have he : partialDeriv i (interiorMollification U v.value ρ) =ᶠ[𝓝 x]
        interiorMollification U (v.grad i) ρ := by
      filter_upwards [hV.mem_nhds hx] with z hz
      exact v.partialDeriv_interiorMollification hU hfinite ρ hρ hc i z (hfit z hz)
    exact congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1))
      (he.fderiv_eq (𝕜 := ℝ))
  simp_rw [heq]
  exact hv.div_interiorMollification hU hfinite ha ρ hρ hc x (hfit x hx)

end
end PercolationClusterHomogenization.Continuum
