import PercolationClusterHomogenization.Proofs.Continuum.DiscreteLaplacianConsistency
import PercolationClusterHomogenization.Proofs.Continuum.ThinLayerPoincare

/-!
# Weak gradients and pointwise values of smooth representatives

If a weak Sobolev graph on an open set of finite measure agrees almost everywhere with a
function smooth on the set, its weak derivatives agree almost everywhere with the classical
ones: both satisfy the integration by parts identity against every test, and the fundamental
lemma of the calculus of variations applies to their difference.

At a point `x` whose closed ball of radius `R > r` lies in the set, a smooth function `h` with
vanishing Laplacian and a function `F` constant on `closedBall x r` satisfy
`(h x − F x)² ≤ K ∫_{closedBall x r} (h − F)²` for every `K ≥ sup κ_r`: by the mean value
property `h x − F x` is the `κ_r`-average of `h − F`, and the square of an average is at most
the average of the square.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- A continuous function supported in an open set, times a function continuous on the set, is
continuous. -/
theorem continuous_mul_of_tsupport_subset {U : Set (Point d)} (hU : IsOpen U)
    {k f : Point d → ℝ} (hk : Continuous k) (hkU : tsupport k ⊆ U) (hf : ContinuousOn f U) :
    Continuous fun y => k y * f y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ U
  · exact hk.continuousAt.mul (hf.continuousAt (hU.mem_nhds hy))
  · have hyt : y ∉ tsupport k := fun h' => hy (hkU h')
    have h0 : (fun y => k y * f y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyt] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
    exact continuousAt_const.congr h0.symm

/-- Integration by parts between a function smooth on an open set and a supported test. -/
theorem integral_mul_partialDeriv_test {U : Set (Point d)} (hU : IsOpen U) {h : Point d → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) (φ : TestFunction U) (i : Fin d) :
    (∫ x, h x * partialDeriv i φ.val x) = -(∫ x, partialDeriv i h x * φ.val x) := by
  have hdφ : Continuous (partialDeriv i φ.val) :=
    ((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  have hdφU : tsupport (partialDeriv i φ.val) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans φ.supported
  have hdh : ContinuousOn (partialDeriv i h) U :=
    (hh.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have h1 : Continuous fun x => partialDeriv i h x * φ.val x :=
    (continuous_mul_of_tsupport_subset hU φ.smooth.continuous φ.supported hdh).congr
      fun x => mul_comm _ _
  have h2 : Continuous fun x => h x * partialDeriv i φ.val x :=
    (continuous_mul_of_tsupport_subset hU hdφ hdφU hh.continuousOn).congr fun x => mul_comm _ _
  have h3 : Continuous fun x => h x * φ.val x :=
    (continuous_mul_of_tsupport_subset hU φ.smooth.continuous φ.supported hh.continuousOn).congr
      fun x => mul_comm _ _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h1.integrable_of_hasCompactSupport φ.compact.mul_left)
    (h2.integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv φ.compact i).mul_left)
    (h3.integrable_of_hasCompactSupport φ.compact.mul_left)
    (fun x hx => (hh.contDiffAt (hU.mem_nhds (φ.supported hx))).differentiableAt (by simp))
    (fun x _ => φ.smooth.differentiable (by simp) x)

/-- **Weak derivatives of a smooth representative are its classical derivatives.** -/
theorem ae_eq_partialDeriv_of_ae_eq {U : Set (Point d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) {h : Point d → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    {v : WeakW1 U 2} (hv : v.value =ᵐ[volume.restrict U] h) (i : Fin d) :
    v.grad i =ᵐ[volume.restrict U] partialDeriv i h := by
  have hUm := hU.measurableSet
  haveI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin
  have hgi : IntegrableOn (v.grad i) U := (v.grad_memLp i).integrable one_le_two
  have hdh : ContinuousOn (partialDeriv i h) U :=
    (hh.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hloc : LocallyIntegrableOn (fun x => v.grad i x - partialDeriv i h x) U volume :=
    hgi.locallyIntegrableOn.sub (hdh.locallyIntegrableOn hUm)
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g hg hgc hgU
    let φ : TestFunction U := ⟨g, hg, hgc, hgU⟩
    have hw := v.weak_grad i φ
    have hdg : Continuous (partialDeriv i g) :=
      ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    have hdgU : tsupport (partialDeriv i g) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ _).trans hgU
    have hgdh : Continuous fun x => g x * partialDeriv i h x :=
      continuous_mul_of_tsupport_subset hU hg.continuous hgU hdh
    have hibp := integral_mul_partialDeriv_test hU hh φ i
    have e0 : ∫ x, g x • (v.grad i x - partialDeriv i h x) =
        ∫ x in U, g x • (v.grad i x - partialDeriv i h x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hgU h')), zero_smul]).symm
    have hint1 : Integrable (fun x => g x * v.grad i x) (volume.restrict U) :=
      hw.2.1.congr (Eventually.of_forall fun x => mul_comm _ _)
    have hint2 : Integrable (fun x => g x * partialDeriv i h x) (volume.restrict U) :=
      (hgdh.integrable_of_hasCompactSupport hgc.mul_right).restrict
    have e1 : ∫ x in U, g x • (v.grad i x - partialDeriv i h x) =
        (∫ x in U, g x * v.grad i x) - ∫ x in U, g x * partialDeriv i h x := by
      simp_rw [smul_eq_mul, mul_sub]
      exact integral_sub hint1 hint2
    have hw2 : ∫ x in U, v.value x * partialDeriv i g x = -∫ x in U, v.grad i x * g x :=
      hw.2.2
    have e2 : ∫ x in U, g x * v.grad i x = -∫ x in U, v.value x * partialDeriv i g x := by
      rw [hw2, neg_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have e3 : ∫ x in U, v.value x * partialDeriv i g x = ∫ x, h x * partialDeriv i g x := by
      calc ∫ x in U, v.value x * partialDeriv i g x = ∫ x in U, h x * partialDeriv i g x := by
            refine integral_congr_ae ?_
            filter_upwards [hv] with x hx
            rw [hx]
        _ = ∫ x, h x * partialDeriv i g x :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
              rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hdgU h')), mul_zero]
    have e4 : ∫ x, partialDeriv i h x * g x = ∫ x in U, g x * partialDeriv i h x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (f := fun x => partialDeriv i h x * g x) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hgU h')), mul_zero]]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    change ∫ x, h x * partialDeriv i g x = -(∫ x, partialDeriv i h x * g x) at hibp
    rw [e0, e1, e2, e3, hibp, e4]
    ring)
  rw [EventuallyEq, ae_restrict_iff' hUm]
  filter_upwards [hzero] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

/-- The scaled kernel is nonnegative. -/
theorem scaledKernel_nonneg {r : ℝ} (hr : 0 ≤ r) (z : Point d) : 0 ≤ scaledKernel d r z := by
  rw [scaledKernel, radialMollifier_eq, radialKernel_eq]
  refine mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos ?_ ?_)
  · exact inv_nonpos.mpr (integral_radialKernel_neg one_pos).le
  · exact neg_nonpos.mpr (deriv_expNegInvGlue_nonneg _)

/-- **Pointwise values from the mean value property.** -/
theorem sq_sub_le_integral_of_harmonic {U : Set (Point d)} (hU : IsOpen U) {h : Point d → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (hΔ : ∀ y ∈ U, ∑ i, partialDeriv i (partialDeriv i h) y = 0) {F : Point d → ℝ}
    {x : Point d} {r R K : ℝ} (hr : 0 < r) (hrR : r < R) (hB : closedBall x R ⊆ U)
    (hF : ∀ y ∈ closedBall x r, F y = F x) (hK : ∀ z, scaledKernel d r z ≤ K) :
    (h x - F x) ^ 2 ≤ K * ∫ y in closedBall x r, (h y - F y) ^ 2 := by
  have hκ := contDiff_scaledKernel d r
  have hκc : HasCompactSupport (scaledKernel d r) := hasCompactSupport_scaledKernel hr
  have hκ0 : ∀ z, 0 ≤ scaledKernel d r z := scaledKernel_nonneg hr.le
  have hκsupp : ∀ z, scaledKernel d r z ≠ 0 → ‖z‖ ≤ r := fun z hz => by
    by_contra hc
    exact hz (scaledKernel_eq_zero_of_lt_norm hr (not_le.mp hc))
  -- the translated function is continuous on the support of the kernel
  have hU' : IsOpen {z : Point d | x - z ∈ U} := hU.preimage (continuous_const.sub continuous_id)
  have hκU' : tsupport (scaledKernel d r) ⊆ {z : Point d | x - z ∈ U} := fun z hz => by
    have hz' := tsupport_scaledKernel_subset hr hz
    rw [mem_closedBall, dist_zero_right] at hz'
    apply hB
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith
  have hhc : ContinuousOn (fun z => h (x - z) - F x) {z : Point d | x - z ∈ U} :=
    (hh.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun z hz => hz).sub continuousOn_const
  have hc1 : Continuous fun z => scaledKernel d r z * (h (x - z) - F x) :=
    continuous_mul_of_tsupport_subset hU' hκ.continuous hκU' hhc
  have hc2 : Continuous fun z => scaledKernel d r z * (h (x - z) - F x) ^ 2 :=
    continuous_mul_of_tsupport_subset hU' hκ.continuous hκU' (hhc.pow 2)
  have hi1 : Integrable fun z => scaledKernel d r z * (h (x - z) - F x) :=
    hc1.integrable_of_hasCompactSupport hκc.mul_right
  have hi2 : Integrable fun z => scaledKernel d r z * (h (x - z) - F x) ^ 2 :=
    hc2.integrable_of_hasCompactSupport hκc.mul_right
  have hi0 : Integrable (scaledKernel d r) := hκ.continuous.integrable_of_hasCompactSupport hκc
  -- the mean value property
  have hmvp := integral_mul_scaledKernel_eq hU hh hΔ hr hrR hB
  have hi3 : Integrable fun z => h (x - z) * scaledKernel d r z :=
    (hi1.add (hi0.const_mul (F x))).congr (Eventually.of_forall fun z => by
      simp only [Pi.add_apply]
      ring)
  have hmean : ∫ z, scaledKernel d r z * (h (x - z) - F x) = h x - F x := by
    have e : (fun z => scaledKernel d r z * (h (x - z) - F x)) =
        fun z => h (x - z) * scaledKernel d r z - F x * scaledKernel d r z := by
      funext z
      ring
    rw [e, integral_sub hi3 (hi0.const_mul (F x)), integral_const_mul, integral_scaledKernel hr,
      hmvp, mul_one]
  -- the square of the average is at most the average of the square
  set c := h x - F x with hc
  have hsq : 0 ≤ ∫ z, scaledKernel d r z * (h (x - z) - F x - c) ^ 2 :=
    integral_nonneg fun z => mul_nonneg (hκ0 z) (sq_nonneg _)
  have hexp : ∫ z, scaledKernel d r z * (h (x - z) - F x - c) ^ 2 =
      (∫ z, scaledKernel d r z * (h (x - z) - F x) ^ 2) - c ^ 2 := by
    have e : (fun z => scaledKernel d r z * (h (x - z) - F x - c) ^ 2) =
        fun z => (scaledKernel d r z * (h (x - z) - F x) ^ 2 -
          2 * c * (scaledKernel d r z * (h (x - z) - F x))) + c ^ 2 * scaledKernel d r z := by
      funext z
      ring
    have hA : Integrable fun z => scaledKernel d r z * (h (x - z) - F x) ^ 2 -
        2 * c * (scaledKernel d r z * (h (x - z) - F x)) := hi2.sub (hi1.const_mul (2 * c))
    have hB : Integrable fun z => c ^ 2 * scaledKernel d r z := hi0.const_mul (c ^ 2)
    rw [e, integral_add hA hB, integral_sub hi2 (hi1.const_mul (2 * c)), integral_const_mul,
      integral_const_mul, hmean, integral_scaledKernel hr]
    ring
  have hle : c ^ 2 ≤ ∫ z, scaledKernel d r z * (h (x - z) - F x) ^ 2 := by linarith
  -- the average of the square against the kernel
  have hbound : ∫ z, scaledKernel d r z * (h (x - z) - F x) ^ 2 ≤
      K * ∫ z in closedBall (0 : Point d) r, (h (x - z) - F (x - z)) ^ 2 := by
    have hball : IntegrableOn (fun z => (h (x - z) - F (x - z)) ^ 2) (closedBall (0 : Point d) r) := by
      have hcont : ContinuousOn (fun z => (h (x - z) - F x) ^ 2) (closedBall (0 : Point d) r) :=
        (hhc.pow 2).mono fun z hz => by
          apply hB
          rw [mem_closedBall, dist_zero_right] at hz
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          linarith
      refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 r) hcont).congr_fun
        (fun z hz => ?_) measurableSet_closedBall
      have hz' : x - z ∈ closedBall x r := by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hz
      simp only [hF (x - z) hz']
    calc ∫ z, scaledKernel d r z * (h (x - z) - F x) ^ 2
        ≤ ∫ z, (closedBall (0 : Point d) r).indicator
            (fun z => K * (h (x - z) - F (x - z)) ^ 2) z := by
          have hballK : IntegrableOn (fun z => K * (h (x - z) - F (x - z)) ^ 2)
              (closedBall (0 : Point d) r) := hball.const_mul K
          refine integral_mono hi2 (hballK.integrable_indicator measurableSet_closedBall)
            fun z => ?_
          by_cases hz : z ∈ closedBall (0 : Point d) r
          · rw [indicator_of_mem hz]
            have hz' : x - z ∈ closedBall x r := by
              rw [mem_closedBall, dist_zero_right] at hz
              rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hz
            show scaledKernel d r z * (h (x - z) - F x) ^ 2 ≤ K * (h (x - z) - F (x - z)) ^ 2
            rw [hF (x - z) hz']
            exact mul_le_mul_of_nonneg_right (hK z) (sq_nonneg _)
          · rw [indicator_of_notMem hz]
            have hz0 : scaledKernel d r z = 0 := by
              by_contra hne
              exact hz (by rw [mem_closedBall, dist_zero_right]; exact hκsupp z hne)
            rw [hz0, zero_mul]
      _ = K * ∫ z in closedBall (0 : Point d) r, (h (x - z) - F (x - z)) ^ 2 := by
          rw [integral_indicator measurableSet_closedBall, integral_const_mul]
  rw [setIntegral_closedBall_sub_eq (fun y => (h y - F y) ^ 2) x r] at hbound
  linarith

end
end PercolationClusterHomogenization.Continuum
