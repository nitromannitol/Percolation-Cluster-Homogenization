import PercolationClusterHomogenization.Proofs.Continuum.RadialMeanValue
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationApproximation
import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy

/-!
# Weyl's lemma for the scalar equation

A weak solution of the scalar equation `a Δv = 0` on an open set of finite measure agrees
almost everywhere with a smooth function whose Laplacian vanishes on the set.

For a normalized radial kernel `ρ` of radius `r` and a normalized bump `φ` of radius at
most `r`, the mean value property applied to the harmonic mollification `v ⋆ φ` and the
commutation `(v ⋆ φ) ⋆ ρ = (v ⋆ ρ) ⋆ φ` give `(v ⋆ φ)(x) = ((v ⋆ ρ) ⋆ φ)(x)` wherever the
closed ball of radius `2r` about `x` lies in the set. Letting the bump shrink, the left side
tends to `v(x)` almost everywhere and the right side to the smooth value `(v ⋆ ρ)(x)`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter Metric
open scoped Convolution Topology

noncomputable section

variable {d : ℕ}

/-! ### A normalized radial kernel -/

/-- The radial profile `τ ↦ exp (-(r² - τ)⁻¹)`, which vanishes for `τ ≥ r²`. -/
def radialProfile (r τ : ℝ) : ℝ := expNegInvGlue (r ^ 2 - τ)

theorem contDiff_radialProfile (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialProfile r) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)

theorem radialProfile_eq_zero {r τ : ℝ} (h : r ^ 2 ≤ τ) : radialProfile r τ = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

private theorem deriv_expNegInvGlue_pos {y : ℝ} (hy : 0 < y) : 0 < deriv expNegInvGlue y := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t⁻¹)) (Real.exp (-y⁻¹) * -(-(y ^ 2)⁻¹)) y :=
    ((hasDerivAt_inv hy.ne').neg).exp
  have heq : expNegInvGlue =ᶠ[𝓝 y] fun t => Real.exp (-t⁻¹) := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    simp [expNegInvGlue, not_le.mpr ht]
  rw [(hd.congr_of_eventuallyEq heq).deriv, neg_neg]
  positivity

private theorem deriv_expNegInvGlue_eq_zero {y : ℝ} (hy : y < 0) : deriv expNegInvGlue y = 0 := by
  have h : expNegInvGlue =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [eventually_lt_nhds hy] with t ht
    exact expNegInvGlue.zero_of_nonpos ht.le
  rw [h.deriv_eq]
  simp

private theorem continuous_deriv_expNegInvGlue : Continuous (deriv expNegInvGlue) :=
  (expNegInvGlue.contDiff (n := ⊤)).continuous_deriv (by simp)

private theorem deriv_expNegInvGlue_nonneg (y : ℝ) : 0 ≤ deriv expNegInvGlue y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [deriv_expNegInvGlue_eq_zero hy]
  · subst hy
    exact ge_of_tendsto (continuous_deriv_expNegInvGlue.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi (0 : ℝ)) =>
        (deriv_expNegInvGlue_pos ht).le)
  · exact (deriv_expNegInvGlue_pos hy).le

/-- The radial kernel `z ↦ G_r'(|z|²)`. -/
def radialKernel (r : ℝ) (z : Point d) : ℝ := deriv (radialProfile r) (coordSqNorm z)

theorem radialKernel_eq (r : ℝ) (z : Point d) :
    radialKernel r z = -deriv expNegInvGlue (r ^ 2 - coordSqNorm z) :=
  deriv_comp_const_sub _ _ _

theorem continuous_radialKernel (r : ℝ) : Continuous (radialKernel (d := d) r) :=
  ((contDiff_radialProfile r).continuous_deriv (by simp)).comp continuous_coordSqNorm

private theorem coordSqNorm_le_subset_closedBall (r : ℝ) :
    {z : Point d | coordSqNorm z ≤ r ^ 2} ⊆ closedBall 0 |r| := by
  intro z hz
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  intro i
  rw [Real.norm_eq_abs]
  have hi : z i ^ 2 ≤ r ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
      (Finset.mem_univ i)) hz
  exact sq_le_sq.mp hi

theorem radialKernel_eq_zero {r : ℝ} {z : Point d} (hz : r ^ 2 < coordSqNorm z) :
    radialKernel r z = 0 := by
  rw [radialKernel_eq, deriv_expNegInvGlue_eq_zero (by linarith), neg_zero]

private theorem tsupport_subset_of_eq_zero {f : Point d → ℝ} {r : ℝ}
    (hf : ∀ z, r ^ 2 < coordSqNorm z → f z = 0) : tsupport f ⊆ closedBall 0 |r| :=
  (closure_minimal (fun z hz => by
      by_contra h
      exact hz (hf z (lt_of_not_ge h)))
    (isClosed_le continuous_coordSqNorm continuous_const)).trans
    (coordSqNorm_le_subset_closedBall r)

theorem hasCompactSupport_radialKernel (r : ℝ) : HasCompactSupport (radialKernel (d := d) r) :=
  (isCompact_closedBall (0 : Point d) |r|).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_subset_of_eq_zero fun _ hz => radialKernel_eq_zero hz)

theorem integral_radialKernel_neg {r : ℝ} (hr : 0 < r) :
    ∫ z : Point d, radialKernel r z < 0 := by
  have hcont : Continuous (fun z : Point d => deriv expNegInvGlue (r ^ 2 - coordSqNorm z)) :=
    continuous_deriv_expNegInvGlue.comp (continuous_const.sub continuous_coordSqNorm)
  have hcomp : HasCompactSupport (fun z : Point d => deriv expNegInvGlue (r ^ 2 - coordSqNorm z)) :=
    (isCompact_closedBall (0 : Point d) |r|).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_subset_of_eq_zero fun _ hz => deriv_expNegInvGlue_eq_zero (by linarith))
  have h0 : coordSqNorm (0 : Point d) = 0 := by simp [coordSqNorm]
  have hpos : 0 < ∫ z : Point d, deriv expNegInvGlue (r ^ 2 - coordSqNorm z) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Point d))
      hcont hcomp (fun z => deriv_expNegInvGlue_nonneg _) ?_
    show deriv expNegInvGlue (r ^ 2 - coordSqNorm (0 : Point d)) ≠ 0
    rw [h0, sub_zero]
    exact (deriv_expNegInvGlue_pos (pow_pos hr 2)).ne'
  have heq : (fun z : Point d => radialKernel r z) =
      fun z => -deriv expNegInvGlue (r ^ 2 - coordSqNorm z) := funext (radialKernel_eq r)
  rw [heq, integral_neg]
  linarith

/-- The radial profile normalized so that its kernel has integral one. -/
def normalizedRadialProfile (d : ℕ) (r τ : ℝ) : ℝ :=
  (∫ z : Point d, radialKernel r z)⁻¹ * radialProfile r τ

/-- The normalized radial mollifier `z ↦ G'(|z|²)` of radius `r`. -/
def radialMollifier (d : ℕ) (r : ℝ) (z : Point d) : ℝ :=
  deriv (normalizedRadialProfile d r) (coordSqNorm z)

theorem contDiff_normalizedRadialProfile (d : ℕ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (normalizedRadialProfile d r) :=
  contDiff_const.mul (contDiff_radialProfile r)

theorem normalizedRadialProfile_eq_zero (d : ℕ) {r τ : ℝ} (h : r ^ 2 ≤ τ) :
    normalizedRadialProfile d r τ = 0 := by
  rw [normalizedRadialProfile, radialProfile_eq_zero h, mul_zero]

theorem radialMollifier_eq (r : ℝ) (z : Point d) :
    radialMollifier d r z = (∫ z : Point d, radialKernel r z)⁻¹ * radialKernel r z :=
  deriv_const_mul _ ((contDiff_radialProfile r).differentiable (by simp) _)

theorem contDiff_radialMollifier (d : ℕ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifier d r) :=
  (contDiff_infty_iff_deriv.mp (contDiff_normalizedRadialProfile d r)).2.comp
    contDiff_coordSqNorm

theorem integral_radialMollifier {r : ℝ} (hr : 0 < r) :
    ∫ z : Point d, radialMollifier d r z = 1 := by
  simp_rw [radialMollifier_eq]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_radialKernel_neg hr).ne]

theorem tsupport_radialMollifier_subset {r : ℝ} (hr : 0 < r) :
    tsupport (radialMollifier d r) ⊆ closedBall 0 r := by
  have h := tsupport_subset_of_eq_zero (f := radialMollifier d r) (r := r) fun z hz => by
    rw [radialMollifier_eq, radialKernel_eq_zero hz, mul_zero]
  rwa [abs_of_pos hr] at h

theorem hasCompactSupport_radialMollifier {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialMollifier d r) :=
  (isCompact_closedBall (0 : Point d) r).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_radialMollifier_subset hr)

/-! ### Convolution identities -/

private theorem mul_flip_eq : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
  ext
  simp

/-- A convolution with the multiplication pairing as an integral of translates. -/
theorem convolution_mul_apply (H ρ : Point d → ℝ) (x : Point d) :
    (H ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x = ∫ z, H (x - z) * ρ z := by
  rw [← convolution_flip, convolution_def]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

private theorem convolution_assoc_mul {f g k : Point d → ℝ} (hf : Integrable f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (hkc : Continuous k)
    (hks : HasCompactSupport k) (x : Point d) :
    ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k)) x :=
  convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (fun a b c => by simp [mul_assoc]) hf.aestronglyMeasurable hgc.aestronglyMeasurable
    hkc.aestronglyMeasurable
    (Eventually.of_forall fun y =>
      hgs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf.locallyIntegrable hgc y)
    (Eventually.of_forall fun y =>
      hks.norm.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
        hgc.norm.locallyIntegrable hkc.norm y)
    ((hgs.norm.convolution (ContinuousLinearMap.mul ℝ ℝ) hks.norm).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hf.norm.locallyIntegrable
      (hks.norm.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        hgc.norm.locallyIntegrable hkc.norm) x)

/-- Two compactly supported continuous kernels can be applied in either order. -/
theorem convolution_mul_swap_kernels {f φ ρ : Point d → ℝ} (hf : Integrable f)
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hρc : Continuous ρ)
    (hρs : HasCompactSupport ρ) (x : Point d) :
    ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x =
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x := by
  have hcomm : (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) =
      ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ := by
    rw [← convolution_flip, mul_flip_eq]
  rw [convolution_assoc_mul hf hφc hφs hρc hρs, hcomm,
    ← convolution_assoc_mul hf hρc hρs hφc hφs]

/-! ### Weyl's lemma -/

private theorem norm_lt_of_coordSqNorm_lt {r : ℝ} (hr : 0 < r) {z : Point d}
    (hz : coordSqNorm z < r ^ 2) : ‖z‖ < r := by
  rw [pi_norm_lt_iff hr]
  intro i
  rw [Real.norm_eq_abs]
  have hi : z i ^ 2 < r ^ 2 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
      (Finset.mem_univ i)) hz
  exact abs_lt_of_sq_lt_sq hi hr.le

/-- Bump mollifications of a weak solution converge at `x` to the radial mollification,
whenever the closed ball of radius `2r` about `x` lies in the domain. -/
theorem tendsto_interiorMollification_shrinkingBump {U : Set (Point d)} (hU : IsOpen U)
    (hfinite : volume U ≠ ⊤) {a : ℝ} (ha : a ≠ 0) {v : WeakW1 U 2}
    (hv : IsScalarHarmonic a v) {r : ℝ} (hr : 0 < r) {x : Point d}
    (hx : closedBall x (2 * r) ⊆ U) :
    Tendsto (fun n => interiorMollification U v.value ((shrinkingBump d n).normed volume) x)
      atTop (𝓝 (interiorMollification U v.value (radialMollifier d r) x)) := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hfi : Integrable (U.indicator v.value) :=
    integrable_indicator_of_memLp hUm hfinite v.value_memLp
  have hρc : Continuous (radialMollifier d r) := (contDiff_radialMollifier d r).continuous
  have hρs : HasCompactSupport (radialMollifier d r) := hasCompactSupport_radialMollifier hr
  have hwρ : Continuous (interiorMollification U v.value (radialMollifier d r)) :=
    (contDiff_interiorMollification hUm hfinite v.value_memLp (contDiff_radialMollifier d r)
      hρs).continuous
  have hev : ∀ᶠ n in atTop, (shrinkingBump d n).rOut < r :=
    (tendsto_order.1 (tendsto_shrinkingBump_rOut d)).2 r hr
  have key : ∀ᶠ n in atTop,
      ((interiorMollification U v.value (radialMollifier d r)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
        volume] ((shrinkingBump d n).normed volume)) x =
        interiorMollification U v.value ((shrinkingBump d n).normed volume) x := by
    filter_upwards [hev] with n hn
    set φ := (shrinkingBump d n).normed volume with hφdef
    have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := (shrinkingBump d n).contDiff_normed
    have hφc : HasCompactSupport φ := (shrinkingBump d n).hasCompactSupport_normed
    have hφt : tsupport φ = closedBall 0 (shrinkingBump d n).rOut :=
      (shrinkingBump d n).tsupport_normed_eq
    have hH : ContDiff ℝ (⊤ : ℕ∞) (interiorMollification U v.value φ) :=
      contDiff_interiorMollification hUm hfinite v.value_memLp hφs hφc
    have hfit : ∀ y ∈ ball x r, ∀ t, y - t ∈ tsupport φ → t ∈ U := by
      intro y hy t ht
      rw [hφt, mem_closedBall, dist_zero_right] at ht
      apply hx
      rw [mem_closedBall]
      calc dist t x ≤ dist t y + dist y x := dist_triangle _ _ _
        _ = ‖y - t‖ + dist y x := by rw [dist_comm, dist_eq_norm]
        _ ≤ r + r := add_le_add (ht.trans hn.le) (mem_ball.mp hy).le
        _ = 2 * r := by ring
    have hΔ : ∀ y, coordSqNorm (y - x) < r ^ 2 →
        ∑ i, partialDeriv i (partialDeriv i (interiorMollification U v.value φ)) y = 0 := by
      intro y hy
      have hyb : y ∈ ball x r := by
        rw [mem_ball, dist_eq_norm]
        exact norm_lt_of_coordSqNorm_lt hr hy
      exact hv.laplacian_interiorMollification hUm hfinite isOpen_ball ha φ hφs hφc hfit hyb
    have hmvp := integral_mul_deriv_coordSqNorm (contDiff_normalizedRadialProfile d r)
      (fun τ hτ => normalizedRadialProfile_eq_zero d hτ) hH x hΔ
    change (∫ z, interiorMollification U v.value φ (x - z) * radialMollifier d r z) =
      interiorMollification U v.value φ x * ∫ z : Point d, radialMollifier d r z at hmvp
    rw [integral_radialMollifier hr, mul_one, ← convolution_mul_apply] at hmvp
    rw [← hmvp]
    exact (convolution_mul_swap_kernels hfi hφs.continuous hφc hρc hρs x).symm
  have hmul : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
    ext
    simp
  have hlim : Tendsto (fun n =>
      ((interiorMollification U v.value (radialMollifier d r)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
        volume] ((shrinkingBump d n).normed volume)) x) atTop
      (𝓝 (interiorMollification U v.value (radialMollifier d r) x)) := by
    have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (tendsto_shrinkingBump_rOut d) hwρ x
    refine h.congr fun n => ?_
    rw [← hmul, convolution_flip]
  exact hlim.congr' key

/-- **Weyl's lemma for the scalar equation.** A weak solution on an open set of finite
measure agrees almost everywhere with a function that is smooth on the set and whose
Laplacian vanishes there. -/
theorem exists_contDiffOn_ae_eq_of_isScalarHarmonic {U : Set (Point d)} (hU : IsOpen U)
    (hfinite : volume U ≠ ⊤) {a : ℝ} (ha : a ≠ 0) {v : WeakW1 U 2}
    (hv : IsScalarHarmonic a v) :
    ∃ h : Point d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h U ∧
      (∀ x ∈ U, ∑ i, partialDeriv i (partialDeriv i h) x = 0) ∧
      v.value =ᵐ[volume.restrict U] h := by
  classical
  have hUm : MeasurableSet U := hU.measurableSet
  set rad : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hraddef
  have hrad (n : ℕ) : 0 < rad n := by positivity
  have hex : ∀ x ∈ U, ∃ n, closedBall x (3 * rad n) ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    refine ⟨n, (closedBall_subset_ball ?_).trans hball⟩
    show 3 * (1 / ((n : ℝ) + 1)) < ε
    linarith
  set N : Point d → ℕ := fun x =>
    if hx : ∃ n, closedBall x (3 * rad n) ⊆ U then Nat.find hx else 0 with hNdef
  have hN : ∀ x ∈ U, closedBall x (3 * rad (N x)) ⊆ U := by
    intro x hx
    have h := Nat.find_spec (hex x hx)
    simp only [hNdef, dif_pos (hex x hx)]
    exact h
  set w : ℕ → Point d → ℝ := fun n =>
    interiorMollification U v.value (radialMollifier d (rad n)) with hwdef
  have hw (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w n) :=
    contDiff_interiorMollification hUm hfinite v.value_memLp (contDiff_radialMollifier d _)
      (hasCompactSupport_radialMollifier (hrad n))
  have hlim (n : ℕ) (x : Point d) (hx : closedBall x (2 * rad n) ⊆ U) :
      Tendsto (fun k => interiorMollification U v.value ((shrinkingBump d k).normed volume) x)
        atTop (𝓝 (w n x)) :=
    tendsto_interiorMollification_shrinkingBump hU hfinite ha hv (hrad n) hx
  have hsub (x : Point d) (n : ℕ) (hx : closedBall x (3 * rad n) ⊆ U) :
      closedBall x (2 * rad n) ⊆ U :=
    (closedBall_subset_closedBall (by linarith [hrad n])).trans hx
  set h : Point d → ℝ := fun x => w (N x) x with hhdef
  have hloc : ∀ x₀ ∈ U, h =ᶠ[𝓝 x₀] w (N x₀) := by
    intro x₀ hx₀
    filter_upwards [ball_mem_nhds x₀ (hrad (N x₀))] with x hx
    have hxc : closedBall x (2 * rad (N x₀)) ⊆ closedBall x₀ (3 * rad (N x₀)) := by
      apply closedBall_subset_closedBall'
      have := mem_ball.mp hx
      linarith
    have hxU : x ∈ U := hN x₀ hx₀ (hxc (mem_closedBall_self (by linarith [hrad (N x₀)])))
    exact tendsto_nhds_unique (hlim (N x) x (hsub x _ (hN x hxU)))
      (hlim (N x₀) x (hxc.trans (hN x₀ hx₀)))
  refine ⟨h, fun x₀ hx₀ => ((hw (N x₀)).contDiffAt.congr_of_eventuallyEq
    (hloc x₀ hx₀)).contDiffWithinAt, fun x₀ hx₀ => ?_, ?_⟩
  · have he := hloc x₀ hx₀
    have he1 (i : Fin d) : partialDeriv i h =ᶠ[𝓝 x₀] partialDeriv i (w (N x₀)) :=
      he.eventuallyEq_nhds.mono fun y hy =>
        congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1)) (hy.fderiv_eq (𝕜 := ℝ))
    have he2 (i : Fin d) : partialDeriv i (partialDeriv i h) x₀ =
        partialDeriv i (partialDeriv i (w (N x₀))) x₀ :=
      congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1)) ((he1 i).fderiv_eq (𝕜 := ℝ))
    simp_rw [he2]
    have hρt := tsupport_radialMollifier_subset (d := d) (hrad (N x₀))
    have hfit : ∀ y ∈ ball x₀ (rad (N x₀)), ∀ t, y - t ∈ tsupport (radialMollifier d (rad (N x₀))) →
        t ∈ U := by
      intro y hy t ht
      have ht' := hρt ht
      rw [mem_closedBall, dist_zero_right] at ht'
      apply hN x₀ hx₀
      rw [mem_closedBall]
      calc dist t x₀ ≤ dist t y + dist y x₀ := dist_triangle _ _ _
        _ = ‖y - t‖ + dist y x₀ := by rw [dist_comm, dist_eq_norm]
        _ ≤ rad (N x₀) + rad (N x₀) := add_le_add ht' (mem_ball.mp hy).le
        _ ≤ 3 * rad (N x₀) := by linarith [hrad (N x₀)]
    exact hv.laplacian_interiorMollification hUm hfinite isOpen_ball ha _
      (contDiff_radialMollifier d _) (hasCompactSupport_radialMollifier (hrad _)) hfit
      (mem_ball_self (hrad _))
  · filter_upwards [ae_tendsto_interiorMollification hUm hfinite v.value_memLp (shrinkingBump d)
      (tendsto_shrinkingBump_rOut d) (K := 2)
      (Eventually.of_forall fun n => (shrinkingBump_rOut_eq d n).le),
      ae_restrict_mem hUm] with x hx hxU
    exact tendsto_nhds_unique hx (hlim (N x) x (hsub x _ (hN x hxU)))

end
end PercolationClusterHomogenization.Continuum
