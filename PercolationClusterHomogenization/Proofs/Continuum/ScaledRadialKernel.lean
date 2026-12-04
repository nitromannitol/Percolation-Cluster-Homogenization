import PercolationClusterHomogenization.Proofs.Continuum.WeylLemma

/-!
# Scaled radial kernels and the local mean value property

For `r > 0` the kernel `κ_r(z) = r^{-d} κ(r⁻¹ z)`, where `κ` is the normalized radial mollifier
of radius one, has mass one, vanishes off the closed ball of radius `r` and has the radial form
`z ↦ G_r'(|z|²)` with `G_r` vanishing on `[r², ∞)`; its second derivatives are `r^{-d-2}` times
those of `κ` at `r⁻¹ z`.

A function that is smooth with vanishing Laplacian on an open set `U` equals its average against
`κ_r` at every point `x` with `closedBall x R ⊆ U` for some `R > r`: this is
`integral_mul_deriv_coordSqNorm` applied to a cutoff of the function. Coordinate derivatives of a
convolution with a smooth compactly supported function fall on that function.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter Metric
open scoped Convolution Topology

noncomputable section

variable {d : ℕ}

/-! ### Coordinate derivatives -/

/-- Coordinate derivatives of smooth functions are smooth. -/
theorem contDiff_partialDeriv_of_contDiff {f : Point d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- Coordinate derivatives of compactly supported functions are compactly supported. -/
theorem hasCompactSupport_partialDeriv {f : Point d → ℝ} (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (partialDeriv i f) :=
  hf.fderiv_apply ℝ (Pi.single i 1)

/-- The chain rule for `z ↦ a φ(c z)`. -/
theorem partialDeriv_const_mul_comp_smul {φ : Point d → ℝ} (hφ : Differentiable ℝ φ) (a c : ℝ)
    (i : Fin d) :
    partialDeriv i (fun z => a * φ (c • z)) = fun z => a * (c * partialDeriv i φ (c • z)) := by
  funext z
  have h1 : HasFDerivAt (fun y : Point d => c • y) (c • ContinuousLinearMap.id ℝ (Point d)) z :=
    (hasFDerivAt_id z).const_smul c
  have h2 : HasFDerivAt (fun y => φ (c • y))
      ((fderiv ℝ φ (c • z)).comp (c • ContinuousLinearMap.id ℝ (Point d))) z :=
    (hφ (c • z)).hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (fun y => a * φ (c • y))
      (a • (fderiv ℝ φ (c • z)).comp (c • ContinuousLinearMap.id ℝ (Point d))) z :=
    h2.const_mul a
  unfold partialDeriv
  rw [h3.fderiv]
  change a * (fderiv ℝ φ (c • z) (c • Pi.single i 1)) =
    a * (c * fderiv ℝ φ (c • z) (Pi.single i 1))
  rw [map_smul, smul_eq_mul]

/-! ### The scaled kernel -/

/-- The kernel `κ_r(z) = r^{-d} κ(r⁻¹ z)` built from the normalized radial mollifier of radius
one. -/
def scaledKernel (d : ℕ) (r : ℝ) (z : Point d) : ℝ :=
  (r ^ d)⁻¹ * radialMollifier d 1 (r⁻¹ • z)

/-- The profile `τ ↦ r^{2-d} G(τ / r²)` whose derivative at `|z|²` is the scaled kernel. -/
def scaledProfile (d : ℕ) (r τ : ℝ) : ℝ :=
  (r ^ d)⁻¹ * r ^ 2 * normalizedRadialProfile d 1 ((r ^ 2)⁻¹ * τ)

theorem contDiff_scaledKernel (d : ℕ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledKernel d r) := by
  show ContDiff ℝ (⊤ : ℕ∞) fun z => (r ^ d)⁻¹ * radialMollifier d 1 (r⁻¹ • z)
  exact contDiff_const.mul ((contDiff_radialMollifier d 1).comp (contDiff_id.const_smul r⁻¹))

theorem contDiff_scaledProfile (d : ℕ) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledProfile d r) := by
  show ContDiff ℝ (⊤ : ℕ∞) fun τ =>
    (r ^ d)⁻¹ * r ^ 2 * normalizedRadialProfile d 1 ((r ^ 2)⁻¹ * τ)
  exact contDiff_const.mul
    ((contDiff_normalizedRadialProfile d 1).comp (contDiff_const.mul contDiff_id))

theorem scaledProfile_eq_zero {r τ : ℝ} (hr : 0 < r) (hτ : r ^ 2 ≤ τ) :
    scaledProfile d r τ = 0 := by
  have h1 : (1 : ℝ) ^ 2 ≤ (r ^ 2)⁻¹ * τ := by
    rw [one_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact hτ
  rw [scaledProfile, normalizedRadialProfile_eq_zero d h1, mul_zero]

/-- The scaled kernel is the derivative of the scaled profile at the squared norm. -/
theorem scaledKernel_eq_deriv {r : ℝ} (hr : r ≠ 0) (z : Point d) :
    scaledKernel d r z = deriv (scaledProfile d r) (coordSqNorm z) := by
  have hN : Differentiable ℝ (normalizedRadialProfile d 1) :=
    (contDiff_normalizedRadialProfile d 1).differentiable (by simp)
  have hdiff : DifferentiableAt ℝ (fun τ => normalizedRadialProfile d 1 ((r ^ 2)⁻¹ * τ))
      (coordSqNorm z) :=
    (hN _).comp _ (differentiableAt_id.const_mul _)
  have hcomp : deriv (fun τ => normalizedRadialProfile d 1 ((r ^ 2)⁻¹ * τ)) (coordSqNorm z) =
      (r ^ 2)⁻¹ * deriv (normalizedRadialProfile d 1) ((r ^ 2)⁻¹ * coordSqNorm z) := by
    rw [deriv_comp_mul_left, smul_eq_mul]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  unfold scaledProfile
  rw [deriv_const_mul _ hdiff, hcomp, scaledKernel, radialMollifier, coordSqNorm_smul, inv_pow,
    mul_assoc ((r ^ d)⁻¹), ← mul_assoc (r ^ 2), mul_inv_cancel₀ hr2, one_mul]

theorem integral_scaledKernel {r : ℝ} (hr : 0 < r) : ∫ z, scaledKernel d r z = 1 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point d))
    (radialMollifier d 1) hr.le
  rw [show Module.finrank ℝ (Point d) = d from Module.finrank_fin_fun ℝ,
    integral_radialMollifier one_pos, smul_eq_mul, mul_one] at h
  unfold scaledKernel
  rw [integral_const_mul, h, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

private theorem sq_lt_coordSqNorm_of_lt_norm {r : ℝ} (hr : 0 ≤ r) {z : Point d}
    (hz : r < ‖z‖) : r ^ 2 < coordSqNorm z := by
  have hnot : ¬ ∀ i, ‖z i‖ ≤ r := fun h => (not_le.mpr hz) ((pi_norm_le_iff_of_nonneg hr).mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  rw [Real.norm_eq_abs, not_le] at hi
  have h2 : r * r < |z i| * |z i| := mul_self_lt_mul_self hr hi
  rw [abs_mul_abs_self] at h2
  have h1 : r ^ 2 < z i ^ 2 := by
    rw [sq, sq]
    exact h2
  exact h1.trans_le (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
    (Finset.mem_univ i))

private theorem norm_lt_of_coordSqNorm_lt' {r : ℝ} (hr : 0 < r) {z : Point d}
    (hz : coordSqNorm z < r ^ 2) : ‖z‖ < r := by
  by_contra h
  rcases eq_or_lt_of_le (not_lt.mp h) with heq | hlt
  · have hi : ∀ i, |z i| ≤ r := fun i => by
      rw [← Real.norm_eq_abs, heq]
      exact norm_le_pi_norm z i
    have hnot : ¬ ∀ i, |z i| < r := by
      intro hall
      have : ‖z‖ < r := (pi_norm_lt_iff hr).mpr fun i => by rw [Real.norm_eq_abs]; exact hall i
      linarith
    obtain ⟨i, hi'⟩ := not_forall.mp hnot
    have hzi : |z i| = r := le_antisymm (hi i) (not_lt.mp hi')
    have h1 : r ^ 2 ≤ coordSqNorm z := by
      rw [← hzi, sq_abs]
      exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
        (Finset.mem_univ i)
    linarith
  · linarith [sq_lt_coordSqNorm_of_lt_norm hr.le hlt]

theorem scaledKernel_eq_zero_of_lt_norm {r : ℝ} (hr : 0 < r) {z : Point d} (hz : r < ‖z‖) :
    scaledKernel d r z = 0 := by
  have h := sq_lt_coordSqNorm_of_lt_norm hr.le hz
  have h1 : (1 : ℝ) ^ 2 < coordSqNorm (r⁻¹ • z) := by
    rw [coordSqNorm_smul, one_pow, inv_pow, ← div_eq_inv_mul, one_lt_div (by positivity)]
    exact h
  rw [scaledKernel, radialMollifier_eq, radialKernel_eq_zero h1, mul_zero, mul_zero]

theorem tsupport_scaledKernel_subset {r : ℝ} (hr : 0 < r) :
    tsupport (scaledKernel d r) ⊆ closedBall 0 r :=
  closure_minimal (fun z hz => by
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hz (scaledKernel_eq_zero_of_lt_norm hr (not_le.mp h))) isClosed_closedBall

theorem hasCompactSupport_scaledKernel {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (scaledKernel d r) :=
  (isCompact_closedBall (0 : Point d) r).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_scaledKernel_subset hr)

/-- Second derivatives of the scaled kernel. -/
theorem partialDeriv_partialDeriv_scaledKernel (r : ℝ) (i j : Fin d) (z : Point d) :
    partialDeriv i (partialDeriv j (scaledKernel d r)) z =
      (r ^ d)⁻¹ * r⁻¹ * r⁻¹ * partialDeriv i (partialDeriv j (radialMollifier d 1)) (r⁻¹ • z) := by
  have hρ := contDiff_radialMollifier d 1
  have hρj := contDiff_partialDeriv_of_contDiff hρ j
  have h1 : partialDeriv j (scaledKernel d r) =
      fun z => ((r ^ d)⁻¹ * r⁻¹) * partialDeriv j (radialMollifier d 1) (r⁻¹ • z) := by
    rw [show scaledKernel d r = fun z => (r ^ d)⁻¹ * radialMollifier d 1 (r⁻¹ • z) from rfl,
      partialDeriv_const_mul_comp_smul (hρ.differentiable (by simp))]
    funext z
    ring
  rw [h1, partialDeriv_const_mul_comp_smul (hρj.differentiable (by simp))]
  ring

/-- A uniform bound for the pure second derivatives of the radial mollifier of radius one. -/
theorem exists_bound_partialDeriv_partialDeriv_radialMollifier (d : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (j : Fin d) (z : Point d),
      |partialDeriv j (partialDeriv j (radialMollifier d 1)) z| ≤ S := by
  have hρ := contDiff_radialMollifier d 1
  have hc : HasCompactSupport (radialMollifier d 1) := hasCompactSupport_radialMollifier one_pos
  have hb : ∀ j : Fin d, ∃ C : ℝ, ∀ z,
      ‖partialDeriv j (partialDeriv j (radialMollifier d 1)) z‖ ≤ C := fun j =>
    (contDiff_partialDeriv_of_contDiff (contDiff_partialDeriv_of_contDiff hρ j)
      j).continuous.bounded_above_of_compact_support
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hc j) j)
  choose C hC using hb
  refine ⟨∑ k : Fin d, |C k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun j z => ?_⟩
  have hle : |C j| ≤ ∑ k : Fin d, |C k| :=
    Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have h1 := hC j z
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((le_abs_self _).trans hle)

/-! ### Derivatives of convolutions -/

/-- The convolution with the multiplication pairing is commutative. -/
theorem convolution_mul_swap (f g : Point d → ℝ) :
    f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g = g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp
  rw [← convolution_flip, hflip]

/-- A coordinate derivative of a convolution falls on a smooth compactly supported right
factor. -/
theorem partialDeriv_convolution_right {f g : Point d → ℝ} (hf : LocallyIntegrable f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (i : Fin d) :
    partialDeriv i (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] partialDeriv i g := by
  funext x
  have hd := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (hg.of_le (by simp)) x
  have hint : Integrable (fun t => f t • fderiv ℝ g (x - t)) :=
    ((hgc.fderiv ℝ).convolutionExists_right ((ContinuousLinearMap.mul ℝ ℝ).precompR (Point d))
      hf (hg.continuous_fderiv (by simp)) x).integrable
  unfold partialDeriv
  rw [hd.fderiv]
  change (∫ t, f t • fderiv ℝ g (x - t)) (Pi.single i 1) =
    ∫ t, f t * fderiv ℝ g (x - t) (Pi.single i 1)
  rw [ContinuousLinearMap.integral_apply hint]
  rfl

/-- A coordinate derivative of a convolution falls on a smooth compactly supported left
factor. -/
theorem partialDeriv_convolution_left {f g : Point d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) (hg : LocallyIntegrable g) (i : Fin d) :
    partialDeriv i (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) =
      partialDeriv i f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := by
  rw [convolution_mul_swap, partialDeriv_convolution_right hg hf hfc, convolution_mul_swap]

/-- Three coordinate derivatives of the convolution of two smooth compactly supported functions:
one falls on the left factor and two on the right factor. -/
theorem partialDeriv_three_convolution {Θ κ : Point d → ℝ} (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ)
    (hΘc : HasCompactSupport Θ) (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hκc : HasCompactSupport κ)
    (i j k : Fin d) :
    partialDeriv k (partialDeriv j (partialDeriv i
        (Θ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] κ))) =
      partialDeriv i Θ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        partialDeriv k (partialDeriv j κ) := by
  have hΘi := (contDiff_partialDeriv_of_contDiff hΘ i).continuous.locallyIntegrable
    (μ := (volume : Measure (Point d)))
  rw [partialDeriv_convolution_left hΘ hΘc hκ.continuous.locallyIntegrable,
    partialDeriv_convolution_right hΘi hκ hκc,
    partialDeriv_convolution_right hΘi (contDiff_partialDeriv_of_contDiff hκ j)
      (hasCompactSupport_partialDeriv hκc j)]

/-! ### The local mean value property -/

/-- The product of a bump supported in an open set with a function smooth on the set is
smooth. -/
theorem contDiff_bump_mul {U : Set (Point d)} (hU : IsOpen U) {h : Point d → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) {x : Point d} (θ : ContDiffBump x)
    (hθ : closedBall x θ.rOut ⊆ U) : ContDiff ℝ (⊤ : ℕ∞) (fun y => θ y * h y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact θ.contDiffAt.mul (hh.contDiffAt (hU.mem_nhds hy))
  · have hyt : y ∉ tsupport θ := by
      rw [θ.tsupport_eq]
      exact fun h' => hy (hθ h')
    have h0 : (fun y => θ y * h y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyt] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The product of a bump with any function has compact support. -/
theorem hasCompactSupport_bump_mul {x : Point d} (θ : ContDiffBump x) (h : Point d → ℝ) :
    HasCompactSupport (fun y => θ y * h y) :=
  θ.hasCompactSupport.mul_right

/-- Functions that agree near a point have the same pure second coordinate derivatives there. -/
theorem partialDeriv_partialDeriv_congr {f g : Point d → ℝ} {y : Point d} (he : f =ᶠ[𝓝 y] g)
    (i j : Fin d) : partialDeriv i (partialDeriv j f) y = partialDeriv i (partialDeriv j g) y := by
  have he1 : partialDeriv j f =ᶠ[𝓝 y] partialDeriv j g :=
    he.eventuallyEq_nhds.mono fun z hz =>
      congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single j 1)) (hz.fderiv_eq (𝕜 := ℝ))
  exact congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1)) (he1.fderiv_eq (𝕜 := ℝ))

/-- **Local mean value property.** A function smooth with vanishing Laplacian on an open set
equals its average against `κ_r` at every point `x` with `closedBall x R ⊆ U`, `r < R`. -/
theorem integral_mul_scaledKernel_eq {U : Set (Point d)} (hU : IsOpen U) {h : Point d → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (hΔ : ∀ y ∈ U, ∑ i, partialDeriv i (partialDeriv i h) y = 0) {x : Point d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hB : closedBall x R ⊆ U) :
    ∫ z, h (x - z) * scaledKernel d r z = h x := by
  let θ : ContDiffBump x := ⟨(r + R) / 2, R, by linarith, by linarith⟩
  have hθ1 : ∀ y ∈ closedBall x ((r + R) / 2), θ y = 1 := fun y hy =>
    θ.one_of_mem_closedBall hy
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun y => θ y * h y) := contDiff_bump_mul hU hh θ hB
  have hloc : ∀ y ∈ ball x ((r + R) / 2), (fun y => θ y * h y) =ᶠ[𝓝 y] h := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [hθ1 z (ball_subset_closedBall hz), one_mul]
  have hΔH : ∀ y, coordSqNorm (y - x) < r ^ 2 →
      ∑ i, partialDeriv i (partialDeriv i (fun y => θ y * h y)) y = 0 := by
    intro y hy
    have hyb : y ∈ ball x ((r + R) / 2) := by
      rw [mem_ball, dist_eq_norm]
      exact (norm_lt_of_coordSqNorm_lt' hr hy).trans (by linarith)
    have he2 (i : Fin d) := partialDeriv_partialDeriv_congr (hloc y hyb) i i
    simp_rw [he2]
    exact hΔ y (hB ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      hyb))
  have hmvp := integral_mul_deriv_coordSqNorm (contDiff_scaledProfile d r)
    (fun τ hτ => scaledProfile_eq_zero hr hτ) hH x hΔH
  simp only [← scaledKernel_eq_deriv hr.ne'] at hmvp
  rw [integral_scaledKernel hr, mul_one] at hmvp
  simp only [hθ1 x (mem_closedBall_self (by linarith)), one_mul] at hmvp
  rw [← hmvp]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : scaledKernel d r z = 0
  · simp only [hz, mul_zero]
  · have hzr : ‖z‖ ≤ r := by
      by_contra hc
      exact hz (scaledKernel_eq_zero_of_lt_norm hr (not_le.mp hc))
    have hmem : x - z ∈ closedBall x ((r + R) / 2) := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith
    simp only [hθ1 (x - z) hmem, one_mul]

end
end PercolationClusterHomogenization.Continuum
