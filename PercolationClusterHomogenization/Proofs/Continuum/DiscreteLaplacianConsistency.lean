import PercolationClusterHomogenization.Proofs.Continuum.ScaledRadialKernel

/-!
# The lattice Laplacian of a harmonic function

Let `h` be smooth with vanishing Laplacian on an open set `U`, `r > 0` and
`closedBall x (3r + 3) ⊆ U`. Then
`|Σ_j (h(x + e_j) + h(x − e_j) − 2 h(x))| ≤ C r^{-d-2} Σ_j ∫_{closedBall x (r+1)} |∂_j h|`
with `C` depending only on `d`.

Near `x`, `h` equals the convolution `W` of a cutoff of `h` with the scaled radial kernel `κ_r`
(local mean value property), so the lattice second differences of `h` at `x` are those of `W`,
and `ΔW(x) = Δh(x) = 0`. A one-dimensional Taylor estimate bounds
`f(1) + f(−1) − 2f(0) − f''(0)` by `2 sup_{[-1,1]} |f'''|`; the third derivatives of `W` are the
convolutions of `∂_j h` with the second derivatives of `κ_r`, which are at most a constant times
`r^{-d-2}` and vanish off the ball of radius `r`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter Metric
open scoped Convolution Topology

noncomputable section

variable {d : ℕ}

/-! ### A one-dimensional Taylor estimate -/

private theorem abs_second_difference_aux {f f1 f2 : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (f2 t) t) {S : ℝ}
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, |f2 t - f2 0| ≤ S * |t|) :
    |f 1 + f (-1) - 2 * f 0 - f2 0| ≤ 2 * S := by
  have hS0 : 0 ≤ S := by
    have h := h2 1 ⟨by norm_num, le_rfl⟩
    rw [abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have hg1 : ∀ t, HasDerivAt (fun s => f1 s - f1 (-s) - 2 * s * f2 0)
      (f2 t + f2 (-t) - 2 * f2 0) t := by
    intro t
    have hb : HasDerivAt (fun s => f1 (-s)) (f2 (-t) * -1) t :=
      (hf1 (-t)).comp t (hasDerivAt_neg t)
    have hc : HasDerivAt (fun s : ℝ => 2 * s * f2 0) (2 * 1 * f2 0) t :=
      ((hasDerivAt_id t).const_mul 2).mul_const (f2 0)
    exact (((hf1 t).sub hb).sub hc).congr_deriv (by ring)
  have hb1 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun s => f1 s - f1 (-s) - 2 * s * f2 0) t‖ ≤ 2 * S := by
    intro t ht
    rw [(hg1 t).deriv, Real.norm_eq_abs]
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e1 := h2 t ht1
    have e2 := h2 (-t) ht2
    rw [abs_neg] at e2
    have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hsplit : f2 t + f2 (-t) - 2 * f2 0 = (f2 t - f2 0) + (f2 (-t) - f2 0) := by ring
    rw [hsplit]
    calc |(f2 t - f2 0) + (f2 (-t) - f2 0)| ≤ |f2 t - f2 0| + |f2 (-t) - f2 0| := abs_add_le _ _
      _ ≤ S * |t| + S * |t| := add_le_add e1 e2
      _ ≤ 2 * S := by nlinarith
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, |f1 t - f1 (-t) - 2 * t * f2 0| ≤ 2 * S := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => (hg1 y).differentiableAt) hb1
      (convex_Icc (0 : ℝ) 1) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) ht
    have key : f1 t - f1 (-t) - 2 * t * f2 0 =
        (f1 t - f1 (-t) - 2 * t * f2 0) - (f1 0 - f1 (-0) - 2 * 0 * f2 0) := by
      rw [neg_zero]
      ring
    have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [key, ← Real.norm_eq_abs]
    calc _ ≤ 2 * S * ‖t - 0‖ := h
      _ ≤ 2 * S * 1 := by
          rw [sub_zero, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left habs (by linarith)
      _ = 2 * S := mul_one _
  have hg0 : ∀ t, HasDerivAt (fun s => f s + f (-s) - 2 * f 0 - s * s * f2 0)
      (f1 t - f1 (-t) - 2 * t * f2 0) t := by
    intro t
    have hb : HasDerivAt (fun s => f (-s)) (f1 (-t) * -1) t := (hf (-t)).comp t (hasDerivAt_neg t)
    have hc : HasDerivAt (fun s : ℝ => s * s * f2 0) ((1 * t + t * 1) * f2 0) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const (f2 0)
    exact ((((hf t).add hb).sub_const (2 * f 0)).sub hc).congr_deriv (by ring)
  have hb0 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (fun s => f s + f (-s) - 2 * f 0 - s * s * f2 0) t‖ ≤ 2 * S := by
    intro t ht
    rw [(hg0 t).deriv, Real.norm_eq_abs]
    exact hsmall t ht
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => (hg0 y).differentiableAt) hb0
    (convex_Icc (0 : ℝ) 1) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have key : f 1 + f (-1) - 2 * f 0 - f2 0 =
      (f 1 + f (-1) - 2 * f 0 - 1 * 1 * f2 0) - (f 0 + f (-0) - 2 * f 0 - 0 * 0 * f2 0) := by
    rw [neg_zero]
    ring
  rw [key, ← Real.norm_eq_abs]
  calc _ ≤ 2 * S * ‖(1 : ℝ) - 0‖ := h
    _ = 2 * S := by norm_num

/-- **Taylor estimate for the second difference.** For a smooth `f : ℝ → ℝ` whose third
derivative is at most `S` on `[-1, 1]`, `|f(1) + f(−1) − 2 f(0) − f''(0)| ≤ 2 S`. -/
theorem abs_secondDifference_sub_le {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {S : ℝ}
    (hS : ∀ t ∈ Icc (-1 : ℝ) 1, |deriv (deriv (deriv f)) t| ≤ S) :
    |f 1 + f (-1) - 2 * f 0 - deriv (deriv f) 0| ≤ 2 * S := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  refine abs_second_difference_aux (f1 := deriv f)
    (fun t => ((hf.differentiable (by simp)) t).hasDerivAt)
    (fun t => ((h1.differentiable (by simp)) t).hasDerivAt) ?_
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv f))
    (fun y _ => (h2.differentiable (by simp)) y)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hS y hy) (convex_Icc (-1 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1) ht
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h

/-! ### Derivatives along a coordinate line -/

theorem hasDerivAt_comp_line {F : Point d → ℝ} (hF : Differentiable ℝ F) (x v : Point d)
    (t : ℝ) : HasDerivAt (fun s => F (x + s • v)) (fderiv ℝ F (x + t • v) v) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact (hF (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl

theorem deriv_comp_line_eq {W : Point d → ℝ} (hW : ContDiff ℝ (⊤ : ℕ∞) W) (x : Point d)
    (j : Fin d) :
    deriv (fun s : ℝ => W (x + s • (Pi.single j 1 : Point d))) =
      fun t : ℝ => partialDeriv j W (x + t • (Pi.single j 1 : Point d)) := by
  funext t
  exact (hasDerivAt_comp_line (hW.differentiable (by simp)) x _ t).deriv

theorem norm_smul_single_le (t : ℝ) (j : Fin d) : ‖t • (Pi.single j 1 : Point d)‖ ≤ |t| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun i => ?_
  by_cases hi : i = j
  · subst hi
    simp
  · simp [hi]

/-! ### Convolution bounds -/

/-- A convolution against a bounded kernel vanishing off the ball of radius `r`. -/
theorem abs_integral_mul_le_of_support {F K : Point d → ℝ} (hF : Continuous F)
    (hK : Continuous K) (hKs : HasCompactSupport K) {r c : ℝ} (hKc : ∀ z, |K z| ≤ c)
    (hK0 : ∀ z, r < ‖z‖ → K z = 0) (q : Point d) :
    |∫ z, F (q - z) * K z| ≤ c * ∫ z in closedBall (0 : Point d) r, |F (q - z)| := by
  have hFq : Continuous fun z => F (q - z) := hF.comp (continuous_const.sub continuous_id)
  have hint : IntegrableOn (fun z => |F (q - z)|) (closedBall (0 : Point d) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall 0 r) hFq.abs.continuousOn
  have hint2 : Integrable fun z => |F (q - z) * K z| :=
    ((hFq.mul hK).abs).integrable_of_hasCompactSupport hKs.mul_left.abs
  have hint3 : IntegrableOn (fun z => c * |F (q - z)|) (closedBall (0 : Point d) r) :=
    hint.const_mul c
  calc |∫ z, F (q - z) * K z| ≤ ∫ z, |F (q - z) * K z| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun z => F (q - z) * K z)
    _ ≤ ∫ z, (closedBall (0 : Point d) r).indicator (fun z => c * |F (q - z)|) z := by
        refine integral_mono hint2 (hint3.integrable_indicator measurableSet_closedBall)
          fun z => ?_
        by_cases hz : z ∈ closedBall (0 : Point d) r
        · rw [indicator_of_mem hz, abs_mul, mul_comm c]
          exact mul_le_mul_of_nonneg_left (hKc z) (abs_nonneg _)
        · rw [indicator_of_notMem hz]
          rw [mem_closedBall, dist_zero_right, not_le] at hz
          rw [hK0 z hz, mul_zero, abs_zero]
    _ = c * ∫ z in closedBall (0 : Point d) r, |F (q - z)| := by
        rw [integral_indicator measurableSet_closedBall, integral_const_mul]

/-- Translating a ball integral. -/
theorem setIntegral_closedBall_sub_eq (F : Point d → ℝ) (q : Point d) (r : ℝ) :
    ∫ z in closedBall (0 : Point d) r, F (q - z) = ∫ y in closedBall q r, F y := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have h : (closedBall (0 : Point d) r).indicator (fun z => F (q - z)) =
      fun z => (closedBall q r).indicator F (q - z) := by
    funext z
    have hiff : q - z ∈ closedBall q r ↔ z ∈ closedBall (0 : Point d) r := by
      rw [mem_closedBall, mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        dist_zero_right]
    by_cases hz : z ∈ closedBall (0 : Point d) r
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h' => hz (hiff.mp h'))]
  rw [h]
  exact integral_sub_left_eq_self _ volume q

/-- Second derivatives of the scaled kernel vanish off the closed ball of radius `r`. -/
theorem partialDeriv_partialDeriv_scaledKernel_eq_zero {r : ℝ} (hr : 0 < r) (i j : Fin d)
    {z : Point d} (hz : r < ‖z‖) : partialDeriv i (partialDeriv j (scaledKernel d r)) z = 0 := by
  have hev : scaledKernel d r =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact scaledKernel_eq_zero_of_lt_norm hr hw
  have h0 : partialDeriv j (fun _ : Point d => (0 : ℝ)) = fun _ => 0 := by
    funext w
    unfold partialDeriv
    rw [fderiv_const_apply]
    rfl
  rw [partialDeriv_partialDeriv_congr hev i j, h0]
  unfold partialDeriv
  rw [fderiv_const_apply]
  rfl

/-! ### The lattice Laplacian of a harmonic function -/

/-- **Consistency of the lattice Laplacian.** -/
theorem exists_abs_latticeLaplacian_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set (Point d)}, IsOpen U → ∀ {h : Point d → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) h U → (∀ y ∈ U, ∑ i, partialDeriv i (partialDeriv i h) y = 0) →
      ∀ {x : Point d} {r : ℝ}, 0 < r → closedBall x (3 * r + 3) ⊆ U →
        |∑ j : Fin d, (h (x + Pi.single j 1) + h (x - Pi.single j 1) - 2 * h x)| ≤
          C * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) *
            ∑ j : Fin d, ∫ y in closedBall x (r + 1), |partialDeriv j h y| := by
  obtain ⟨S, hS0, hS⟩ := exists_bound_partialDeriv_partialDeriv_radialMollifier d
  refine ⟨2 * S, by positivity, ?_⟩
  intro U hU h hh hΔ x r hr hB
  have hc0 : 0 ≤ (r ^ d)⁻¹ * r⁻¹ * r⁻¹ := by positivity
  let θ : ContDiffBump x := ⟨2 * r + 2, 3 * r + 3, by linarith, by linarith⟩
  have hθ1 : ∀ y ∈ closedBall x (2 * r + 2), θ y = 1 := fun y hy =>
    θ.one_of_mem_closedBall hy
  have hΘ : ContDiff ℝ (⊤ : ℕ∞) (fun y => θ y * h y) := contDiff_bump_mul hU hh θ hB
  have hΘc : HasCompactSupport (fun y => θ y * h y) := hasCompactSupport_bump_mul θ h
  have hκ := contDiff_scaledKernel d r
  have hκc : HasCompactSupport (scaledKernel d r) := hasCompactSupport_scaledKernel hr
  have hW : ContDiff ℝ (⊤ : ℕ∞)
      ((fun y => θ y * h y) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] scaledKernel d r) :=
    hκc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hΘ.continuous.locallyIntegrable hκ
  -- the convolution agrees with `h` on the ball of radius `r + 1`
  have hWh : ∀ q ∈ ball x (r + 1),
      ((fun y => θ y * h y) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] scaledKernel d r) q =
        h q := by
    intro q hq
    rw [convolution_mul_apply]
    have hBq : closedBall q (2 * r) ⊆ U := by
      refine (closedBall_subset_closedBall' ?_).trans hB
      have := mem_ball.mp hq
      linarith
    rw [← integral_mul_scaledKernel_eq hU hh hΔ hr (by linarith : r < 2 * r) hBq]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : scaledKernel d r z = 0
    · simp only [hz, mul_zero]
    · have hzr : ‖z‖ ≤ r := by
        by_contra hcon
        exact hz (scaledKernel_eq_zero_of_lt_norm hr (not_le.mp hcon))
      have hmem : q - z ∈ closedBall x (2 * r + 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖q - z - x‖ ≤ ‖q - x‖ + ‖z‖ := by
          rw [show q - z - x = (q - x) - z by abel]
          exact norm_sub_le _ _
        have h2 : ‖q - x‖ < r + 1 := by rw [← dist_eq_norm]; exact mem_ball.mp hq
        linarith
      show θ (q - z) * h (q - z) * scaledKernel d r z = h (q - z) * scaledKernel d r z
      rw [hθ1 _ hmem, one_mul]
  have hloc : ((fun y => θ y * h y) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] scaledKernel d r)
      =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : (0 : ℝ) < r + 1))]
      with q hq
    exact hWh q hq
  -- the coordinate derivatives of the cutoff agree with those of `h` near `x`
  have hΘh : ∀ y ∈ ball x (2 * r + 2), ∀ j : Fin d,
      partialDeriv j (fun y => θ y * h y) y = partialDeriv j h y := by
    intro y hy j
    have he : (fun y => θ y * h y) =ᶠ[𝓝 y] h := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [hθ1 z (ball_subset_closedBall hz), one_mul]
    exact congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single j 1)) (he.fderiv_eq (𝕜 := ℝ))
  -- continuity of the derivatives of `h`
  have hdh : ∀ j : Fin d, ContinuousOn (partialDeriv j h) U := fun j =>
    (hh.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hsubU : closedBall x (r + 1) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hB
  -- the third derivative bound
  have hthird : ∀ j : Fin d, ∀ q : Point d, ‖q - x‖ ≤ 1 →
      |partialDeriv j (partialDeriv j (partialDeriv j
          ((fun y => θ y * h y) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] scaledKernel d r))) q| ≤
        (r ^ d)⁻¹ * r⁻¹ * r⁻¹ * S *
          ∫ y in closedBall x (r + 1), |partialDeriv j h y| := by
    intro j q hq
    rw [partialDeriv_three_convolution hΘ hΘc hκ hκc j j j, convolution_mul_apply]
    have hΘj : Continuous (partialDeriv j (fun y => θ y * h y)) :=
      (contDiff_partialDeriv_of_contDiff hΘ j).continuous
    have hK : Continuous (partialDeriv j (partialDeriv j (scaledKernel d r))) :=
      (contDiff_partialDeriv_of_contDiff (contDiff_partialDeriv_of_contDiff hκ j) j).continuous
    have hKs : HasCompactSupport (partialDeriv j (partialDeriv j (scaledKernel d r))) :=
      hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hκc j) j
    have hKc : ∀ z, |partialDeriv j (partialDeriv j (scaledKernel d r)) z| ≤
        (r ^ d)⁻¹ * r⁻¹ * r⁻¹ * S := by
      intro z
      rw [partialDeriv_partialDeriv_scaledKernel, abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left (hS j _) hc0
    refine (abs_integral_mul_le_of_support hΘj hK hKs hKc
      (fun z hz => partialDeriv_partialDeriv_scaledKernel_eq_zero hr j j hz) q).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [setIntegral_closedBall_sub_eq (fun y => |partialDeriv j (fun y => θ y * h y) y|) q r]
    have hsub : closedBall q r ⊆ closedBall x (r + 1) := by
      refine closedBall_subset_closedBall' ?_
      rw [dist_eq_norm]
      linarith
    have hsubB : closedBall q r ⊆ ball x (2 * r + 2) := fun y hy => by
      have := hsub hy
      rw [mem_closedBall] at this
      rw [mem_ball]
      linarith
    rw [setIntegral_congr_fun (g := fun y => |partialDeriv j h y|) measurableSet_closedBall
      (fun y hy => by simp only [hΘh y (hsubB hy) j])]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun y => abs_nonneg _)
      hsub.eventuallyLE
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall x (r + 1))
      ((hdh j).mono hsubU).abs
  -- the one-dimensional estimate along each coordinate line
  have hline : ∀ j : Fin d,
      |h (x + Pi.single j 1) + h (x - Pi.single j 1) - 2 * h x -
          partialDeriv j (partialDeriv j h) x| ≤
        2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹ * S *
          ∫ y in closedBall x (r + 1), |partialDeriv j h y|) := by
    intro j
    have hW1 := contDiff_partialDeriv_of_contDiff hW j
    have hW2 := contDiff_partialDeriv_of_contDiff hW1 j
    have hf : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ =>
        ((fun y => θ y * h y) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] scaledKernel d r)
          (x + s • (Pi.single j 1 : Point d)) :=
      hW.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have e1 := deriv_comp_line_eq hW x j
    have e2 := deriv_comp_line_eq hW1 x j
    have e3 := deriv_comp_line_eq hW2 x j
    have hT := abs_secondDifference_sub_le hf (S := (r ^ d)⁻¹ * r⁻¹ * r⁻¹ * S *
      ∫ y in closedBall x (r + 1), |partialDeriv j h y|) (by
        intro t ht
        rw [e1, e2, e3]
        refine hthird j _ ?_
        rw [add_sub_cancel_left]
        exact (norm_smul_single_le t j).trans (abs_le.mpr ⟨ht.1, ht.2⟩))
    rw [e1, e2] at hT
    have hx1 : x + Pi.single j 1 ∈ ball x (r + 1) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have := norm_smul_single_le (1 : ℝ) j
      rw [one_smul, abs_one] at this
      linarith
    have hx2 : x - Pi.single j 1 ∈ ball x (r + 1) := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have := norm_smul_single_le (1 : ℝ) j
      rw [one_smul, abs_one] at this
      linarith
    have hx0 : x ∈ ball x (r + 1) := mem_ball_self (by linarith)
    simp only [one_smul, neg_one_smul, zero_smul, add_zero, ← sub_eq_add_neg] at hT
    rw [hWh _ hx1, hWh _ hx2, hWh _ hx0, partialDeriv_partialDeriv_congr hloc j j] at hT
    exact hT
  have hsum0 : ∑ j : Fin d, partialDeriv j (partialDeriv j h) x = 0 :=
    hΔ x (hB (mem_closedBall_self (by linarith)))
  have hsplit : ∑ j : Fin d, (h (x + Pi.single j 1) + h (x - Pi.single j 1) - 2 * h x) =
      ∑ j : Fin d, (h (x + Pi.single j 1) + h (x - Pi.single j 1) - 2 * h x -
        partialDeriv j (partialDeriv j h) x) +
      ∑ j : Fin d, partialDeriv j (partialDeriv j h) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, hsum0, add_zero]
  calc |∑ j : Fin d, (h (x + Pi.single j 1) + h (x - Pi.single j 1) - 2 * h x -
        partialDeriv j (partialDeriv j h) x)|
      ≤ ∑ j : Fin d, |h (x + Pi.single j 1) + h (x - Pi.single j 1) - 2 * h x -
        partialDeriv j (partialDeriv j h) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹ * S *
          ∫ y in closedBall x (r + 1), |partialDeriv j h y|) :=
        Finset.sum_le_sum fun j _ => hline j
    _ = 2 * S * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) *
          ∑ j : Fin d, ∫ y in closedBall x (r + 1), |partialDeriv j h y| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

end
end PercolationClusterHomogenization.Continuum
