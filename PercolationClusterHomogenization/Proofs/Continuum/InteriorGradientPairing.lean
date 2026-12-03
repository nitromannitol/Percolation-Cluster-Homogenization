import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationPairing
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollifiedGradientShell
import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy

/-!
# Bounded pairings of weak gradients

Interior energy estimates bound the distributional derivative of a gradient coordinate.
-/

namespace PercolationClusterHomogenization.Continuum

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

private theorem smooth_integral_mul_test_partial {d : ℕ} {V : Set (Point d)}
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (φ : TestFunction V) (i : Fin d) :
    (∫ x in V, f x * partialDeriv i φ.val x) =
      -(∫ x in V, partialDeriv i f x * φ.val x) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have ht : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ.val) :=
    (φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hp : Integrable (fun x => f x * partialDeriv i φ.val x) :=
    (hf.continuous.mul ht.continuous).integrable_of_hasCompactSupport
      ((φ.compact.fderiv_apply ℝ (Pi.single i 1)).mul_left)
  have hq : Integrable (fun x => partialDeriv i f x * φ.val x) :=
    (hs.continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport φ.compact.mul_left
  have hr : Integrable (fun x => f x * φ.val x) :=
    (hf.continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport φ.compact.mul_left
  have hibp : (∫ x, f x * partialDeriv i φ.val x) =
      -(∫ x, partialDeriv i f x * φ.val x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hq hp hr
      (fun x _ => (hf.differentiable (by simp)) x)
      (fun x _ => (φ.smooth.differentiable (by simp)) x)
  have hl : (∫ x in V, f x * partialDeriv i φ.val x) =
      ∫ x, f x * partialDeriv i φ.val x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : partialDeriv i φ.val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht =>
        hx (φ.supported ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) ht)))
    rw [hz, mul_zero]
  have hr' : (∫ x in V, partialDeriv i f x * φ.val x) =
      ∫ x, partialDeriv i f x * φ.val x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.supported ht)), mul_zero]
  rw [hl, hr', hibp]

private theorem abs_integral_mul_le_sqrt_energy {d : ℕ} {V : Set (Point d)}
    {f : Point d → ℝ} (hf : MemLp f 2 (volume.restrict V)) (φ : TestFunction V)
    {E : ℝ} (hE : (∫ x in V, f x ^ 2) ≤ E) :
    |∫ x in V, f x * φ.val x| ≤ Real.sqrt E * ‖(test_memLp φ).toLp φ.val‖ := by
  let F := hf.toLp f
  let P := (test_memLp φ).toLp φ.val
  have heq : inner ℝ F P = ∫ x in V, f x * φ.val x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, (test_memLp φ).coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy]
  have hF : ‖F‖ ^ 2 = ∫ x in V, f x ^ 2 := by
    rw [l2_norm_sq]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hs : ‖F‖ ≤ Real.sqrt E := by
    rw [← Real.sqrt_sq (norm_nonneg F)]
    exact Real.sqrt_le_sqrt (hF ▸ hE)
  calc
    |∫ x in V, f x * φ.val x| = |inner ℝ F P| := by rw [heq]
    _ ≤ ‖F‖ * ‖P‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) F P
    _ ≤ Real.sqrt E * ‖P‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg P)

/-- The actual weak gradient has a bounded distributional derivative on an inner cube. -/
theorem exists_bounded_gradient_test_pairing (d : ℕ) [Nonempty (Fin d)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Point d} {s t : ℝ}, 0 < s → 0 < t →
    closure (openCube b t) ⊆ openCube a s →
    ∀ {A : ℝ} {v : WeakW1 (openCube a s) 2}, IsScalarHarmonic A v → A ≠ 0 →
    ∀ (i j : Fin d) (φ : TestFunction (openCube b t)),
      |∫ x in openCube b t, v.grad j x * partialDeriv i φ.val x| ≤
        Real.sqrt ((C / (cubeBoundaryDistance (openCube a s) (openCube b t)) ^ 2) *
          ∫ x in openCube a s, v.grad j x ^ 2) * ‖(test_memLp φ).toLp φ.val‖ := by
  obtain ⟨C, hC, henergy⟩ := exists_eventually_mollified_gradient_energy d
  refine ⟨C, hC, ?_⟩
  intro a b s t hs ht hsub A v hv hA i j φ
  have hfinite : volume (openCube a s) ≠ ⊤ := by
    have hc : IsCompact (closure (openCube a s)) := by
      rw [closure_openCube a hs]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    exact ((measure_mono subset_closure).trans_lt (hc.measure_lt_top (μ := volume))).ne
  have hVU : openCube b t ⊆ openCube a s := subset_closure.trans hsub
  have hlim := v.tendsto_integral_mollified_grad_mul_test_partial
    (isOpen_openCube a s).measurableSet hfinite hVU φ i j
  apply le_of_tendsto (hlim.abs)
  filter_upwards [henergy hs ht hsub hv hA] with n hn
  let f := interiorMollification (openCube a s) (v.grad j) ((shrinkingBump d n).normed volume)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_interiorMollification (isOpen_openCube a s).measurableSet hfinite (v.grad_memLp j)
      (shrinkingBump d n).contDiff_normed (shrinkingBump d n).hasCompactSupport_normed
  have hdf : Continuous (partialDeriv i f) :=
    ((hf.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hlp : MemLp (partialDeriv i f) 2 (volume.restrict (openCube b t)) :=
    (memLp_two_iff_integrable_sq hdf.aestronglyMeasurable.restrict).mpr (hn i j).1
  rw [smooth_integral_mul_test_partial f hf φ i, abs_neg]
  exact abs_integral_mul_le_sqrt_energy hlp φ (hn i j).2

end
end PercolationClusterHomogenization.Continuum
