import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientCaccioppoli
import PercolationClusterHomogenization.Proofs.Continuum.SmoothCubeCutoffDerivative
import PercolationClusterHomogenization.Proofs.Continuum.InteriorCubeMollifierFit
import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollificationContraction

/-!
# Interior estimates for mollified gradients

Cutoffs turn the weighted Caccioppoli estimate into a coordinatewise estimate on
an inner cube.
-/

namespace PercolationClusterHomogenization.Continuum

open Set MeasureTheory Filter
open scoped BigOperators Topology ENNReal

noncomputable section

/-- A continuous function is integrable on a positive cube. -/
private theorem integrableOn_openCube_of_continuous {d : ℕ} {b : Point d} {t : ℝ}
    (ht : 0 < t) {f : Point d → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict (openCube b t)) := by
  apply (hf.continuousOn.integrableOn_compact (μ := volume) ?_).mono_set subset_closure
  rw [closure_openCube b ht]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private theorem volume_openCube_ne_top {d : ℕ} (a : Point d) {s : ℝ} (hs : 0 < s) :
    volume (openCube a s) ≠ ⊤ := by
  have hc : IsCompact (closure (openCube a s)) := by
    rw [closure_openCube a hs]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact ((measure_mono subset_closure).trans_lt (hc.measure_lt_top (μ := volume))).ne

/-- A cutoff estimate bounds each derivative on the plateau by the full value energy. -/
theorem cutoff_coordinate_energy_le {d : ℕ} {b : Point d} {t r C : ℝ}
    (ht : 0 < t) (hr : 0 < r)
    (η : TestFunction (openCube (fun i => b i - r) (t + 2 * r)))
    (hplateau : ∀ x ∈ openCube b t, η.val x = 1)
    (hbound : ∀ i x, |partialDeriv i η.val x| ≤ C / r)
    (h : Point d → ℝ) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hfull : Integrable (fun x => h x ^ 2) volume)
    (henergy : Integrable (fun x => η.val x ^ 2 *
      ∑ i : Fin d, partialDeriv i h x ^ 2)
      (volume.restrict (openCube (fun i => b i - r) (t + 2 * r))))
    (hcut : Integrable (fun x => h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2)
      (volume.restrict (openCube (fun i => b i - r) (t + 2 * r))))
    (hest : (∫ x in openCube (fun i => b i - r) (t + 2 * r), η.val x ^ 2 *
      ∑ i : Fin d, partialDeriv i h x ^ 2) ≤
      4 * ∫ x in openCube (fun i => b i - r) (t + 2 * r),
        h x ^ 2 * ∑ i : Fin d, partialDeriv i η.val x ^ 2)
    (i : Fin d) :
    Integrable (fun x => partialDeriv i h x ^ 2) (volume.restrict (openCube b t)) ∧
    (∫ x in openCube b t, partialDeriv i h x ^ 2) ≤
      (4 * (d : ℝ) * (C / r) ^ 2) * ∫ x, h x ^ 2 := by
  let W := openCube (fun i => b i - r) (t + 2 * r)
  have hsub : openCube b t ⊆ W := openCube_subset_expanded b t hr.le
  have hd (j : Fin d) : Continuous (partialDeriv j h) :=
    ((hh.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hi : Integrable (fun x => partialDeriv i h x ^ 2) (volume.restrict (openCube b t)) :=
    integrableOn_openCube_of_continuous ht ((hd i).pow 2)
  have heV : IntegrableOn (fun x => η.val x ^ 2 *
      ∑ j : Fin d, partialDeriv j h x ^ 2) (openCube b t) volume :=
    (show IntegrableOn _ W volume from henergy).mono_set hsub
  have hle : (∫ x in openCube b t, partialDeriv i h x ^ 2) ≤
      ∫ x in W, η.val x ^ 2 * ∑ j : Fin d, partialDeriv j h x ^ 2 := by
    calc
      _ ≤ ∫ x in openCube b t, η.val x ^ 2 * ∑ j : Fin d, partialDeriv j h x ^ 2 := by
        apply integral_mono_ae hi heV
        filter_upwards [ae_restrict_mem (isOpen_openCube b t).measurableSet] with x hx
        rw [hplateau x hx]
        simp only [one_pow, one_mul]
        exact Finset.single_le_sum (f := fun j : Fin d => partialDeriv j h x ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) henergy
  have hbound' (x : Point d) : ∑ j : Fin d, partialDeriv j η.val x ^ 2 ≤
      (d : ℝ) * (C / r) ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin d, (C / r) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [abs_nonneg (partialDeriv j η.val x), hbound j x, sq_abs (partialDeriv j η.val x)]
      _ = _ := by simp
  have hcutle : (∫ x in W, h x ^ 2 * ∑ j : Fin d, partialDeriv j η.val x ^ 2) ≤
      ((d : ℝ) * (C / r) ^ 2) * ∫ x, h x ^ 2 := by
    calc
      _ ≤ ∫ x in W, ((d : ℝ) * (C / r) ^ 2) * h x ^ 2 := by
        apply integral_mono hcut (hfull.restrict.const_mul _)
        intro x
        nlinarith [hbound' x, sq_nonneg (h x)]
      _ ≤ ∫ x, ((d : ℝ) * (C / r) ^ 2) * h x ^ 2 := by
        apply integral_mono_measure Measure.restrict_le_self _ (hfull.const_mul _)
        exact Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (sq_nonneg _)
      _ = _ := integral_const_mul _ _
  refine ⟨hi, ?_⟩
  calc
    _ ≤ _ := hle
    _ ≤ _ := hest
    _ ≤ 4 * (((d : ℝ) * (C / r) ^ 2) * ∫ x, h x ^ 2) := by gcongr
    _ = _ := by ring


/-- Eventually the derivatives of every mollified weak gradient have a uniform
interior estimate in terms of the full mollified value energy. -/
theorem exists_eventually_mollified_gradient_shell (d : ℕ) [Nonempty (Fin d)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Point d} {s t : ℝ}, 0 < s → 0 < t →
    closure (openCube b t) ⊆ openCube a s →
    ∀ {A : ℝ} {v : WeakW1 (openCube a s) 2}, IsScalarHarmonic A v → A ≠ 0 →
    ∀ᶠ n in atTop, ∀ i j : Fin d,
      Integrable (fun x => partialDeriv i
        (interiorMollification (openCube a s) (v.grad j) ((shrinkingBump d n).normed volume)) x ^ 2)
        (volume.restrict (openCube b t)) ∧
      (∫ x in openCube b t, partialDeriv i
        (interiorMollification (openCube a s) (v.grad j) ((shrinkingBump d n).normed volume)) x ^ 2) ≤
        (C / (cubeBoundaryDistance (openCube a s) (openCube b t)) ^ 2) *
          ∫ x, (interiorMollification (openCube a s) (v.grad j)
            ((shrinkingBump d n).normed volume) x) ^ 2 := by
  obtain ⟨K, hK, hcutoff⟩ := exists_smoothCubeTest d
  refine ⟨64 * (d : ℝ) * K ^ 2, by positivity, ?_⟩
  intro a b s t hs ht hsub A v hv hA
  have hfinite := volume_openCube_ne_top a hs
  let D := cubeBoundaryDistance (openCube a s) (openCube b t)
  have hD : 0 < D := cubeBoundaryDistance_pos_of_closure_subset hs ht hsub
  have hr : 0 < D / 4 := by positivity
  obtain ⟨η, _, hplateau, hbound⟩ := hcutoff b t hr
  filter_upwards [eventually_shrinkingBump_fits_openCube hs ht hsub] with n hfit i j
  let ρ := (shrinkingBump d n).normed volume
  let h := interiorMollification (openCube a s) (v.grad j) ρ
  have hU := (isOpen_openCube a s).measurableSet
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := (shrinkingBump d n).contDiff_normed
  have hc : HasCompactSupport ρ := (shrinkingBump d n).hasCompactSupport_normed
  have hh : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_interiorMollification hU hfinite (v.grad_memLp j) hρ hc
  have hcontract := eLpNorm_interiorMollification_le hU (v.grad_memLp j)
    hρ.continuous.measurable (shrinkingBump d n).nonneg_normed
    (lintegral_shrinkingBump_normed d n)
  have hlp : MemLp h 2 volume := ⟨hh.continuous.aestronglyMeasurable,
    lt_of_le_of_lt hcontract (v.grad_memLp j).2⟩
  have hfull : Integrable (fun x => h x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hh.continuous.aestronglyMeasurable).mp hlp
  obtain ⟨he, hc', hec⟩ := hv.mollified_gradient_caccioppoli hU hfinite
    (isOpen_openCube (fun i => b i - D / 4) (t + 2 * (D / 4))) hA ρ hρ hc hfit j η
  obtain ⟨hi, hb⟩ := cutoff_coordinate_energy_le ht hr η hplateau hbound h hh hfull he hc' hec i
  refine ⟨hi, ?_⟩
  convert hb using 1
  dsimp [D] at *
  congr 1
  field_simp
  ring


private theorem ofReal_integral_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  have he := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (2 : NNReal)) (by norm_num)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at he
  rw [he]
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

/-- A fixed inner cube has uniform square-integrable derivatives of every
mollified weak gradient, controlled by its original outer-cube energy. -/
theorem exists_eventually_mollified_gradient_energy (d : ℕ) [Nonempty (Fin d)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Point d} {s t : ℝ}, 0 < s → 0 < t →
    closure (openCube b t) ⊆ openCube a s →
    ∀ {A : ℝ} {v : WeakW1 (openCube a s) 2}, IsScalarHarmonic A v → A ≠ 0 →
    ∀ᶠ n in atTop, ∀ i j : Fin d,
      Integrable (fun x => partialDeriv i
        (interiorMollification (openCube a s) (v.grad j) ((shrinkingBump d n).normed volume)) x ^ 2)
        (volume.restrict (openCube b t)) ∧
      (∫ x in openCube b t, partialDeriv i
        (interiorMollification (openCube a s) (v.grad j) ((shrinkingBump d n).normed volume)) x ^ 2) ≤
        (C / (cubeBoundaryDistance (openCube a s) (openCube b t)) ^ 2) *
          ∫ x in openCube a s, v.grad j x ^ 2 := by
  obtain ⟨C, hC, hest⟩ := exists_eventually_mollified_gradient_shell d
  refine ⟨C, hC, ?_⟩
  intro a b s t hs ht hsub A v hv hA
  have hfinite := volume_openCube_ne_top a hs
  filter_upwards [hest hs ht hsub hv hA] with n hn i j
  obtain ⟨hi, hb⟩ := hn i j
  refine ⟨hi, hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC (sq_nonneg _))
  let ρ := (shrinkingBump d n).normed volume
  let h := interiorMollification (openCube a s) (v.grad j) ρ
  have hU := (isOpen_openCube a s).measurableSet
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := (shrinkingBump d n).contDiff_normed
  have hc : HasCompactSupport ρ := (shrinkingBump d n).hasCompactSupport_normed
  have hh : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_interiorMollification hU hfinite (v.grad_memLp j) hρ hc
  have hcontract := eLpNorm_interiorMollification_le hU (v.grad_memLp j)
    hρ.continuous.measurable
    (shrinkingBump d n).nonneg_normed (lintegral_shrinkingBump_normed d n)
  have hlp : MemLp h 2 volume := ⟨hh.continuous.aestronglyMeasurable,
    lt_of_le_of_lt hcontract (v.grad_memLp j).2⟩
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (μ := volume.restrict (openCube a s))
    (fun x => sq_nonneg (v.grad j x)))).mp
  rw [ofReal_integral_sq_eq_eLpNorm_sq hlp,
    ofReal_integral_sq_eq_eLpNorm_sq (v.grad_memLp j)]
  exact pow_le_pow_left' hcontract 2

end
end PercolationClusterHomogenization.Continuum
