import PercolationClusterHomogenization.Proofs.Continuum.OneDimensionalForcedResidualConstancy
import PercolationClusterHomogenization.Proofs.Continuum.CubeNormalizationBounds

/-!
# One-dimensional forced gradient integrability

The constant residual transfers the integrability of the forcing to the gradient.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The gradient of a one-dimensional forced solution inherits the integrability of the forcing. -/
theorem memLp_grad_of_isScalarForced_one {m : ℕ} (a : Point 1)
    (u : WeakW1 (triadicOpenCube m a) 2) (F : Fin 1 → Point 1 → ℝ)
    (hF2 : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m a)))
    (hu : IsScalarForced 1 u F hF2) (p : ℝ≥0∞)
    (hFp : ∀ i, MemLp (F i) p (volume.restrict (triadicOpenCube m a))) :
    ∀ i, MemLp (u.grad i) p (volume.restrict (triadicOpenCube m a)) := by
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  by_cases hm : m = 0
  · subst m
    exact memLp_triadicOpenCube_zero (by norm_num) a p _
  · letI := isFiniteMeasure_triadicOpenCube m a
    obtain ⟨c, hc⟩ := ae_scalarForced_residual_eq_const (Nat.pos_of_ne_zero hm) a u F hF2 hu
    have heq : (fun x => F 0 x + c) =ᵐ[volume.restrict (triadicOpenCube m a)] u.grad 0 := by
      filter_upwards [hc] with x hx
      linarith
    exact MemLp.ae_eq heq ((hFp 0).add (memLp_const c))

/-- A positive-scale normalized interval has mass at least one half. -/
theorem half_le_cubeMeasure_univ_one {m : ℕ} (hm : 0 < m) (a : Point 1) :
    (2 : ℝ≥0∞)⁻¹ ≤ cubeMeasure m a Set.univ := by
  have h := normalization_mul_two_inv_pow_le_volume_triadicOpenCube hm a
  simp only [pow_one] at h
  rw [cubeMeasure, Measure.smul_apply, Measure.restrict_apply_univ]
  calc
    (2 : ℝ≥0∞)⁻¹ = (cubeNormalization 1 m)⁻¹ *
        ((2 : ℝ≥0∞)⁻¹ * cubeNormalization 1 m) := by
      rw [mul_comm ((2 : ℝ≥0∞)⁻¹), ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp [cubeNormalization]) (by simp [cubeNormalization])]
      simp
    _ ≤ _ := mul_le_mul_right h _

/-- On a normalized interval, the norm of a constant is controlled uniformly by its L² norm. -/
theorem eLpNorm_const_le_two_mul {m : ℕ} (hm : 0 < m) (a : Point 1)
    (p : ℝ) (hp : 0 < p) (c : ℝ) :
    eLpNorm (fun _ : Point 1 => c) (ENNReal.ofReal p) (cubeMeasure m a) ≤
      2 * eLpNorm (fun _ : Point 1 => c) 2 (cubeMeasure m a) := by
  have hmass := cubeMeasure_univ_le_one m a
  have hhalf := half_le_cubeMeasure_univ_one hm a
  have hsqrt : (2 : ℝ≥0∞)⁻¹ ≤ (cubeMeasure m a Set.univ) ^ ((1 : ℝ) / 2) := by
    calc
      _ ≤ cubeMeasure m a Set.univ := hhalf
      _ = (cubeMeasure m a Set.univ) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge hmass (by norm_num)
  rw [eLpNorm_const' c (by simpa using hp) ENNReal.ofReal_ne_top,
    eLpNorm_const' c (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal hp.le]
  norm_num only [ENNReal.toReal_ofNat]
  calc
    _ ≤ ‖c‖ₑ * 1 := mul_le_mul_right
      (ENNReal.rpow_le_one hmass (one_div_nonneg.mpr hp.le)) _
    _ = ‖c‖ₑ * (2 * (2 : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    _ ≤ ‖c‖ₑ * (2 * (cubeMeasure m a Set.univ) ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_right (mul_le_mul_right hsqrt 2) _
    _ = _ := by ac_rfl

/-- In one dimension the gradient magnitude is the absolute coordinate. -/
theorem gradMagnitude_one (g : Fin 1 → Point 1 → ℝ) (x : Point 1) :
    gradMagnitude g x = |g 0 x| := by
  simp [gradMagnitude, Real.sqrt_sq_eq_abs]

/-- The one-dimensional forced gradient satisfies a uniform normalized estimate. -/
theorem normalizedPower_grad_le_of_isScalarForced_one {m : ℕ} (a : Point 1)
    (u : WeakW1 (triadicOpenCube m a) 2) (F : Fin 1 → Point 1 → ℝ)
    (hF2 : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m a)))
    (hu : IsScalarForced 1 u F hF2) (r : ℝ) (hr : 2 ≤ r)
    (hFr : ∀ i, MemLp (F i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m a))) :
    normalizedPower m (triadicOpenCube m a) r (gradMagnitude u.grad) ≤
      3 * (normalizedPower m (triadicOpenCube m a) 2 (gradMagnitude u.grad) +
        normalizedPower m (triadicOpenCube m a) r (gradMagnitude F)) := by
  have hr0 : 0 < r := by linarith
  by_cases hm : m = 0
  · subst m
    rw [normalizedPower_triadicOpenCube_zero (by norm_num) a r hr0]
    exact bot_le
  · have hm' : 0 < m := Nat.pos_of_ne_zero hm
    let μ := cubeMeasure m a
    have hu2 : MemLp (u.grad 0) 2 μ := by
      exact (u.grad_memLp 0).smul_measure (by simp [cubeNormalization])
    have hf2 : MemLp (F 0) 2 μ := by
      exact (hF2 0).smul_measure (by simp [cubeNormalization])
    have hfr : MemLp (F 0) (ENNReal.ofReal r) μ := by
      exact (hFr 0).smul_measure (by simp [cubeNormalization])
    obtain ⟨c, hc⟩ := ae_scalarForced_residual_eq_const hm' a u F hF2 hu
    have hcμ : ∀ᵐ x ∂μ, u.grad 0 x - F 0 x = c :=
      Measure.ae_smul_measure hc _
    have heq : u.grad 0 =ᵐ[μ] (fun x => F 0 x + c) := by
      filter_upwards [hcμ] with x hx
      linarith
    have heqc : (fun _ : Point 1 => c) =ᵐ[μ] (fun x => u.grad 0 x - F 0 x) := by
      filter_upwards [hcμ] with x hx
      exact hx.symm
    have hc2 : eLpNorm (fun _ : Point 1 => c) 2 μ ≤
        eLpNorm (u.grad 0) 2 μ + eLpNorm (F 0) 2 μ := by
      rw [eLpNorm_congr_ae heqc]
      exact eLpNorm_sub_le hu2.aestronglyMeasurable hf2.aestronglyMeasurable (by norm_num)
    have hfcomp : eLpNorm (F 0) 2 μ ≤ eLpNorm (F 0) (ENNReal.ofReal r) μ := by
      exact cube_eLpNorm_mono m a (by norm_num) ENNReal.ofReal_ne_top
        (by simpa using ENNReal.ofReal_le_ofReal hr) hfr.aestronglyMeasurable
    have hgrad : eLpNorm (u.grad 0) (ENNReal.ofReal r) μ ≤
        eLpNorm (F 0) (ENNReal.ofReal r) μ +
          2 * (eLpNorm (u.grad 0) 2 μ + eLpNorm (F 0) 2 μ) := by
      calc
        _ = eLpNorm (fun x => F 0 x + c) (ENNReal.ofReal r) μ := eLpNorm_congr_ae heq
        _ ≤ eLpNorm (F 0) (ENNReal.ofReal r) μ +
            eLpNorm (fun _ : Point 1 => c) (ENNReal.ofReal r) μ :=
          eLpNorm_add_le hfr.aestronglyMeasurable aestronglyMeasurable_const
            (by simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ r by linarith))
        _ ≤ _ := add_le_add_right ((eLpNorm_const_le_two_mul hm' a r hr0 c).trans
          (mul_le_mul_right hc2 2)) _
    rw [normalizedPower_eq_eLpNorm m a r hr0,
      normalizedPower_eq_eLpNorm m a 2 (by norm_num),
      normalizedPower_eq_eLpNorm m a r hr0]
    have hn (g : Fin 1 → Point 1 → ℝ) (p : ℝ≥0∞) :
        eLpNorm (gradMagnitude g) p μ = eLpNorm (g 0) p μ := by
      have he : gradMagnitude g = fun x => ‖g 0 x‖ := by
        funext x
        simp only [gradMagnitude_one, Real.norm_eq_abs]
      rw [he, eLpNorm_norm]
    rw [hn, hn, hn]
    calc
      _ ≤ eLpNorm (F 0) (ENNReal.ofReal r) μ +
          2 * (eLpNorm (u.grad 0) 2 μ + eLpNorm (F 0) 2 μ) := hgrad
      _ ≤ eLpNorm (F 0) (ENNReal.ofReal r) μ +
          2 * (eLpNorm (u.grad 0) 2 μ + eLpNorm (F 0) (ENNReal.ofReal r) μ) :=
        add_le_add_right (mul_le_mul_right (add_le_add_right hfcomp _) 2) _
      _ ≤ (eLpNorm (u.grad 0) 2 μ + eLpNorm (F 0) (ENNReal.ofReal r) μ) +
          2 * (eLpNorm (u.grad 0) 2 μ + eLpNorm (F 0) (ENNReal.ofReal r) μ) :=
        add_le_add_left (le_add_left le_rfl) _
      _ = _ := by rw [← one_add_mul]; norm_num

/-- The fixed intermediate exponent gives the gradient part of the cube Meyers estimate. -/
theorem oneDimensional_meyers_gradient (t : ℝ) (ht : 2 < t) :
    ∃ r : ℝ, 2 < r ∧ r < t ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (m : ℕ) (a : Point 1) (u : WeakW1 (triadicOpenCube m a) 2)
        (F : Fin 1 → Point 1 → ℝ)
        (hF2 : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m a))),
        HasZeroTrace u → IsScalarForced 1 u F hF2 →
        (∀ i, MemLp (F i) (ENNReal.ofReal r) (volume.restrict (triadicOpenCube m a))) →
        (∀ i, MemLp (u.grad i) (ENNReal.ofReal r)
          (volume.restrict (triadicOpenCube m a))) ∧
        normalizedPower m (triadicOpenCube m a) r (gradMagnitude u.grad) ≤
          K * (normalizedPower m (triadicOpenCube m a) 2 (gradMagnitude u.grad) +
            normalizedPower m (triadicOpenCube m a) r (gradMagnitude F)) := by
  refine ⟨(2 + t) / 2, by linarith, by linarith, 3, by norm_num, ?_⟩
  intro m a u F hF2 _ hu hFr
  exact ⟨memLp_grad_of_isScalarForced_one a u F hF2 hu _ hFr,
    normalizedPower_grad_le_of_isScalarForced_one a u F hF2 hu _ (by linarith) hFr⟩

end
end PercolationClusterHomogenization.Continuum
