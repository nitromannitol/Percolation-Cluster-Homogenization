import PercolationClusterHomogenization.Proofs.Continuum.WeakDilation

/-!
# Inward dilation on a coordinate box

The change of variables for an inward dilation controls the norm of the actual
representative on a centered box.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal Topology Pointwise

noncomputable section

/-- Positive inward dilation maps a centered open coordinate box into itself. -/
theorem smul_centeredBox_subset {d : ℕ} {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hr : 0 ≤ r) :
    a • {x : Point d | ∀ i, |x i| < r} ⊆ {x : Point d | ∀ i, |x i| < r} := by
  rw [smul_centeredBox ha]
  intro x hx i
  exact (hx i).trans_le (mul_le_of_le_one_left hr ha1)

/-- Inward dilation preserves `Lᵖ` membership on a measurable set. -/
theorem memLp_comp_smul_restrict_of_subset {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {a : ℝ} (ha : a ≠ 0) (hsub : a • U ⊆ U)
    {p : ℝ≥0∞} {f : Point d → ℝ} (hf : MemLp f p (volume.restrict U)) :
    MemLp (fun x => f (a • x)) p (volume.restrict U) :=
  memLp_comp_smul_restrict hU ha (hf.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- The change-of-variables bound for inward dilation on a measurable set. -/
theorem eLpNorm_comp_smul_restrict_le {d : ℕ} {U : Set (Point d)}
    (hU : MeasurableSet U) {a : ℝ} (ha : a ≠ 0) (hsub : a • U ⊆ U)
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : Point d → ℝ}
    (hf : MemLp f p (volume.restrict U)) :
    eLpNorm (fun x => f (a • x)) p (volume.restrict U) ≤
      (ENNReal.ofReal |(a ^ d)⁻¹|) ^ (1 / p).toReal * eLpNorm f p (volume.restrict U) := by
  have hmeas : Measurable (fun x : Point d => a • x) := by fun_prop
  have htarget : MeasurableSet (a • U) := by
    rw [show a • U = (fun x : Point d => a⁻¹ • x) ⁻¹' U by
      ext x; exact mem_smul_set_iff_inv_smul_mem₀ ha U x]
    exact hU.preimage (by fun_prop)
  have hpre : (fun x : Point d => a • x) ⁻¹' (a • U) = U := by
    ext x
    simp [mem_smul_set_iff_inv_smul_mem₀ ha, ha]
  have hmap : Measure.map (fun x : Point d => a • x) (volume.restrict U) =
      ENNReal.ofReal |(a ^ d)⁻¹| • volume.restrict (a • U) := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map hmeas htarget, Measure.map_addHaar_smul volume ha,
      Measure.restrict_smul]
    simp
  have hm : AEStronglyMeasurable f
      (Measure.map (fun x : Point d => a • x) (volume.restrict U)) := by
    rw [hmap]
    exact ((hf.mono_measure (Measure.restrict_mono hsub le_rfl)).smul_measure (by simp)).1
  calc
    _ = eLpNorm f p (Measure.map (fun x : Point d => a • x) (volume.restrict U)) :=
      (eLpNorm_map_measure hm hmeas.aemeasurable).symm
    _ = (ENNReal.ofReal |(a ^ d)⁻¹|) ^ (1 / p).toReal *
        eLpNorm f p (volume.restrict (a • U)) := by
      rw [hmap, eLpNorm_smul_measure_of_ne_top hp]
      rfl
    _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)) _

end
end PercolationClusterHomogenization.Continuum
