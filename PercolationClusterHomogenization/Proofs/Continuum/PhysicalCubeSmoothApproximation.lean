import PercolationClusterHomogenization.Proofs.Continuum.PhysicalCubeGradientDilation
import PercolationClusterHomogenization.Proofs.Continuum.SmoothLocalApproximation

/-!
# Smooth approximation on a physical cube

Inward dilation creates a collar in which a weak Sobolev graph can be mollified.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

private theorem cast_weakW1_value {d : ℕ} {U V : Set (Point d)} (h : U = V)
    (u : WeakW1 U 2) : (h ▸ u).value = u.value := by
  cases h
  rfl

private theorem cast_weakW1_grad {d : ℕ} {U V : Set (Point d)} (h : U = V)
    (u : WeakW1 U 2) : (h ▸ u).grad = u.grad := by
  cases h
  rfl

/-- A weak Sobolev graph on a physical cube can be approximated by globally smooth functions. -/
theorem WeakW1.exists_smooth_approximation_physical_cube {d m : ℕ}
    (u : WeakW1 {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2} 2)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      eLpNorm (g - u.value) 2
        (volume.restrict {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2}) < ε ∧
      ∀ i, eLpNorm (partialDeriv i g - u.grad i) 2
        (volume.restrict {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2}) < ε := by
  let r : ℝ := (3 : ℝ) ^ m / 2
  let V : Set (Point d) := {x | ∀ i, |x i| < r}
  have hr : 0 < r := by dsimp [r]; positivity
  have hVeq : V = Set.pi Set.univ (fun _ : Fin d => Ioo (-r) r) := by
    ext x
    simp [V, abs_lt]
  have hV : MeasurableSet V := by
    rw [hVeq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2) (by simp) (ne_of_gt hε)
  have hδ' : (0 : ℝ≥0∞) < δ := by exact_mod_cast hδ
  let F := 𝓝[Ioo (0 : ℝ) 1] 1
  haveI : NeBot F := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num, le_rfl⟩)
  have hF : F ≤ 𝓝[Ioc (0 : ℝ) 1] 1 := nhdsWithin_mono _ Ioo_subset_Ioc_self
  have hval := ((tendsto_eLpNorm_physical_cube_inward_smul_sub u.value_memLp).mono_left hF).eventually
    (gt_mem_nhds hδ')
  have hgrad : ∀ᶠ a in F, ∀ i : Fin d,
      eLpNorm (fun x => a * u.grad i (a • x) - u.grad i x) 2 (volume.restrict V) < δ := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((tendsto_eLpNorm_physical_cube_inward_smul_mul_sub (u.grad_memLp i)).mono_left hF).eventually
      (gt_mem_nhds hδ')
  have haevent : ∀ᶠ a : ℝ in F, a ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  obtain ⟨a, ha, haval, hagrad⟩ := (haevent.and (hval.and hgrad)).exists
  let U : Set (Point d) := {x | ∀ i, |x i| < r / a}
  have hrR : r < r / a := (lt_div_iff₀ ha.1).2 (mul_lt_of_lt_one_right hr ha.2)
  have hUeq : U = Set.pi Set.univ (fun _ : Fin d => Ioo (-(r / a)) (r / a)) := by
    ext x
    simp [U, abs_lt]
  have hU : MeasurableSet U := by
    rw [hUeq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hfinite : volume U ≠ ⊤ := by
    rw [hUeq, Real.volume_pi_Ioo]
    simp
  have hVU : V ⊆ U := fun x hx i => (hx i).trans hrR
  have hscale : a • U = V := by
    rw [show U = {x : Point d | ∀ i, |x i| < r / a} from rfl, smul_centeredBox ha.1]
    have h : a * (r / a) = r := by field_simp [ne_of_gt ha.1]
    simp only [h, V]
  let w : WeakW1 (a • U) 2 := hscale.symm ▸ u
  have hwv : w.value = u.value := cast_weakW1_value hscale.symm u
  have hwg : w.grad = u.grad := cast_weakW1_grad hscale.symm u
  obtain ⟨g, hg, hga, hgi⟩ := w.exists_smooth_approximation_comp_smul hU hfinite hV hVU ha.1
    (eventually_shrinkingBump_fits_centeredBox hrR) hδ'
  rw [hwv] at hga
  simp only [hwg] at hgi
  have hsub : a • V ⊆ V := smul_centeredBox_subset ha.1 ha.2.le hr.le
  have hmulv := memLp_comp_smul_restrict_of_subset hV (ne_of_gt ha.1) hsub u.value_memLp
  refine ⟨g, hg, ?_, ?_⟩
  · have heq : g - u.value = (g - fun x => u.value (a • x)) +
        (fun x => u.value (a • x) - u.value x) := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    have hs := eLpNorm_add_le (hg.continuous.aestronglyMeasurable.restrict.sub hmulv.1)
      (hmulv.sub u.value_memLp).1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact hs.trans_lt (lt_of_le_of_lt (add_le_add hga.le haval.le) (by simpa [mul_two] using hδε))
  · intro i
    have hsmul := (memLp_comp_smul_restrict_of_subset hV (ne_of_gt ha.1) hsub (u.grad_memLp i)).const_mul a
    have hder : Continuous (partialDeriv i g) :=
      ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
    have heq : partialDeriv i g - u.grad i =
        (fun x => partialDeriv i g x - a * u.grad i (a • x)) +
          (fun x => a * u.grad i (a • x) - u.grad i x) := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [heq]
    have hs := eLpNorm_add_le (hder.aestronglyMeasurable.restrict.sub hsmul.1)
      (hsmul.sub (u.grad_memLp i)).1 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact hs.trans_lt (lt_of_le_of_lt (add_le_add (hgi i).le (hagrad i).le) (by simpa [mul_two] using hδε))

end PercolationClusterHomogenization.Continuum
