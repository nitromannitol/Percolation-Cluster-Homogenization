import PercolationClusterHomogenization.Proofs.Continuum.PhysicalCubeDilation

/-!
# Strong dilation continuity for gradients

The prefactor in the chain rule for weak derivatives preserves strong convergence.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

/-- The prefactored inward dilations of an `L²` representative converge in `L²`. -/
theorem tendsto_eLpNorm_physical_cube_inward_smul_mul_sub {d m : ℕ} {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2})) :
    Tendsto (fun a : ℝ => eLpNorm (fun x => a * f (a • x) - f x) 2
      (volume.restrict {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2}))
      (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
  let U : Set (Point d) := {x | ∀ i, |x i| < (3 : ℝ) ^ m / 2}
  have hU : MeasurableSet U := by
    have heq : U = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-((3 : ℝ) ^ m / 2)) ((3 : ℝ) ^ m / 2)) := by
      ext x
      simp [U, abs_lt]
    rw [heq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hfirst := tendsto_eLpNorm_physical_cube_inward_smul_sub hf
  have hscalar : Tendsto (fun a : ℝ => ENNReal.ofReal |a - 1|)
      (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
    have hreal : Tendsto (fun a : ℝ => |a - 1|) (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
      simpa using (((tendsto_id : Tendsto (fun a : ℝ => a) (𝓝 1) (𝓝 1)).mono_left
        nhdsWithin_le_nhds).sub (tendsto_const_nhds :
          Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 1))).abs
    simpa using ENNReal.tendsto_ofReal hreal
  have hsecond : Tendsto (fun a : ℝ => ENNReal.ofReal |a - 1| * eLpNorm f 2 (volume.restrict U))
      (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hscalar (Or.inr hf.2.ne)
  have hsum := hfirst.add hsecond
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hsum)
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hsub : a • U ⊆ U := smul_centeredBox_subset ha.1 ha.2 (by positivity)
  have hfm := memLp_comp_smul_restrict_of_subset hU (ne_of_gt ha.1) hsub hf
  have heq : (fun x => a * f (a • x) - f x) =
      a • (fun x => f (a • x) - f x) + (a - 1) • f := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  calc
    _ ≤ eLpNorm (a • (fun x => f (a • x) - f x)) 2 (volume.restrict U) +
          eLpNorm ((a - 1) • f) 2 (volume.restrict U) :=
      eLpNorm_add_le ((hfm.sub hf).const_smul a).aestronglyMeasurable
        (hf.const_smul (a - 1)).aestronglyMeasurable (by norm_num)
    _ = ‖a‖ₑ * eLpNorm (fun x => f (a • x) - f x) 2 (volume.restrict U) +
          ENNReal.ofReal |a - 1| * eLpNorm f 2 (volume.restrict U) := by
      simp only [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    _ ≤ _ := by
      have haen : ‖a‖ₑ ≤ 1 := by rw [Real.enorm_eq_ofReal ha.1.le]; exact ENNReal.ofReal_le_one.mpr ha.2
      have hmul := mul_le_mul_left haen
        (eLpNorm (fun x => f (a • x) - f x) 2 (volume.restrict U))
      simp only [one_mul] at hmul
      exact add_le_add_left hmul _

end PercolationClusterHomogenization.Continuum
