import PercolationClusterHomogenization.Proofs.Continuum.InwardDilationLimit

/-!
# Strong dilation continuity on physical cubes

An inward dilation of an `L²` function on the centered cube of side `3^m`
converges to the original representative in `L²`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

/-- Inward dilations converge in `L²` on a centered physical triadic cube. -/
theorem tendsto_eLpNorm_physical_cube_inward_smul_sub {d m : ℕ} {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2})) :
    Tendsto (fun a : ℝ => eLpNorm (fun x => f (a • x) - f x) 2
      (volume.restrict {x : Point d | ∀ i, |x i| < (3 : ℝ) ^ m / 2}))
      (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
  let r : ℝ := (3 : ℝ) ^ m / 2
  let U : Set (Point d) := {x | ∀ i, |x i| < r}
  let K : Set (Point d) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-r) r)
  have hUeq : U = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-r) r) := by
    ext x
    simp [U, abs_lt]
  have hU : MeasurableSet U := by
    rw [hUeq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hfin : volume U ≠ ∞ := by
    rw [hUeq, Real.volume_pi_Ioo]
    simp
  have hK : IsCompact K := by
    have hh : IsCompact {x : Point d | ∀ i, x i ∈ Icc (-r) r} :=
      isCompact_pi_infinite (fun _ => isCompact_Icc)
    convert hh using 1
    ext x
    simp [K, Pi.le_def, forall_and]
  have hUK : U ⊆ K := by
    intro x hx
    simp only [U, Set.mem_setOf_eq] at hx
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    have hi := (abs_lt.mp (hx i))
    exact ⟨hi.1.le, hi.2.le⟩
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hinward : ∀ a ∈ Ioc (0 : ℝ) 1, a • U ⊆ U := by
    intro a ha
    exact smul_centeredBox_subset ha.1 ha.2 hr
  exact tendsto_eLpNorm_inward_comp_smul_sub hU hfin hK hUK hinward hf

end PercolationClusterHomogenization.Continuum
