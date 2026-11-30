import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuDirichlet

/-!
# Bounded solutions to the cluster Dirichlet problem

The Dirichlet form decreases when a function is truncated to an interval. Truncating a harmonic
extension to an interval containing the boundary data preserves both its boundary data and its
harmonicity.
-/

open LatticeProb.Percolation Rigidity.External
open scoped Classical NNReal

namespace Rigidity.Percolation

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d}

/-- A function of Lipschitz constant one does not increase the Dirichlet energy. -/
private theorem cubeForm_comp_self_le (u : CubeFun ω U) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) :
    cubeForm ω U (f ∘ u) (f ∘ u) ≤ cubeForm ω U u u := by
  rw [cubeForm_apply, cubeForm_apply]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  simp only [cubeFormTerm, Function.comp_apply]
  split_ifs
  · rw [← sq, ← sq]
    apply sq_le_sq.mpr
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul (u x) (u y)
  · exact le_rfl

/-- A harmonic extension can be chosen in any closed interval containing the boundary data. -/
theorem exists_cubeHarmonic_eq_on_boundary_bounded (g : CubeFun ω U)
    {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x : ↥(crossingClusterVertices ω U), ¬ U.IsLatticeInterior x.1 → g x ∈ Set.Icc a b) :
    ∃ v ∈ cubeHarmonic ω U, v - g ∈ cubeZeroBoundary ω U ∧ ∀ x, v x ∈ Set.Icc a b := by
  obtain ⟨u, hu, hub⟩ := exists_cubeHarmonic_eq_on_boundary g
  let f : ℝ → ℝ := fun t => max a (min t b)
  let v : CubeFun ω U := f ∘ u
  have hf : LipschitzWith 1 f := (LipschitzWith.id.min_const b).const_max a
  have hvb : v - g ∈ cubeZeroBoundary ω U := by
    intro x hx
    have hux : u x = g x := sub_eq_zero.mp (hub x hx)
    change f (u x) - g x = 0
    rw [hux, show f (g x) = g x by dsimp [f]; rw [min_eq_left (hg x hx).2, max_eq_right (hg x hx).1]]
    exact sub_self _
  have hdiff : v - u ∈ cubeZeroBoundary ω U := by
    have h := (cubeZeroBoundary ω U).sub_mem hvb hub
    rwa [sub_sub_sub_cancel_right] at h
  have hpair := cubeForm_eq_zero_of_mem hdiff hu
  have henergy := cubeForm_comp_self_le u hf
  change cubeForm ω U v v ≤ cubeForm ω U u u at henergy
  have hnonneg := cubeForm_self_nonneg (v - u)
  have hdiffEnergy : cubeForm ω U (v - u) (v - u) = 0 := by
    rw [LinearMap.map_sub₂] at hpair
    rw [LinearMap.map_sub₂, map_sub, map_sub, cubeForm_symm u v] at hnonneg ⊢
    linarith only [hpair, henergy, hnonneg]
  refine ⟨v, mem_cubeHarmonic_of_orthogonal fun w hw => ?_, hvb, fun x => ?_⟩
  · have h := cubeForm_eq_zero_of_self hdiffEnergy w
    rw [LinearMap.map_sub₂, cubeForm_symm v w, cubeForm_symm u w,
      cubeForm_eq_zero_of_mem hw hu, sub_zero] at h
    exact h
  · exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- A harmonic extension minimizes the Dirichlet energy among functions with the same trace. -/
theorem cubeForm_self_le_of_eq_on_boundary {u g : CubeFun ω U}
    (hu : u ∈ cubeHarmonic ω U) (hub : u - g ∈ cubeZeroBoundary ω U) :
    cubeForm ω U u u ≤ cubeForm ω U g g := by
  have hpair := cubeForm_eq_zero_of_mem hub hu
  rw [LinearMap.map_sub₂] at hpair
  have hnonneg := cubeForm_self_nonneg (u - g)
  rw [LinearMap.map_sub₂, map_sub, map_sub, cubeForm_symm u g] at hnonneg
  linarith only [hpair, hnonneg]

end Rigidity.Percolation