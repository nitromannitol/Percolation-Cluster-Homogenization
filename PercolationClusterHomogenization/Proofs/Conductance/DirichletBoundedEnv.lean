import PercolationClusterHomogenization.Proofs.Conductance.CubeNuDirichlet

/-!
# Bounded solutions to the weighted cluster Dirichlet problem

The weighted version of `ClusterDirichletBounds`: truncating a function to an interval does not
increase the weighted Dirichlet energy, so a harmonic extension of boundary data lying in a closed
interval can be chosen in that interval. A harmonic extension minimizes the weighted energy among
the functions with the same trace.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1} {a : Environment d lam} {U : TriadicCube d}

/-- A function of Lipschitz constant one does not increase the weighted Dirichlet energy. -/
theorem envForm_comp_self_le (u : CubeFun (openEdges a) U) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) :
    envForm a (crossingClusterVertices (openEdges a) U) (f ∘ u) (f ∘ u) ≤
      envForm a (crossingClusterVertices (openEdges a) U) u u := by
  rw [envForm_apply, envForm_apply]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hc := (edgeConductance_mem_Icc a x.1 y.1).1
  have h : (f (u x) - f (u y)) ^ 2 ≤ (u x - u y) ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul (u x) (u y)
  simp only [Function.comp_apply]
  calc (f (u x) - f (u y)) * edgeConductance a x.1 y.1 * (f (u x) - f (u y))
      = edgeConductance a x.1 y.1 * (f (u x) - f (u y)) ^ 2 := by ring
    _ ≤ edgeConductance a x.1 y.1 * (u x - u y) ^ 2 := mul_le_mul_of_nonneg_left h hc
    _ = _ := by ring

/-- A harmonic extension minimizes the weighted Dirichlet energy among functions with the same
trace. -/
theorem envForm_self_le_of_eq_on_boundary {u g : CubeFun (openEdges a) U}
    (hu : u ∈ envCubeHarmonic a U) (hub : u - g ∈ envCubeZeroBoundary a U) :
    envForm a (crossingClusterVertices (openEdges a) U) u u ≤
      envForm a (crossingClusterVertices (openEdges a) U) g g := by
  have hpair := envForm_eq_zero_of_mem_envCubeZeroBoundary hub hu
  rw [LinearMap.map_sub₂] at hpair
  have hnonneg := envForm_self_nonneg a (crossingClusterVertices (openEdges a) U) (u - g)
  rw [LinearMap.map_sub₂, map_sub, map_sub,
    envForm_symm a (crossingClusterVertices (openEdges a) U) u g] at hnonneg
  linarith only [hpair, hnonneg]

/-- A weighted harmonic extension can be chosen in any closed interval containing the boundary
data. -/
theorem exists_envCubeHarmonic_eq_on_boundary_bounded (g : CubeFun (openEdges a) U)
    {r s : ℝ} (hrs : r ≤ s)
    (hg : ∀ x : ↥(crossingClusterVertices (openEdges a) U), ¬ U.IsLatticeInterior x.1 →
      g x ∈ Set.Icc r s) :
    ∃ v ∈ envCubeHarmonic a U, v - g ∈ envCubeZeroBoundary a U ∧ ∀ x, v x ∈ Set.Icc r s := by
  obtain ⟨u, hu, hub⟩ := exists_envCubeHarmonic_eq_on_boundary g
  let f : ℝ → ℝ := fun t => max r (min t s)
  let v : CubeFun (openEdges a) U := f ∘ u
  have hf : LipschitzWith 1 f := (LipschitzWith.id.min_const s).const_max r
  have hvb : v - g ∈ envCubeZeroBoundary a U := by
    intro x hx
    have hux : u x = g x := sub_eq_zero.mp (hub x hx)
    change f (u x) - g x = 0
    rw [hux, show f (g x) = g x by
      dsimp [f]; rw [min_eq_left (hg x hx).2, max_eq_right (hg x hx).1]]
    exact sub_self _
  have hdiff : v - u ∈ envCubeZeroBoundary a U := by
    have h := (envCubeZeroBoundary a U).sub_mem hvb hub
    rwa [sub_sub_sub_cancel_right] at h
  have hpair := envForm_eq_zero_of_mem_envCubeZeroBoundary hdiff hu
  have henergy := envForm_comp_self_le (a := a) u hf
  change envForm a (crossingClusterVertices (openEdges a) U) v v ≤
    envForm a (crossingClusterVertices (openEdges a) U) u u at henergy
  have hnonneg := envForm_self_nonneg a (crossingClusterVertices (openEdges a) U) (v - u)
  have hdiffEnergy : envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u) = 0 := by
    rw [LinearMap.map_sub₂] at hpair
    rw [LinearMap.map_sub₂, map_sub, map_sub,
      envForm_symm a (crossingClusterVertices (openEdges a) U) u v] at hnonneg ⊢
    linarith only [hpair, henergy, hnonneg]
  refine ⟨v, mem_envCubeHarmonic_of_orthogonal fun w hw => ?_, hvb, fun x => ?_⟩
  · have h := envForm_eq_zero_of_self hdiffEnergy w
    rw [LinearMap.map_sub₂, envForm_symm a (crossingClusterVertices (openEdges a) U) v w,
      envForm_symm a (crossingClusterVertices (openEdges a) U) u w,
      envForm_eq_zero_of_mem_envCubeZeroBoundary hw hu, sub_zero] at h
    exact h
  · exact ⟨le_max_left _ _, max_le hrs (min_le_right _ _)⟩

end Rigidity.Conductance
