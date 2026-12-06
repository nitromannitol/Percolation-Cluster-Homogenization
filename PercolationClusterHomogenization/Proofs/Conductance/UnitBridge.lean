import PercolationClusterHomogenization.Proofs.Conductance.CubeTools
import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterMeyersBridge

/-!
# Unit conductances

At `λ = 1` the conductances take the values `{0} ∪ [1, 1] = {0, 1}`, an environment is determined by
its occupied edges (`unitEnvironmentEquiv`), and the law of one unit conductance is
`unitLaw p = p δ₁ + (1 − p) δ₀`, whose product law has the occupied edges distributed as
`latticeBondLaw d p`. The weighted objects are then the unit objects of the library: the coefficient
is the indicator of the open edges, the Dirichlet form is `finiteClusterForm`, the operator is
`−finiteClusterLaplacianAt`, `A_*(U)` is `partitionClosureHarmonic`, and the cube formulas are
`cubeHarmonic`, `cubeMu` and `cubeNu`.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ}

/-- The law of one unit conductance, `P₀ = 𝔭 δ₁ + (1 − 𝔭) δ₀`. -/
noncomputable def unitLaw (p : unitInterval) : ProbabilityMeasure ℝ :=
  ⟨bernoulliMeasure (1 : ℝ) 0 p, inferInstance⟩

/-- The unit law is carried by the conductance values for `λ = 1`. -/
theorem unitLaw_carried (p : unitInterval) :
    ((unitLaw p : ProbabilityMeasure ℝ) : Measure ℝ) (conductanceValues 1)ᶜ = 0 := by
  show bernoulliMeasure (1 : ℝ) 0 p (conductanceValues 1)ᶜ = 0
  exact bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_conductanceValues 1).compl
    (fun h => h (Or.inr ⟨le_rfl, le_rfl⟩)) (fun h => h (Or.inl rfl))

/-- The occupation probability of the unit law is `p`. -/
theorem openProbability_unitLaw (p : unitInterval) : openProbability (unitLaw p) = p := by
  apply Subtype.ext
  show (((bernoulliMeasure (1 : ℝ) 0 p {x : ℝ | x ≠ 0}).toNNReal : NNReal) : ℝ) = (p : ℝ)
  rw [bernoulliMeasure_apply_of_mem_of_notMem (s := {x : ℝ | x ≠ 0}) p
    (measurableSet_singleton (0 : ℝ)).compl (by norm_num) (by simp), ENNReal.toNNReal_coe]
  rfl

/-- The open edges of the unit environment are Bernoulli of parameter `p`. -/
theorem environmentLaw_unitLaw_map_openEdges (p : unitInterval) :
    (environmentLaw d 1 (unitLaw p) (unitLaw_carried p)).map openEdges = latticeBondLaw d p := by
  rw [environmentLaw_map_openEdges (unitLaw_carried p), openProbability_unitLaw]

open scoped Classical in
/-- For `λ = 1` the edge conductance is the indicator of adjacency in the open graph. -/
theorem edgeConductance_one (a : Environment d 1) (x y : Vertex d) :
    edgeConductance a x y = if (openGraph (openEdges a)).Adj x y then 1 else 0 := by
  by_cases ho : (openGraph (openEdges a)).Adj x y
  · rw [if_pos ho]
    obtain ⟨hadj, hopen⟩ := ho
    unfold edgeConductance
    rw [dif_pos hadj]
    have h := mem_Icc_of_mem_conductanceValues_of_pos (a (bondOfAdjacent hadj)).2
      (of_decide_eq_true hopen)
    exact le_antisymm h.2 h.1
  · rw [if_neg ho, edgeConductance_eq_ite_openGraph, if_neg ho]

/-- For `λ = 1` the weighted form is the unit form. -/
theorem envForm_one (a : Environment d 1) (S : Finset (Vertex d)) :
    envForm a S = finiteClusterForm (openEdges a) S := by
  classical
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [envForm_apply, finiteClusterForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [edgeConductance_one]
  split_ifs <;> ring

/-- For `λ = 1` the weighted operator is minus the unit Laplacian. -/
theorem envOperatorAt_one (a : Environment d 1) (S : Finset (Vertex d)) (x : ↥S) :
    envOperatorAt a S x = -finiteClusterLaplacianAt (openEdges a) S x := by
  classical
  refine LinearMap.ext fun u => ?_
  rw [envOperatorAt_apply, LinearMap.neg_apply,
    Rigidity.Proofs.Cluster.finiteClusterLaplacianAt_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [edgeConductance_one]
  split_ifs <;> ring

/-- For `λ = 1` the weighted harmonic space is the unit one. -/
theorem envHarmonic_one (a : Environment d 1) (U : Finset (Vertex d)) :
    envHarmonic a U = partitionClosureHarmonic (openEdges a) U := by
  classical
  unfold envHarmonic partitionClosureHarmonic finiteClusterHarmonicOn
  congr 1
  funext x
  refine iInf_congr_Prop ?_ fun _ => ?_
  · have hx : x.1 ∈ partitionClosure (openEdges a) U := (Finset.mem_filter.1 x.2).1
    simp only [latticeBoundary, Set.mem_setOf_eq, not_and, not_not]
    exact ⟨fun h => h hx, fun h _ => h⟩
  · rw [envOperatorAt_one, LinearMap.ker_neg]

/-- For `λ = 1` the weighted cube harmonic space is the unit one. -/
theorem envCubeHarmonic_one (a : Environment d 1) (U : TriadicCube d) :
    envCubeHarmonic a U = cubeHarmonic (openEdges a) U := by
  classical
  unfold envCubeHarmonic cubeHarmonic
  congr 1
  funext x
  congr 1
  funext _
  rw [envOperatorAt_one, LinearMap.ker_neg]
  congr 1

/-- At `λ = 1` the flux pairing on the crossing cluster is `cubeFluxPairing`. -/
theorem envFlux_crossingClusterVertices_one (a : Environment d 1) (U : TriadicCube d)
    (p : Fin d → ℝ) :
    envFlux a (crossingClusterVertices (openEdges a) U) p = cubeFluxPairing (openEdges a) U p := by
  classical
  refine LinearMap.ext fun v => ?_
  rw [envFlux_apply, cubeFluxPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [edgeConductance_one]
  split_ifs
  · have h : ∑ i, p i * ((x.1 i : ℝ) - y.1 i) = -∑ i, p i * ((y.1 i : ℝ) - x.1 i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    ring
  · ring

/-- For `λ = 1` the weighted `μ` of a cube is the unit `μ`. -/
theorem envCubeMu_one (a : Environment d 1) (U : TriadicCube d) (q : Fin d → ℝ) :
    envCubeMu a U q = cubeMu (openEdges a) U q := by
  unfold envCubeMu cubeMu
  rw [envCubeHarmonic_one, envForm_one, finiteClusterForm_crossingClusterVertices_eq_cubeForm]

/-- For `λ = 1` the weighted `ν` of a cube is the unit `ν`. -/
theorem envCubeNu_one (a : Environment d 1) (U : TriadicCube d) (p : Fin d → ℝ) :
    envCubeNu a U p = cubeNu (openEdges a) U p := by
  unfold envCubeNu cubeNu
  rw [envCubeHarmonic_one, envForm_one, finiteClusterForm_crossingClusterVertices_eq_cubeForm,
    envFlux_crossingClusterVertices_one]
  congr 1
  funext v
  ring

/-- At `λ = 1` an environment is determined by its occupied edges: `Ω = {0, 1}^{𝔹_d}` is the
space of bond configurations, with `openEdges` as the measurable equivalence. -/
noncomputable def unitEnvironmentEquiv (d : ℕ) : Environment d 1 ≃ᵐ Configuration d where
  toFun := openEdges
  invFun ω e := if ω e then ⟨1, Or.inr ⟨le_rfl, le_rfl⟩⟩ else ⟨0, Or.inl rfl⟩
  left_inv a := by
    funext e
    apply Subtype.ext
    dsimp only
    by_cases h : 0 < (a e : ℝ)
    · have ho : openEdges a e = true := decide_eq_true h
      rw [if_pos ho]
      have hv := mem_Icc_of_mem_conductanceValues_of_pos (a e).2 h
      exact (le_antisymm hv.2 hv.1).symm
    · have ho : ¬ openEdges a e = true := fun hc => h (of_decide_eq_true hc)
      rw [if_neg ho]
      exact (eq_zero_of_mem_conductanceValues_of_not_pos (a e).2 h).symm
  right_inv ω := by
    funext e
    cases h : ω e <;> simp [openEdges, h]
  measurable_toFun := measurable_openEdges
  measurable_invFun := measurable_pi_lambda _ fun e =>
    (measurable_of_countable (fun b : Bool => if b then
      (⟨1, Or.inr ⟨le_rfl, le_rfl⟩⟩ : ↥(conductanceValues 1)) else ⟨0, Or.inl rfl⟩)).comp
      (measurable_pi_apply e)

/-- The equivalence of unit environments with configurations is `openEdges`. -/
theorem unitEnvironmentEquiv_apply (a : Environment d 1) :
    unitEnvironmentEquiv d a = openEdges a :=
  rfl

/-- The unit law satisfies the source assumptions above the critical point. -/
theorem sourceAssumptions_unitLaw [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) : SourceAssumptions d 1 (unitLaw p) :=
  ⟨hd, unitLaw_carried p, by rw [openProbability_unitLaw]; exact hpc⟩

end Rigidity.Conductance
