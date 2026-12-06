import PercolationClusterHomogenization.Proofs.Conductance.Quantities

/-!
# The weighted cube formulas on triadic cubes and the resolved-cube equalities

The tools on a triadic cube `U`: functions on the crossing cluster of `U` harmonic for `−∇·a∇` at
its vertices in the lattice interior of `U` (`envCubeHarmonic`; AD18.tex:440 for `U = □_m`), and the
cube formulas `envCubeMu`, `envCubeNu` with the volume `|U| = 3^{dn}`. On the partition event and a
resolved cube, `cl_𝒫(U) = U` and `C_*(U)` is the crossing cluster of `U`, so the quantities of
Definition 4.1 are the cube formulas (`envMu_eq_envCubeMu`, `envNu_eq_envCubeNu`); the function
spaces live on equal finite carriers, compared through the values of the functions.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The space of functions on the crossing cluster of a triadic cube harmonic for `−∇·a∇` at its
vertices in the lattice interior of the cube (AD18.tex:440 for `U = □_m`; the convention of
`cubeHarmonic`). -/
noncomputable def envCubeHarmonic (a : Environment d lam) (U : TriadicCube d) :
    Submodule ℝ (CubeFun (openEdges a) U) :=
  ⨅ (x : ↥(crossingClusterVertices (openEdges a) U)) (_ : U.IsLatticeInterior x.1),
    LinearMap.ker (envOperatorAt a (crossingClusterVertices (openEdges a) U) x)

/-- The cube formula for `μ` (equal to `envMu` on resolved cubes, `envMu_eq_envCubeMu`). -/
noncomputable def envCubeMu (a : Environment d lam) (U : TriadicCube d) (q : Fin d → ℝ) : ℝ :=
  ⨅ u : envCubeHarmonic a U,
    (envForm a (crossingClusterVertices (openEdges a) U) u u / 2 -
      cubeCoarsePairing (openEdges a) U q u) / U.latticeVolume

/-- The cube formula for `ν` (equal to `envNu` on resolved cubes, `envNu_eq_envCubeNu`). -/
noncomputable def envCubeNu (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) : ℝ :=
  ⨆ v : envCubeHarmonic a U,
    (-(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
      envFlux a (crossingClusterVertices (openEdges a) U) p v) / U.latticeVolume

/-- Two minimization problems of the form of `μ` on equal carriers, with the same test points,
pairings taking the same values on functions with the same values, and the same volume, have the
same value. -/
theorem iInf_envObjective_congr (a : Environment d lam) {S₁ S₂ : Finset (Vertex d)}
    (h : S₁ = S₂) {T₁ T₂ : Set (Vertex d)} (hT : ∀ x ∈ S₁, x ∈ T₁ ↔ x ∈ T₂)
    (ℓ₁ : Module.Dual ℝ (FiniteClusterFun S₁)) (ℓ₂ : Module.Dual ℝ (FiniteClusterFun S₂))
    (hℓ : ∀ (u₁ : FiniteClusterFun S₁) (u₂ : FiniteClusterFun S₂),
      (∀ x (h₁ : x ∈ S₁) (h₂ : x ∈ S₂), u₁ ⟨x, h₁⟩ = u₂ ⟨x, h₂⟩) → ℓ₁ u₁ = ℓ₂ u₂)
    (c : ℝ) :
    (⨅ u : ↥(⨅ (x : ↥S₁) (_ : x.1 ∈ T₁), LinearMap.ker (envOperatorAt a S₁ x)),
        (envForm a S₁ u u / 2 - ℓ₁ u) / c) =
      ⨅ u : ↥(⨅ (x : ↥S₂) (_ : x.1 ∈ T₂), LinearMap.ker (envOperatorAt a S₂ x)),
        (envForm a S₂ u u / 2 - ℓ₂ u) / c := by
  subst h
  have hℓ' : ℓ₁ = ℓ₂ := LinearMap.ext fun u => hℓ u u fun _ _ _ => rfl
  subst hℓ'
  have hA : (⨅ (x : ↥S₁) (_ : x.1 ∈ T₁), LinearMap.ker (envOperatorAt a S₁ x)) =
      ⨅ (x : ↥S₁) (_ : x.1 ∈ T₂), LinearMap.ker (envOperatorAt a S₁ x) := by
    congr 1
    funext x
    exact iInf_congr_Prop (hT x.1 x.2) fun _ => rfl
  rw [hA]

/-- Two maximization problems of the form of `ν` on equal carriers, with the same test points and
the same volume, have the same value. -/
theorem iSup_envObjective_congr (a : Environment d lam) {S₁ S₂ : Finset (Vertex d)}
    (h : S₁ = S₂) {T₁ T₂ : Set (Vertex d)} (hT : ∀ x ∈ S₁, x ∈ T₁ ↔ x ∈ T₂) (p : Fin d → ℝ)
    (c : ℝ) :
    (⨆ v : ↥(⨅ (x : ↥S₁) (_ : x.1 ∈ T₁), LinearMap.ker (envOperatorAt a S₁ x)),
        (-(envForm a S₁ v v / 2) + envFlux a S₁ p v) / c) =
      ⨆ v : ↥(⨅ (x : ↥S₂) (_ : x.1 ∈ T₂), LinearMap.ker (envOperatorAt a S₂ x)),
        (-(envForm a S₂ v v / 2) + envFlux a S₂ p v) / c := by
  subst h
  have hA : (⨅ (x : ↥S₁) (_ : x.1 ∈ T₁), LinearMap.ker (envOperatorAt a S₁ x)) =
      ⨅ (x : ↥S₁) (_ : x.1 ∈ T₂), LinearMap.ker (envOperatorAt a S₁ x) := by
    congr 1
    funext x
    exact iInf_congr_Prop (hT x.1 x.2) fun _ => rfl
  rw [hA]

/-- On a resolved cube the cluster of the cube vertices is the crossing cluster. -/
theorem envCluster_eq_crossingClusterVertices (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) :
    envCluster a U.toIntegerCube.vertices = crossingClusterVertices (openEdges a) U := by
  classical
  have hcl := partitionClosure_eq_of_resolved hP hU
  have hset := setCluster_eq_crossingCluster hd hP hU
  ext x
  rw [mem_crossingClusterVertices]
  constructor
  · intro hx
    have h := (Finset.mem_filter.1 hx).2
    rw [hset] at h
    exact h
  · intro hx
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · have h : x ∈ (↑(partitionClosure (openEdges a) U.toIntegerCube.vertices) :
          Set (Vertex d)) := by
        rw [hcl]
        exact U.crossingCluster_subset _ hx
      exact Finset.mem_coe.1 h
    · rw [hset]
      exact hx

/-- On the partition event, the closure of a resolved cube is the cube. -/
theorem partitionClosure_toIntegerCube_vertices_eq {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) :
    partitionClosure (openEdges a) U.toIntegerCube.vertices = U.toIntegerCube.vertices := by
  apply Finset.coe_injective
  rw [partitionClosure_eq_of_resolved hP hU]
  ext x
  rw [Finset.mem_coe, U.mem_toIntegerCube_vertices]

/-- On the partition event and a resolved cube, the test points of `A_*(U)` in `C_*(U)` are the
vertices of the crossing cluster in the lattice interior of `U`. -/
theorem not_mem_latticeBoundary_iff_isLatticeInterior {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {x : Vertex d}
    (hx : x ∈ envCluster a U.toIntegerCube.vertices) :
    x ∉ latticeBoundary (envClosure a U.toIntegerCube.vertices) ↔ U.IsLatticeInterior x := by
  classical
  have hclF := partitionClosure_toIntegerCube_vertices_eq hP hU
  have hxcl : x ∈ partitionClosure (openEdges a) U.toIntegerCube.vertices :=
    (Finset.mem_filter.1 hx).1
  simp only [envClosure, hclF, latticeBoundary, Set.mem_setOf_eq, not_and, not_not,
    TriadicCube.IsLatticeInterior]
  rw [hclF] at hxcl
  constructor
  · intro h y hy
    exact (U.mem_toIntegerCube_vertices y).1 (h hxcl y hy)
  · intro h _ y hy
    exact (U.mem_toIntegerCube_vertices y).2 (h y hy)

/-- On a resolved cube `μ` of the cube vertices is the cube formula for `μ`. -/
theorem envMu_eq_envCubeMu (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    envMu a U.toIntegerCube.vertices q = envCubeMu a U q := by
  classical
  have hS := envCluster_eq_crossingClusterVertices hd hP hU
  have hclF := partitionClosure_toIntegerCube_vertices_eq hP hU
  have hc : ((envClosure a U.toIntegerCube.vertices).card : ℝ) = U.latticeVolume := by
    rw [envClosure, hclF, TriadicCube.card_toIntegerCube_vertices]
  unfold envMu envMuObjective envCubeMu envHarmonic envCubeHarmonic
  rw [hc]
  refine iInf_envObjective_congr a hS
    (T₁ := {x | x ∉ latticeBoundary (envClosure a U.toIntegerCube.vertices)})
    (T₂ := {x | U.IsLatticeInterior x})
    (fun x hx => not_mem_latticeBoundary_iff_isLatticeInterior hP hU hx) _ _ ?_ _
  intro u₁ u₂ hu
  rw [partitionClosureMuPairing_apply, cubeCoarsePairing_eq_latticeEdgePairing, hclF]
  congr 1
  funext z
  simp only [partitionClosureCoarsen]
  by_cases hz : partitionAnchor (openEdges a) z ∈ crossingClusterVertices (openEdges a) U
  · have hz1 : partitionAnchor (openEdges a) z ∈ envCluster a U.toIntegerCube.vertices := by
      rw [hS]
      exact hz
    rw [finiteClusterEval_apply_of_mem u₁ hz1, cubeExtend_apply_of_mem u₂ hz]
    exact hu _ hz1 hz
  · have hz1 : partitionAnchor (openEdges a) z ∉ envCluster a U.toIntegerCube.vertices := by
      rw [hS]
      exact hz
    simp [finiteClusterEval, hz1, cubeExtend, hz]

/-- On a resolved cube `ν` of the cube vertices is the cube formula for `ν`. -/
theorem envNu_eq_envCubeNu (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) :
    envNu a U.toIntegerCube.vertices p = envCubeNu a U p := by
  have hS := envCluster_eq_crossingClusterVertices hd hP hU
  have hclF := partitionClosure_toIntegerCube_vertices_eq hP hU
  have hc : ((envClosure a U.toIntegerCube.vertices).card : ℝ) = U.latticeVolume := by
    rw [envClosure, hclF, TriadicCube.card_toIntegerCube_vertices]
  unfold envNu envNuObjective envCubeNu envHarmonic envCubeHarmonic
  rw [hc]
  exact iSup_envObjective_congr a hS
    (T₁ := {x | x ∉ latticeBoundary (envClosure a U.toIntegerCube.vertices)})
    (T₂ := {x | U.IsLatticeInterior x})
    (fun x hx => not_mem_latticeBoundary_iff_isLatticeInterior hP hU hx) p _

end Rigidity.Conductance
