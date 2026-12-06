import PercolationClusterHomogenization.Proofs.Conductance.FlatnessNuEnv
import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingLocalEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFlatnessNuExpect

/-!
# Measurability of the coarsened maximizers of `nu` with conductances

The weighted version of the measurability block of `Proofs/Cluster/GeneralFlatnessNuExpect.lean`.
The difference of the coarsened maximizer `[v(·, V, ξ)]_𝒫` of the weighted `ν` across an edge of the
cube is the pairing with the field supported on that edge, hence by polarization
(`cubeFieldPairing_eq_envCubeMuGen`) a combination of the measurable quantities
`1{partition event, V resolved} μ_{g,p}(V)` (`measurable_envCubeMuGen_indicator`); this is
`measurable_envCubeNuSolution_edge`. The energy, the quantity of display (5.12) and the spatial
averages of the coarsened gradient are finite combinations of these differences
(`aemeasurable_cubeCoarseEnergy_envCubeNuSolution`, `aemeasurable_envCubeNuRestrictError`,
`aemeasurable_envCubeNuGradAvg`), for every measure on the environments. The unit helper lemmas
`aemeasurable_latticeEdgePairing_of_edge` and `aemeasurable_sum_gradNormSq_of_edge` are used as
they are.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Measurability of the coarsened maximizers of `ν` across an edge, with conductances.** For `x`
and `x + eᵢ` in `V`, the difference `[v(·, V, ξ)]_𝒫(x + eᵢ) - [v(·, V, ξ)]_𝒫(x)` is a measurable
function of the environment. -/
theorem measurable_envCubeNuSolution_edge (hd : 0 < d) (V : TriadicCube d) (ξ : Fin d → ℝ)
    {x : Vertex d} {i : Fin d} (hx : x ∈ V.toIntegerCube.vertices)
    (hxi : x + LatticeProb.unit i ∈ V.toIntegerCube.vertices) :
    Measurable fun a : Environment d lam =>
      cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
          (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
        cubeExtend (openEdges a) V (envCubeNuSolution a V ξ) (partitionAnchor (openEdges a) x) := by
  set g : Vertex d → Fin d → ℝ := fun y k => if y = x ∧ k = i then 1 else 0 with hg
  have hpair : ∀ (a : Environment d lam) (u : CubeFun (openEdges a) V),
      cubeFieldPairing (openEdges a) V g u =
        cubeExtend (openEdges a) V u (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
          cubeExtend (openEdges a) V u (partitionAnchor (openEdges a) x) := by
    intro a u
    rw [cubeFieldPairing_apply, Finset.sum_eq_single_of_mem x hx,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hg, hxi]
    all_goals intro b _ hb; simp [hg, hb]
  have hpol : ∀ a : Environment d lam,
      cubeFieldPairing (openEdges a) V g (envCubeNuSolution a V ξ) =
      -V.latticeVolume *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V (g + 0) ξ else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V 0 ξ else 0)) := by
    intro a
    by_cases hω : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
    · rw [if_pos hω, if_pos hω, if_pos hω, envCubeNuSolution_eq hω.1 hω.2]
      obtain ⟨hv, hfv⟩ := envCubeNuMaximizer_spec a V ξ
      exact cubeFieldPairing_eq_envCubeMuGen hd hω.1 hω.2 hv
        (fun w hw => by rw [hfv w hw, cubeFieldPairing_zero_field, zero_add]) g
    · rw [if_neg hω, if_neg hω, if_neg hω]
      have h0 : envCubeNuSolution a V ξ = 0 := by rw [envCubeNuSolution, if_neg hω]
      rw [h0, map_zero]
      ring
  have hfun : (fun a : Environment d lam =>
      cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
          (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
        cubeExtend (openEdges a) V (envCubeNuSolution a V ξ) (partitionAnchor (openEdges a) x)) =
      fun a => -V.latticeVolume *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V (g + 0) ξ else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V 0 ξ else 0)) := by
    funext a
    rw [← hpair, hpol]
  rw [hfun]
  exact (((measurable_envCubeMuGen_indicator V (g + 0) ξ).sub
    (measurable_envCubeMuGen_indicator V g 0)).sub
      (measurable_envCubeMuGen_indicator V 0 ξ)).const_mul _

variable {μ : Measure (Environment d lam)}

/-- The coarse energy of the solution of `ν` is almost everywhere measurable. -/
theorem aemeasurable_cubeCoarseEnergy_envCubeNuSolution (hd : 0 < d) (V : TriadicCube d)
    (ξ : Fin d → ℝ) :
    AEMeasurable (fun a => cubeCoarseEnergy (openEdges a) V (envCubeNuSolution a V ξ)) μ := by
  unfold cubeCoarseEnergy
  exact (aemeasurable_sum_gradNormSq_of_edge
    (F := fun a x => cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
      (partitionAnchor (openEdges a) x)) _
    fun x hx i hxi => (measurable_envCubeNuSolution_edge hd V ξ hx hxi).aemeasurable).const_mul _

/-- The coarse pairing of the solution of `ν` is almost everywhere measurable. -/
theorem aemeasurable_cubeCoarsePairing_envCubeNuSolution (hd : 0 < d) (V : TriadicCube d)
    (ξ q : Fin d → ℝ) :
    AEMeasurable (fun a => cubeCoarsePairing (openEdges a) V q (envCubeNuSolution a V ξ)) μ := by
  simp only [cubeCoarsePairing_eq_latticeEdgePairing]
  exact aemeasurable_latticeEdgePairing_of_edge
    (F := fun a x => cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
      (partitionAnchor (openEdges a) x)) _ _
    fun x hx i hxi => (measurable_envCubeNuSolution_edge hd V ξ hx hxi).aemeasurable

/-- The gradient average of the solution of `ν` is almost everywhere measurable. -/
theorem aemeasurable_envCubeNuGradAvg (hd : 0 < d) (V : TriadicCube d) (ξ : Fin d → ℝ)
    (j : Fin d) : AEMeasurable (fun a => envCubeNuGradAvg a V ξ j) μ := by
  unfold envCubeNuGradAvg
  exact (aemeasurable_cubeCoarsePairing_envCubeNuSolution hd V ξ (Pi.single j 1)).div_const _

/-- The restriction error of the solution of `ν` is almost everywhere measurable. -/
theorem aemeasurable_envCubeNuRestrictError (hd : 0 < d) {U : TriadicCube d} {k : ℕ}
    (hk : k ≤ U.scale) (ξ : Fin d → ℝ) :
    AEMeasurable (fun a => envCubeNuRestrictError a U k ξ) μ := by
  unfold envCubeNuRestrictError cubeRestrictError
  refine (Finset.aemeasurable_fun_sum _ fun V hV =>
    Finset.aemeasurable_fun_sum _ fun i _ => ?_).const_mul _
  have hVU := TriadicCube.subset_of_mem_subcubesAt hk hV
  have hsub : ∀ x ∈ V.toIntegerCube.vertices, x ∈ U.toIntegerCube.vertices := fun x hx =>
    (TriadicCube.mem_toIntegerCube_vertices U x).2
      (hVU ((TriadicCube.mem_toIntegerCube_vertices V x).1 hx))
  have h1 := aemeasurable_latticeEdgePairing_of_edge (μ := μ)
    (F := fun a x => cubeExtend (openEdges a) U (envCubeNuSolution a U ξ)
      (partitionAnchor (openEdges a) x))
    V.toIntegerCube.vertices (fun _ => Pi.single i 1)
    fun x hx j hxj =>
      (measurable_envCubeNuSolution_edge hd U ξ (hsub x hx) (hsub _ hxj)).aemeasurable
  exact ((h1.sub (aemeasurable_cubeCoarsePairing_envCubeNuSolution hd V ξ
    (Pi.single i 1))).div_const _).pow_const 2

end Rigidity.Conductance
