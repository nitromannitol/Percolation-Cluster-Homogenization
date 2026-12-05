import PercolationClusterHomogenization.Proofs.Conductance.FlatnessMuEnv
import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingLocalEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralFlatnessNuExpect

/-!
# Measurability of the coarsened minimizers of `mu` with conductances

The weighted version of the measurability block of `Proofs/Cluster/GeneralFlatnessMu.lean` and of
`measurable_cubeMuMinimizer_edge` of `GeneralOneVarEst.lean`. The difference of the coarsened
minimizer `[u(·, V, q)]_𝒫` of the weighted `μ` across an edge is the pairing with the field
supported on that edge, hence by polarization (`cubeFieldPairing_eq_envCubeMuGen`) a combination of
`1{partition event, V resolved} μ_{g,p}(V)` (`measurable_envCubeMuGen_indicator`); this is
`measurable_envCubeMuMinimizer_edge`. The energy and the quantity of Lemma 5.5 are finite
combinations of these differences, for every measure on the environments. The unit helpers
`aemeasurable_latticeEdgePairing_of_edge`, `aemeasurable_sum_gradNormSq_of_edge` are used as they
are.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Measurability of the coarsened minimizers of `μ` across an edge, with conductances.** For `x`
and `x + eᵢ` in `V`, the difference `[u(·, V, q)]_𝒫(x + eᵢ) - [u(·, V, q)]_𝒫(x)` is a measurable
function of the environment: the pairing of `u(·, V, q)` with the field supported on the edge, by
polarization through `envCubeMuGen` on the event that the partition exists and resolves `V`. -/
theorem measurable_envCubeMuMinimizer_edge (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ)
    {x : Vertex d} {i : Fin d} (hx : x ∈ V.toIntegerCube.vertices)
    (hxi : x + LatticeProb.unit i ∈ V.toIntegerCube.vertices) :
    Measurable fun a : Environment d lam =>
      cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
        cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x) := by
  set g : Vertex d → Fin d → ℝ := fun y k => if y = x ∧ k = i then 1 else 0 with hg
  set g' : Vertex d → Fin d → ℝ := fun _ => q with hg'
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
      cubeFieldPairing (openEdges a) V g (envCubeMuMinimizer a V q) =
      -V.latticeVolume *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V (g + g') 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g' 0 else 0)) := by
    intro a
    by_cases hω : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
    · rw [if_pos hω, if_pos hω, if_pos hω]
      obtain ⟨hu, hfv⟩ := envCubeMuMinimizer_spec hd hω.1 hω.2 q
      exact cubeFieldPairing_eq_envCubeMuGen hd hω.1 hω.2 hu
        (fun w hw => by
          rw [hfv w hw, cubeCoarsePairing_eq_cubeFieldPairing_const, cubeFluxPairing_zero_slope,
            envFlux_zero_slope]) g
    · rw [if_neg hω, if_neg hω, if_neg hω]
      have h0 : envCubeMuMinimizer a V q = 0 := by
        rw [envCubeMuMinimizer, dif_neg fun h => hω ⟨h.2.1, h.2.2⟩]
      rw [h0, map_zero]
      ring
  have hfun : (fun a : Environment d lam =>
      cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) (x + LatticeProb.unit i)) -
        cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x)) =
      fun a => -V.latticeVolume *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V (g + g') 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g 0 else 0) -
          (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
            then envCubeMuGen a V g' 0 else 0)) := by
    funext a
    rw [← hpair, hpol]
  rw [hfun]
  exact (((measurable_envCubeMuGen_indicator V (g + g') 0).sub
    (measurable_envCubeMuGen_indicator V g 0)).sub
      (measurable_envCubeMuGen_indicator V g' 0)).const_mul _

section Expectation

variable {μ : Measure (Environment d lam)}

theorem aemeasurable_cubeCoarseEnergy_envCubeMuMinimizer (hd : 0 < d) (V : TriadicCube d)
    (q : Fin d → ℝ) :
    AEMeasurable (fun a => cubeCoarseEnergy (openEdges a) V (envCubeMuMinimizer a V q)) μ := by
  unfold cubeCoarseEnergy
  exact (aemeasurable_sum_gradNormSq_of_edge
    (F := fun a x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
      (partitionAnchor (openEdges a) x)) _
    fun x hx i hxi => (measurable_envCubeMuMinimizer_edge hd V q hx hxi).aemeasurable).const_mul _

theorem aemeasurable_envCubeMuRestrictError (hd : 0 < d) {U : TriadicCube d} {k : ℕ}
    (hk : k ≤ U.scale) (q : Fin d → ℝ) :
    AEMeasurable (fun a => envCubeMuRestrictError a U k q) μ := by
  unfold envCubeMuRestrictError cubeRestrictError
  refine (Finset.aemeasurable_fun_sum _ fun V hV =>
    Finset.aemeasurable_fun_sum _ fun i _ => ?_).const_mul _
  have hVU := TriadicCube.subset_of_mem_subcubesAt hk hV
  have hsub : ∀ x ∈ V.toIntegerCube.vertices, x ∈ U.toIntegerCube.vertices := fun x hx =>
    (TriadicCube.mem_toIntegerCube_vertices U x).2
      (hVU ((TriadicCube.mem_toIntegerCube_vertices V x).1 hx))
  have h1 := aemeasurable_latticeEdgePairing_of_edge (μ := μ)
    (F := fun a x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
      (partitionAnchor (openEdges a) x))
    V.toIntegerCube.vertices (fun _ => Pi.single i 1)
    fun x hx j hxj =>
      (measurable_envCubeMuMinimizer_edge hd U q (hsub x hx) (hsub _ hxj)).aemeasurable
  have h2 : AEMeasurable (fun a => latticeEdgePairing V.toIntegerCube.vertices
      (fun _ => Pi.single i 1) (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
        (partitionAnchor (openEdges a) x))) μ :=
    aemeasurable_latticeEdgePairing_of_edge (μ := μ)
      (F := fun a x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
        (partitionAnchor (openEdges a) x)) _ _
      fun x hx j hxj => (measurable_envCubeMuMinimizer_edge hd V q hx hxj).aemeasurable
  simp only [cubeCoarsePairing_eq_latticeEdgePairing]
  exact ((h1.sub h2).div_const _).pow_const 2

end Expectation

end Rigidity.Conductance
