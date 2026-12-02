import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedOptimizer
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocCompare

/-!
# Comparing the local and global variations on the agreement event

Equality of the clusters identifies their energy and harmonic spaces.
Agreement of the cells in the trim then identifies the local pairing
with the restricted global edge field.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

private theorem finiteClusterHarmonic_cast_iff {S T : Finset (Vertex d)} (h : S = T)
    (u : FiniteClusterFun S) :
    cast (congrArg FiniteClusterFun h) u ∈ finiteClusterHarmonic ω U T ↔
      u ∈ finiteClusterHarmonic ω U S := by
  subst T
  rfl

private theorem finiteClusterEval_crossingClusterVertices_apply_eq_cubeExtend
    (u : CubeFun ω U) (x : Vertex d) :
    finiteClusterEval (crossingClusterVertices ω U) x u = cubeExtend ω U u x := by
  change finiteClusterEval (crossingClusterVertices ω U) x u =
    if h : x ∈ crossingClusterVertices ω U then u ⟨x, h⟩ else 0
  by_cases hx : x ∈ crossingClusterVertices ω U
  · rw [finiteClusterEval_apply_of_mem u hx, dif_pos hx]
  · simp [finiteClusterEval, hx]

/-- On the common cluster, both coarsenings agree at vertices whose
local cell equals the global cell. -/
theorem localCubeCoarsen_eq_cubeCoarsen_cast
    (hC : localCrossingClusterVertices ω U n = crossingClusterVertices ω U)
    (u : FiniteClusterFun (localCrossingClusterVertices ω U n)) {x : Vertex d}
    (hx : localCappedPartitionCube ω U.vertices n x = partitionCube ω x) :
    localCubeCoarsen ω U n u x =
      cubeCoarsen ω U (cast (congrArg FiniteClusterFun hC) u) x := by
  rw [localCubeCoarsen, localCappedAnchor, hx, ← partitionAnchor, cubeCoarsen,
    ← finiteClusterEval_crossingClusterVertices_apply_eq_cubeExtend, finiteClusterEval_cast hC]

/-- On the common cluster, the local first variation is the global first
variation with the forcing restricted to the trimmed cube. -/
theorem localCubeMuMinimizer_cast_spec (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n)
    (hC : localCrossingClusterVertices ω U n = crossingClusterVertices ω U)
    (hagree : ∀ x ∈ U.boundaryInterior n,
      localCappedPartitionCube ω U.vertices n x = partitionCube ω x)
    (q : Fin d → ℝ) :
    let v := cast (congrArg FiniteClusterFun hC) (localCubeMuMinimizer ω U n q)
    v ∈ cubeHarmonic ω U ∧
      ∀ w ∈ cubeHarmonic ω U, cubeForm ω U w v =
        cubeFieldPairing ω U (cubeRestrictField (innerCube U n).vertices (fun _ => q)) w := by
  let u := localCubeMuMinimizer ω U n q
  let v := cast (congrArg FiniteClusterFun hC) u
  obtain ⟨hu, hfirst⟩ := localCubeMuMinimizer_spec hd hn hA q
  constructor
  · change v ∈ cubeHarmonic ω U
    rw [← finiteClusterHarmonic_crossingClusterVertices_eq_cubeHarmonic]
    exact (finiteClusterHarmonic_cast_iff hC u).2 hu
  · intro w hw
    let w' := cast (congrArg FiniteClusterFun hC.symm) w
    have hw' : w' ∈ finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n) :=
      (finiteClusterHarmonic_cast_iff hC.symm w).2
        ((finiteClusterHarmonic_crossingClusterVertices_eq_cubeHarmonic ω U).symm ▸ hw)
    have hwcast : cast (congrArg FiniteClusterFun hC) w' = w :=
      finiteClusterFun_cast_cancel hC w
    have hform := finiteClusterForm_cast (ω := ω) hC w' u
    rw [hwcast, finiteClusterForm_crossingClusterVertices_eq_cubeForm] at hform
    have hcoarsen (x : Vertex d) (hx : x ∈ (innerCube U n).vertices) :
        localCubeCoarsen ω U n w' x = cubeExtend ω U w (partitionAnchor ω x) := by
      have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
      rw [localCubeCoarsen_eq_cubeCoarsen_cast hC w' (hagree x hxI), hwcast]
      rfl
    change cubeForm ω U w v = _
    rw [hform, hfirst _ hw', localCubeCoarsePairing_apply,
      ← latticeEdgePairing_eq_cubeFieldPairing_restrict (innerCube_subset hn)]
    unfold latticeEdgePairing
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hxi
    · rw [hcoarsen _ hx, hcoarsen _ hxi]
    · rfl

end Rigidity.Percolation
