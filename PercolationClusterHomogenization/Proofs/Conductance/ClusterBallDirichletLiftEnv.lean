import PercolationClusterHomogenization.Proofs.Conductance.ComponentLaplacianLatticeEnv
import PercolationClusterHomogenization.Proofs.Conductance.HarmonicDistEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityStatementEnv
import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallDirichletLift

/-!
# Restriction of weighted cluster-cube harmonic functions to a ball

The weighted version of `Proofs/Regularity/ClusterBallDirichletLift.lean` for conductances in
`{0} ∪ [λ, 1]`. A function harmonic for the weighted operator on the interior of the crossing
cluster of a cube (`envCubeHarmonic a V`), extended by zero and restricted to the infinite
component, is `a`-harmonic on a ball contained in the interior
(`isEnvHarmonicInBall_of_envCubeHarmonic`, `cubeExtend_isEnvHarmonicInBall`). The geometry of
the central ball (`componentBall_mem_crossingCluster_and_interior`) and the comparison of the ball
norm with the crossing-cluster cube norm (`componentBallL2_cubeExtend_sub_le`) do not involve the
conductances and are used as they are at `ω = openEdges a`.
-/

namespace Rigidity.Conductance

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.Regularity Rigidity.Proofs.S2 Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Harmonicity on a ball** for the weighted operator, from harmonicity on the interior of the
crossing cluster of a cube (the weighted version of `harmonicOnBall_of_cubeHarmonic`, `c = 0`). -/
theorem isEnvHarmonicInBall_of_envCubeHarmonic {a : Environment d lam} {V : TriadicCube d}
    (C : OpenComponent (openEdges a)) {v : CubeFun (openEdges a) V}
    (hv : v ∈ envCubeHarmonic a V) {R : ℝ}
    (hin : ∀ x : C, x ∈ componentEuclideanBall C 0 R →
      x.val ∈ crossingClusterVertices (openEdges a) V ∧ V.IsLatticeInterior x.val) :
    IsEnvHarmonicInBall a C R (fun x => cubeExtend (openEdges a) V v x.val) := by
  intro x hx _
  obtain ⟨hxV, hint⟩ := hin x hx
  rw [mem_envCubeHarmonic] at hv
  have h0 := hv ⟨x.val, hxV⟩ hint
  rw [envOperatorAt_apply] at h0
  have e1 : ∑ y : ↥(crossingClusterVertices (openEdges a) V),
      edgeConductance a x.val y.1 * (v ⟨x.val, hxV⟩ - v y) =
      -∑ y ∈ crossingClusterVertices (openEdges a) V,
        (if (openGraph (openEdges a)).Adj x.val y then
          edgeConductance a x.val y *
            (cubeExtend (openEdges a) V v y - cubeExtend (openEdges a) V v x.val) else 0) := by
    rw [← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) V), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (openGraph (openEdges a)).Adj x.val y.1
    · rw [if_pos hy, cubeExtend_apply_of_mem _ y.2, cubeExtend_apply_of_mem _ hxV]
      ring
    · rw [if_neg hy, edgeConductance_eq_ite_openGraph a x.val y.1, if_neg hy]
      ring
  rw [e1, neg_eq_zero, ← Finset.sum_filter] at h0
  rw [envComponentLaplacian_eq_sum_lattice a C _ x.val x.2, ← Finset.sum_filter]
  have hset : (crossingClusterVertices (openEdges a) V).filter
      (fun y => (openGraph (openEdges a)).Adj x.val y) =
      ((lattice d).neighborFinset x.val).filter
        (fun y => (openGraph (openEdges a)).Adj x.val y) := by
    ext y
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨-, hy⟩
      exact ⟨openGraph_le (openEdges a) hy, hy⟩
    · rintro ⟨-, hy⟩
      exact ⟨mem_crossingClusterVertices_of_adj hxV (hint y (openGraph_le (openEdges a) hy)) hy,
        hy⟩
  rw [hset] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨-, hxy⟩ := Finset.mem_filter.1 hy
  have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2 hxy
  rw [Rigidity.Proofs.Regularity.GeneralDim.extend_apply_of_mem C _ hyC,
    Rigidity.Proofs.Regularity.GeneralDim.extend_apply_of_mem C _ x.2]

/-- A cube-harmonic function for the weighted operator, extended by zero and restricted to the
infinite component, is `a`-harmonic on the central ball. -/
theorem cubeExtend_isEnvHarmonicInBall {a : Environment d lam} (hd : 0 < d)
    (hP : PartitionEvent (openEdges a)) (C : OpenComponent (openEdges a)) (hinf : C.supp.Infinite)
    {j : ℕ} (hsc : ∀ x ∈ triadicCubeFinset d (j + 3) 0, (partitionCube (openEdges a) x).scale ≤ j)
    {r : ℝ} (hr : r ≤ (3 : ℝ) ^ j) {v : CubeFun (openEdges a) ⟨j + 3, 0⟩}
    (hv : v ∈ envCubeHarmonic a ⟨j + 3, 0⟩) :
    IsEnvHarmonicInBall a C r (fun x => cubeExtend (openEdges a) ⟨j + 3, 0⟩ v x.val) :=
  isEnvHarmonicInBall_of_envCubeHarmonic C hv
    (componentBall_mem_crossingCluster_and_interior hd hP C hinf hsc hr)

end Rigidity.Conductance
