import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterVariations
import PercolationClusterHomogenization.Proofs.Cluster.GeneralEdgePairing
import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureCluster

/-!
# The global optimizer on a partition closure

The energy is on the cluster of the original finite set. The
pairing extends over the partition closure, and harmonicity is
imposed at the lattice interior vertices of that closure.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : Finset (Vertex d)}

/-- Harmonicity for the global optimizer is tested in the lattice
interior of the partition closure. -/
noncomputable def partitionClosureHarmonic (ω : Configuration d) (U : Finset (Vertex d)) :
    Submodule ℝ (FiniteClusterFun (partitionClosureClusterVertices ω U)) :=
  finiteClusterHarmonicOn ω (partitionClosureClusterVertices ω U)
    {x | ∀ y : Vertex d, (nearestNeighborGraph d).Adj x y → y ∈ partitionClosure ω U}

/-- The global coarsening uses the anchor of each global partition cell. -/
noncomputable def partitionClosureCoarsen (ω : Configuration d) (U : Finset (Vertex d))
    (u : FiniteClusterFun (partitionClosureClusterVertices ω U)) (x : Vertex d) : ℝ :=
  finiteClusterEval (partitionClosureClusterVertices ω U) (partitionAnchor ω x) u

/-- The global variational pairing uses all lattice edges of the
partition closure. -/
noncomputable def partitionClosureMuPairing (ω : Configuration d) (U : Finset (Vertex d))
    (q : Fin d → ℝ) : Module.Dual ℝ (FiniteClusterFun (partitionClosureClusterVertices ω U)) :=
  ∑ x ∈ partitionClosure ω U, ∑ i : Fin d,
    if x + unit i ∈ partitionClosure ω U then
      q i • (finiteClusterEval (partitionClosureClusterVertices ω U) (partitionAnchor ω (x + unit i)) -
        finiteClusterEval (partitionClosureClusterVertices ω U) (partitionAnchor ω x))
    else 0

theorem partitionClosureMuPairing_apply (q : Fin d → ℝ)
    (u : FiniteClusterFun (partitionClosureClusterVertices ω U)) :
    partitionClosureMuPairing ω U q u =
      latticeEdgePairing (partitionClosure ω U) (fun _ => q) (partitionClosureCoarsen ω U u) := by
  simp only [partitionClosureMuPairing, latticeEdgePairing, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [partitionClosureCoarsen]

/-- Zero energy forces equal values at all anchors of the closure. -/
theorem partitionClosureMuPairing_eq_zero_of_form (hd : 0 < d) (hP : PartitionEvent ω)
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ)
    {u : FiniteClusterFun (partitionClosureClusterVertices ω U)}
    (hzero : finiteClusterForm ω (partitionClosureClusterVertices ω U) u u = 0) :
    partitionClosureMuPairing ω U q u = 0 := by
  let S := partitionClosureClusterVertices ω U
  have hconst (x y : Vertex d) (hx : x ∈ partitionClosure ω U) (hy : y ∈ partitionClosure ω U) :
      partitionClosureCoarsen ω U u x = partitionClosureCoarsen ω U u y :=
    eq_of_joinedWithin_of_adj_eq (f := fun z => finiteClusterEval S z u)
      (fun a ha b hb hab => by
        rw [finiteClusterEval_apply_of_mem u ha, finiteClusterEval_apply_of_mem u hb]
        exact eq_of_finiteClusterForm_self_eq_zero hzero hab)
      (joinedWithin_partitionClosureClusterVertices hd hP hU
        (partitionAnchor_mem_partitionClosureClusterVertices hP hx)
        (partitionAnchor_mem_partitionClosureClusterVertices hP hy))
  rw [partitionClosureMuPairing_apply, latticeEdgePairing]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hxi
  · rw [hconst _ _ hxi hx, sub_self, mul_zero]
  · rfl

/-- The global variational minimum has a solution on the exact
partition-closure cluster. -/
theorem exists_partitionClosureMu_variation (hd : 0 < d) (hP : PartitionEvent ω)
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    ∃ u ∈ partitionClosureHarmonic ω U, ∀ w ∈ partitionClosureHarmonic ω U,
        finiteClusterForm ω (partitionClosureClusterVertices ω U) w u =
          partitionClosureMuPairing ω U q w ∧
        finiteClusterForm ω (partitionClosureClusterVertices ω U) u u / 2 -
          partitionClosureMuPairing ω U q u ≤
        finiteClusterForm ω (partitionClosureClusterVertices ω U) w w / 2 -
          partitionClosureMuPairing ω U q w :=
  exists_finiteClusterHarmonicOn_minimizer _ (partitionClosureMuPairing ω U q)
    (fun _ hu => partitionClosureMuPairing_eq_zero_of_form hd hP hU q hu)

/-- A representative of the global optimizer on the partition event. -/
noncomputable def partitionClosureMuMinimizer (ω : Configuration d) (U : Finset (Vertex d))
    (hd : 0 < d) (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    FiniteClusterFun (partitionClosureClusterVertices ω U) :=
  if hP : PartitionEvent ω then Classical.choose (exists_partitionClosureMu_variation hd hP hU q)
  else 0

theorem partitionClosureMuMinimizer_spec (hd : 0 < d) (hP : PartitionEvent ω)
    (hU : LatticeConnected (↑U : Set (Vertex d))) (q : Fin d → ℝ) :
    partitionClosureMuMinimizer ω U hd hU q ∈ partitionClosureHarmonic ω U ∧
      ∀ w ∈ partitionClosureHarmonic ω U,
        finiteClusterForm ω (partitionClosureClusterVertices ω U) w
            (partitionClosureMuMinimizer ω U hd hU q) = partitionClosureMuPairing ω U q w := by
  rw [partitionClosureMuMinimizer, dif_pos hP]
  obtain ⟨hu, hv⟩ := Classical.choose_spec (exists_partitionClosureMu_variation hd hP hU q)
  exact ⟨hu, fun w hw => (hv w hw).1⟩

end Rigidity.Percolation
