import PercolationClusterHomogenization.Proofs.Cluster.FiniteClusterVariations
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuLocalCluster
import PercolationClusterHomogenization.Proofs.Cluster.GeneralEdgePairing

/-!
# The optimizer with the local cluster and trimmed pairing

The energy is taken on the local cluster. The forcing pairs only with
the coarsened lattice gradient on the trimmed cube. Both the harmonic
constraint and the open edges of the energy refer to the original cube.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

/-- The point picked by the local good cell at a vertex. -/
noncomputable def localCappedAnchor (ω : Configuration d) (U : TriadicCube d) (n : ℕ)
    (x : Vertex d) : Vertex d :=
  (localCappedPartitionCube ω U.vertices n x).anchor ω

/-- The coarsened optimizer uses the local anchors. -/
noncomputable def localCubeCoarsen (ω : Configuration d) (U : TriadicCube d) (n : ℕ)
    (u : FiniteClusterFun (localCrossingClusterVertices ω U n)) (x : Vertex d) : ℝ :=
  finiteClusterEval (localCrossingClusterVertices ω U n) (localCappedAnchor ω U n x) u

/-- The local forcing is the edge pairing with the coarsened function on
the trimmed cube. -/
noncomputable def localCubeCoarsePairing (ω : Configuration d) (U : TriadicCube d)
    (n : ℕ) (q : Fin d → ℝ) :
    Module.Dual ℝ (FiniteClusterFun (localCrossingClusterVertices ω U n)) :=
  ∑ x ∈ (innerCube U n).vertices, ∑ i : Fin d,
    if x + unit i ∈ (innerCube U n).vertices then
      q i •
        (finiteClusterEval (localCrossingClusterVertices ω U n) (localCappedAnchor ω U n (x + unit i)) -
         finiteClusterEval (localCrossingClusterVertices ω U n) (localCappedAnchor ω U n x))
    else 0

theorem localCubeCoarsePairing_apply (q : Fin d → ℝ)
    (u : FiniteClusterFun (localCrossingClusterVertices ω U n)) :
    localCubeCoarsePairing ω U n q u =
      latticeEdgePairing (innerCube U n).vertices (fun _ => q) (localCubeCoarsen ω U n u) := by
  simp only [localCubeCoarsePairing, latticeEdgePairing, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [localCubeCoarsen]

/-- On the cap event the anchor at every interior point is one of the
crossings used to grow the local cluster. -/
theorem localCappedAnchor_mem_localCappedInteriorCrossing (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) {x : Vertex d} (hx : x ∈ (innerCube U n).vertices) :
    localCappedAnchor ω U n x ∈ localCappedInteriorCrossing ω U n := by
  have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
  have hQ := localCappedPartitionCube_mem_goodCubes_of_mem_boundaryInterior hxI (hA x hxI.1)
  exact ⟨x, hx, TriadicCube.anchor_mem_crossingCluster hQ.2.1⟩

/-- A zero-energy function cannot vary between local anchors in the trim,
so the trimmed pairing vanishes on the null space of the form. -/
theorem localCubeCoarsePairing_eq_zero_of_finiteClusterForm (hd : 0 < d)
    (hn : n < U.scale) (hA : ω ∈ localCappedStrictEvent U n) (q : Fin d → ℝ)
    {u : FiniteClusterFun (localCrossingClusterVertices ω U n)}
    (hzero : finiteClusterForm ω (localCrossingClusterVertices ω U n) u u = 0) :
    localCubeCoarsePairing ω U n q u = 0 := by
  let D := (innerCube U n).vertices
  let S := localCrossingClusterVertices ω U n
  have hD : (↑D : Set (Vertex d)) ⊆ U.vertices := fun x hx =>
    (U.mem_toIntegerCube_vertices x).1 (innerCube_subset hn hx)
  have hconst (x y : Vertex d) (hx : x ∈ D) (hy : y ∈ D) :
      localCubeCoarsen ω U n u x = localCubeCoarsen ω U n u y := by
    have ha := localCappedAnchor_mem_localCappedInteriorCrossing hn hA hx
    have hb := localCappedAnchor_mem_localCappedInteriorCrossing hn hA hy
    have haS := mem_localCrossingClusterVertices_of_mem_localCappedInteriorCrossing hn hA ha
    have hpath := reachable_localCappedInteriorCrossing hd hn hA ha hb
    have hLift := reachable_openIn_mono (C := U.vertices ∩ (↑D : Set (Vertex d)))
      (fun _ hx => ⟨hD hx, hx⟩) hpath
    have hReach := reachable_openIn_mono (C := (↑S : Set (Vertex d))) Set.inter_subset_left
      (reachable_localCrossingClusterVertices_inter haS hLift)
    exact eq_of_joinedWithin_of_adj_eq (f := fun z => finiteClusterEval S z u)
      (fun a ha b hb hab => by
        rw [finiteClusterEval_apply_of_mem u ha, finiteClusterEval_apply_of_mem u hb]
        exact eq_of_finiteClusterForm_self_eq_zero hzero hab)
      (joinedWithin_of_reachable_openIn hReach haS)
  rw [localCubeCoarsePairing_apply, latticeEdgePairing]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hxi
  · rw [hconst _ _ hxi hx, sub_self, mul_zero]
  · rfl

/-- The minimum on the local cluster has a solution, with the harmonic
condition imposed at the interior vertices of the original cube. -/
theorem exists_localCubeMu_variation (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) (q : Fin d → ℝ) :
    ∃ u ∈ finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n),
      ∀ w ∈ finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n),
        finiteClusterForm ω (localCrossingClusterVertices ω U n) w u =
          localCubeCoarsePairing ω U n q w ∧
        finiteClusterForm ω (localCrossingClusterVertices ω U n) u u / 2 -
          localCubeCoarsePairing ω U n q u ≤
        finiteClusterForm ω (localCrossingClusterVertices ω U n) w w / 2 -
          localCubeCoarsePairing ω U n q w :=
  exists_finiteClusterHarmonic_minimizer U (localCubeCoarsePairing ω U n q)
    (fun _ hu => localCubeCoarsePairing_eq_zero_of_finiteClusterForm hd hn hA q hu)

/-- A representative of the local minimizer on the cap event, with the
zero convention when the event fails. The localization estimates use
only gradients of the representative. -/
noncomputable def localCubeMuMinimizer (ω : Configuration d) (U : TriadicCube d) (n : ℕ)
    (q : Fin d → ℝ) : FiniteClusterFun (localCrossingClusterVertices ω U n) :=
  if h : 0 < d ∧ n < U.scale ∧ ω ∈ localCappedStrictEvent U n then
    Classical.choose (exists_localCubeMu_variation h.1 h.2.1 h.2.2 q)
  else 0

/-- The chosen local minimizer is harmonic and satisfies the trimmed first
variation on the strict cap event. -/
theorem localCubeMuMinimizer_spec (hd : 0 < d) (hn : n < U.scale)
    (hA : ω ∈ localCappedStrictEvent U n) (q : Fin d → ℝ) :
    localCubeMuMinimizer ω U n q ∈ finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n) ∧
      ∀ w ∈ finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n),
        finiteClusterForm ω (localCrossingClusterVertices ω U n) w (localCubeMuMinimizer ω U n q) =
          localCubeCoarsePairing ω U n q w := by
  rw [localCubeMuMinimizer, dif_pos ⟨hd, hn, hA⟩]
  obtain ⟨hu, hv⟩ := Classical.choose_spec (exists_localCubeMu_variation hd hn hA q)
  exact ⟨hu, fun w hw => (hv w hw).1⟩

end Rigidity.Percolation
