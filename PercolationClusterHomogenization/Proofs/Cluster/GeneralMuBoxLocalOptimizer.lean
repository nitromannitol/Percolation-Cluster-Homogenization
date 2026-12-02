import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalPaths
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuClosureOptimizer

/-!
# The local optimizer on a translated cube

The local harmonic tests are at lattice interior vertices of the box.
The edge pairing uses the anchors of capped local cells in the trim.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {B : IntegerCube d} {m n : ℕ}

/-- Corrected local harmonic space. The test vertices are in the lattice
interior of the original integer cube. -/
noncomputable def boxLocalHarmonic (ω : Configuration d) (B : IntegerCube d) (n : ℕ) :
    Submodule ℝ (FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)) :=
  finiteClusterHarmonicOn ω (boxLocalCrossingClusterVertices ω B n)
    {x | ∀ y : Vertex d, (nearestNeighborGraph d).Adj x y → y ∈ B.vertices}

/-- Coarsening by the anchors of the local capped partition. -/
noncomputable def boxLocalCoarsen (ω : Configuration d) (B : IntegerCube d) (n : ℕ)
    (u : FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)) (x : Vertex d) : ℝ :=
  finiteClusterEval (boxLocalCrossingClusterVertices ω B n) (boxLocalCappedAnchor ω B n x) u

/-- The linear term uses only edges in the trimmed cube. -/
noncomputable def boxLocalMuPairing (ω : Configuration d) (B : IntegerCube d) (n : ℕ)
    (q : Fin d → ℝ) : Module.Dual ℝ (FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)) :=
  ∑ x ∈ (B.triadicTrim n).vertices, ∑ i : Fin d,
    if x + unit i ∈ (B.triadicTrim n).vertices then
      q i • (finiteClusterEval (boxLocalCrossingClusterVertices ω B n)
          (boxLocalCappedAnchor ω B n (x + unit i)) -
        finiteClusterEval (boxLocalCrossingClusterVertices ω B n) (boxLocalCappedAnchor ω B n x))
    else 0

theorem boxLocalMuPairing_apply (q : Fin d → ℝ)
    (u : FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)) :
    boxLocalMuPairing ω B n q u =
      latticeEdgePairing (B.triadicTrim n).vertices (fun _ => q) (boxLocalCoarsen ω B n u) := by
  simp only [boxLocalMuPairing, latticeEdgePairing, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [boxLocalCoarsen]

/-- The linear term vanishes on the kernel of the energy. -/
theorem boxLocalMuPairing_eq_zero_of_form (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices)
    (q : Fin d → ℝ) {u : FiniteClusterFun (boxLocalCrossingClusterVertices ω B n)}
    (hzero : finiteClusterForm ω (boxLocalCrossingClusterVertices ω B n) u u = 0) :
    boxLocalMuPairing ω B n q u = 0 := by
  let D := (B.triadicTrim n).vertices
  let S := boxLocalCrossingClusterVertices ω B n
  have hD : (↑D : Set (Vertex d)) ⊆ ↑B.vertices := B.triadicTrim_vertices_subset n hsize
  have hconst (x y : Vertex d) (hx : x ∈ D) (hy : y ∈ D) :
      boxLocalCoarsen ω B n u x = boxLocalCoarsen ω B n u y := by
    have ha := boxLocalCappedAnchor_mem_localCappedInteriorCrossing hsize hA hx
    have hb := boxLocalCappedAnchor_mem_localCappedInteriorCrossing hsize hA hy
    have haS := mem_boxLocalCrossingClusterVertices_of_mem_crossing hsize hA hcell ha
    have hpath := reachable_boxLocalCappedInteriorCrossing hd hsize hA hcell ha hb
    have hLift := reachable_openIn_mono (C := (↑B.vertices : Set (Vertex d)) ∩ ↑D)
      (fun _ hz => ⟨hD hz, hz⟩) hpath
    have hReach := reachable_openIn_mono (C := (↑S : Set (Vertex d))) Set.inter_subset_left
      (reachable_boxLocalCrossingClusterVertices_inter haS hLift)
    exact eq_of_joinedWithin_of_adj_eq (f := fun z => finiteClusterEval S z u)
      (fun a ha b hb hab => by
        rw [finiteClusterEval_apply_of_mem u ha, finiteClusterEval_apply_of_mem u hb]
        exact eq_of_finiteClusterForm_self_eq_zero hzero hab)
      (joinedWithin_of_reachable_openIn hReach haS)
  rw [boxLocalMuPairing_apply, latticeEdgePairing]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hxi
  · rw [hconst _ _ hxi hx, sub_self, mul_zero]
  · rfl

/-- The trimmed pairing has a minimizer in the corrected local harmonic
space. -/
theorem exists_boxLocalMu_variation (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices)
    (q : Fin d → ℝ) :
    ∃ u ∈ boxLocalHarmonic ω B n, ∀ w ∈ boxLocalHarmonic ω B n,
      finiteClusterForm ω (boxLocalCrossingClusterVertices ω B n) w u = boxLocalMuPairing ω B n q w ∧
      finiteClusterForm ω (boxLocalCrossingClusterVertices ω B n) u u / 2 -
        boxLocalMuPairing ω B n q u ≤
      finiteClusterForm ω (boxLocalCrossingClusterVertices ω B n) w w / 2 -
        boxLocalMuPairing ω B n q w :=
  exists_finiteClusterHarmonicOn_minimizer _ (boxLocalMuPairing ω B n q)
    (fun _ hu => boxLocalMuPairing_eq_zero_of_form hd hsize hA hcell q hu)

/-- The local minimizer on the cap-scale translate, with the zero
convention off the strict local cap event. -/
noncomputable def translatedCubeLocalMuMinimizer (ω : Configuration d) {m n : ℕ} (z : Vertex d)
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (q : Fin d → ℝ) :
    FiniteClusterFun (boxLocalCrossingClusterVertices ω (translatedCube m z) n) :=
  if hA : ω ∈ boxLocalCappedStrictEvent (translatedCube m z) n then
    Classical.choose (exists_boxLocalMu_variation hd
      (two_mul_three_pow_lt_translatedCube_size hn z).le hA
      (fun _ hx => boxLocalCappedPartitionCube_vertices_subset_triadicTrim hn hz hx) q)
  else 0

theorem translatedCubeLocalMuMinimizer_spec {z : Vertex d} (hd : 0 < d) (hn : n < m)
    (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (hA : ω ∈ boxLocalCappedStrictEvent (translatedCube m z) n)
    (q : Fin d → ℝ) :
    translatedCubeLocalMuMinimizer ω z hd hn hz q ∈ boxLocalHarmonic ω (translatedCube m z) n ∧
      ∀ w ∈ boxLocalHarmonic ω (translatedCube m z) n,
        finiteClusterForm ω (boxLocalCrossingClusterVertices ω (translatedCube m z) n)
            w (translatedCubeLocalMuMinimizer ω z hd hn hz q) =
          boxLocalMuPairing ω (translatedCube m z) n q w := by
  rw [translatedCubeLocalMuMinimizer, dif_pos hA]
  obtain ⟨hu, hv⟩ := Classical.choose_spec (exists_boxLocalMu_variation hd
    (two_mul_three_pow_lt_translatedCube_size hn z).le hA
    (fun _ hx => boxLocalCappedPartitionCube_vertices_subset_triadicTrim hn hz hx) q)
  exact ⟨hu, fun w hw => (hv w hw).1⟩

end Rigidity.Percolation
