import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralClusterTiles

/-!
# Comparison with the cluster of a larger cube

The energy of the larger cluster on a layer-free core of a smaller resolved cube is
controlled by the smaller cluster's energy. A whole sample set differs only by the
contribution of the complement of this core.
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- Moving a positive unit step from outside the layer of width (r+1) stays
in the cube and outside the layer of width (r). -/
theorem add_unit_mem_sdiff_cubeLayer (Q : IntegerCube d) (r : ℕ)
    {x : Vertex d} (hx : x ∈ Q.vertices \ cubeLayer Q (r + 1)) (j : Fin d) :
    x + unit j ∈ Q.vertices \ cubeLayer Q r := by
  obtain ⟨hxQ, hxL⟩ := Finset.mem_sdiff.1 hx
  have hc (i : Fin d) : Q.corner i + (r : ℤ) + 1 ≤ x i ∧
      x i + r + 1 < Q.corner i + Q.size := by
    have h : ¬ (x i < Q.corner i + ((r + 1 : ℕ) : ℤ) ∨
        Q.corner i + Q.size ≤ x i + ((r + 1 : ℕ) : ℤ)) := fun hn =>
      hxL (Finset.mem_filter.2 ⟨hxQ, i, hn⟩)
    push_cast at h
    omega
  refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
  · rw [IntegerCube.mem_vertices]
    intro i
    have := hc i
    rw [add_unit_apply]
    split_ifs <;> omega
  · intro h
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.1 h
    have := hc i
    rw [add_unit_apply] at hi
    split_ifs at hi <;> omega

/-- Cluster conductances on the interior core can only decrease when viewed
in a larger resolved cube. -/
theorem cubeCond_le_of_mem_sdiff_cubeLayer (hd : 0 < d) (hP : PartitionEvent ω)
    {U T : TriadicCube d} (hU : PartitionResolved ω U) (hT : PartitionResolved ω T)
    {k : ℕ} (hk : ∀ x ∈ U.vertices, (partitionCube ω x).scale ≤ k)
    {x : Vertex d} (hx : x ∈ T.toIntegerCube.vertices \ cubeLayer T.toIntegerCube (3 ^ (k + 1) + 2))
    (j : Fin d) : cubeCond ω U (x, j) ≤ cubeCond ω T (x, j) := by
  have hcut := sdiff_crossingClusterVertices_subset_cubeLayer hd hP hU hT hk
  let r := 3 ^ (k + 1) + 1
  have hstep := add_unit_mem_sdiff_cubeLayer T.toIntegerCube r hx j
  have hbase : x ∈ T.toIntegerCube.vertices \ cubeLayer T.toIntegerCube r := by
    obtain ⟨hxQ, hxL⟩ := Finset.mem_sdiff.1 hx
    refine Finset.mem_sdiff.2 ⟨hxQ, fun h => hxL ?_⟩
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.1 h
    refine Finset.mem_filter.2 ⟨hxQ, i, ?_⟩
    change (x i < T.toIntegerCube.corner i + (r : ℤ) ∨
      T.toIntegerCube.corner i + T.toIntegerCube.size ≤ x i + (r : ℤ)) at hi
    dsimp only [r] at hi
    push_cast at hi ⊢
    omega
  have hmem (y : Vertex d) (hy : y ∈ T.toIntegerCube.vertices \ cubeLayer T.toIntegerCube r)
      (hUy : y ∈ crossingClusterVertices ω U) : y ∈ crossingClusterVertices ω T := by
    obtain ⟨hyQ, hyL⟩ := Finset.mem_sdiff.1 hy
    by_contra hn
    exact hyL (hcut (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
      ⟨hUy, (T.mem_toIntegerCube_vertices y).1 hyQ⟩, hn⟩))
  unfold cubeCond
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h' ⟨hmem x hbase h.1, hmem (x + unit j) hstep h.2.1, h.2.2⟩)
  · norm_num
  · exact le_rfl

/-- On a set of moving-cube samples, only the portion outside the core can
contribute extra energy compared with the smaller crossing cluster. -/
theorem sum_cubeEnergy_le_innerEdgeEnergy_add_sdiff (hd : 0 < d) (hP : PartitionEvent ω)
    {U T : TriadicCube d} (hU : PartitionResolved ω U) (hT : PartitionResolved ω T)
    {k : ℕ} (hk : ∀ x ∈ U.vertices, (partitionCube ω x).scale ≤ k)
    (B : Finset (Vertex d)) (u : Vertex d → ℝ) :
    let C := T.toIntegerCube.vertices \ cubeLayer T.toIntegerCube (3 ^ (k + 1) + 2)
    ∑ x ∈ B, cubeEnergy ω U u x ≤ innerEdgeEnergy (cubeCond ω T) T.toIntegerCube u +
      ∑ x ∈ B \ C, cubeEnergy ω U u x := by
  dsimp only
  let C := T.toIntegerCube.vertices \ cubeLayer T.toIntegerCube (3 ^ (k + 1) + 2)
  have he (x : Vertex d) (hx : x ∈ B ∩ C) : cubeEnergy ω U u x ≤ cubeEnergy ω T u x := by
    unfold cubeEnergy
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (cubeCond_le_of_mem_sdiff_cubeLayer hd hP hU hT hk (Finset.mem_inter.1 hx).2 j) (sq_nonneg _)
  have hcore := Finset.sum_le_sum he
  have hsubset : B ∩ C ⊆ T.toIntegerCube.vertices := Finset.inter_subset_right.trans Finset.sdiff_subset
  have htotal := hcore.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun x _ _ => cubeEnergy_nonneg T u x))
  have hsplit : ∑ x ∈ B \ C, cubeEnergy ω U u x + ∑ x ∈ B ∩ C, cubeEnergy ω U u x =
      ∑ x ∈ B, cubeEnergy ω U u x := by
    have hBC : B \ (B ∩ C) = B \ C := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← hBC, Finset.sum_sdiff Finset.inter_subset_left]
  rw [sum_cubeEnergy_eq_innerEdgeEnergy] at htotal
  rw [← hsplit]
  linarith only [htotal]

end Rigidity.Dirichlet
