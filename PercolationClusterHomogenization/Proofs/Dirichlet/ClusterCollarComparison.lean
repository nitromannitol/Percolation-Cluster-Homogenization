import PercolationClusterHomogenization.Proofs.Dirichlet.CutoffComparisonEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralClusterEdges
import PercolationClusterHomogenization.Proofs.Dirichlet.CutoffRegions
import PercolationClusterHomogenization.Proofs.Dirichlet.LayerZeroTrace

/-!
# Cluster collar comparison

A cube cutoff patches a cluster competitor to a lattice comparison, with energy and discrepancy
errors supported on the cluster collar.
-/

open Finset LatticeProb LatticeHC
open scoped Classical

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- An inner edge meeting the transition region starts in the layer of width `r + 1`. -/
theorem mem_cubeLayer_of_cubeCutoff_edge (Q : IntegerCube d) {r : ℕ} (hr : 0 < r)
    {x : Vertex d} (hx : x ∈ Q.vertices) (j : Fin d)
    (h : cubeCutoff Q r x < 1 ∨ cubeCutoff Q r (x + unit j) < 1) :
    x ∈ cubeLayer Q (r + 1) := by
  refine Finset.mem_filter.2 ⟨hx, ?_⟩
  rcases h with h | h
  · obtain ⟨k, hk⟩ := exists_coord_of_cubeCutoff_ne_one Q hr (ne_of_lt h)
    refine ⟨k, ?_⟩
    push_cast
    rcases hk with hk | hk <;> omega
  · obtain ⟨k, hk⟩ := exists_coord_of_cubeCutoff_ne_one Q hr (ne_of_lt h)
    refine ⟨k, ?_⟩
    rw [add_unit_apply] at hk
    have hu : (0 : ℤ) ≤ (if k = j then 1 else 0) ∧
        (if k = j then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
    push_cast
    rcases hk with hk | hk <;> omega

/-- The cube cutoff vanishes outside the lattice interior. -/
theorem cubeCutoff_eq_zero_of_not_mem_interior (Q : IntegerCube d) (r : ℕ) {x : Vertex d}
    (hx : x ∉ cubeInterior Q) : cubeCutoff Q r x = 0 := by
  by_contra h
  exact hx (Finset.mem_filter.2 ⟨(mem_vertices_of_cubeCutoff_ne_zero Q r h).1,
    coord_of_cubeCutoff_ne_zero Q r h⟩)

/-- The cluster cutoff patch retains the original trace on the cube boundary. -/
theorem patch_cubeCutoff_eq_on_cluster_boundary (U : TriadicCube d) (r : ℕ)
    (v u : Vertex d → ℝ) {x : Vertex d} (hx : x ∉ cubeInterior U.toIntegerCube) :
    patch (cubeCutoff U.toIntegerCube r) v u x = u x :=
  patch_of_eq_zero v u (cubeCutoff_eq_zero_of_not_mem_interior _ _ hx)

/-- Young's inequality for the cluster-conductance energy of a cube-cutoff patch. -/
theorem innerEdgeEnergy_cubeCond_patch_le (U : TriadicCube d) {r : ℕ} (hr : 0 < r)
    (v u : Vertex d → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    innerEdgeEnergy (cubeCond ω U) U.toIntegerCube (patch (cubeCutoff U.toIntegerCube r) v u) ≤
      (1 + ξ) * innerEdgeEnergy (cubeCond ω U) U.toIntegerCube v +
      (1 + ξ) * edgeEnergy (innerCond (cubeCond ω U) U.toIntegerCube)
        (crossingClusterVertices ω U ∩ cubeLayer U.toIntegerCube (r + 1)) u +
      (1 + 1 / ξ) * (d : ℝ) / (r : ℝ) ^ 2 *
        ∑ x ∈ crossingClusterVertices ω U ∩ cubeLayer U.toIntegerCube (r + 1),
          (v x - u x) ^ 2 := by
  let Q := U.toIntegerCube
  let S := crossingClusterVertices ω U ∩ cubeLayer Q (r + 1)
  have hS : S ⊆ Q.vertices := fun x hx => cubeLayer_subset Q _ (Finset.mem_inter.1 hx).2
  have hcover : ∀ x ∈ Q.vertices, ∀ j : Fin d, x + unit j ∈ Q.vertices →
      cubeCond ω U (x, j) ≠ 0 →
      (cubeCutoff Q r x < 1 ∨ cubeCutoff Q r (x + unit j) < 1) → x ∈ S := by
    intro x hx j _ hc h
    have hxC : x ∈ crossingClusterVertices ω U := by
      by_contra hn
      apply hc
      simp [cubeCond, hn]
    exact Finset.mem_inter.2 ⟨hxC, mem_cubeLayer_of_cubeCutoff_edge Q hr hx j h⟩
  have h := innerEdgeEnergy_patch_le_young_of_support (cubeCond ω U) Q
    (cubeCond_nonneg U) (show (0 : ℝ) ≤ 1 by norm_num) (cubeCond_le_one U) v u
    (cubeCutoff_nonneg Q r) (cubeCutoff_le_one Q r) S hS hcover hξ
    (fun x _ j _ => abs_cubeCutoff_add_unit_sub_le Q r x j)
  convert h using 1
  dsimp [S, Q]
  ring

/-- The square discrepancy of the patch is controlled by the global comparison discrepancy
and the original discrepancy in the cluster collar. -/
theorem sum_sq_cluster_patch_cubeCutoff_sub_le (U : TriadicCube d) {r : ℕ} (hr : 0 < r)
    (v u w : Vertex d → ℝ) :
    ∑ x ∈ crossingClusterVertices ω U,
      (patch (cubeCutoff U.toIntegerCube r) v u x - w x) ^ 2 ≤
      2 * ∑ x ∈ crossingClusterVertices ω U, (v x - w x) ^ 2 +
      2 * ∑ x ∈ crossingClusterVertices ω U ∩ cubeLayer U.toIntegerCube (r + 1),
        (u x - w x) ^ 2 := by
  let Q := U.toIntegerCube
  let C := crossingClusterVertices ω U
  let S := C ∩ cubeLayer Q (r + 1)
  have hpoint : ∀ x ∈ C, (patch (cubeCutoff Q r) v u x - w x) ^ 2 ≤
      2 * (v x - w x) ^ 2 + if x ∈ S then 2 * (u x - w x) ^ 2 else 0 := by
    intro x hx
    by_cases hs : x ∈ S
    · have h0 := cubeCutoff_nonneg Q r x
      have h1 := cubeCutoff_le_one Q r x
      have ha : (cubeCutoff Q r x * (v x - w x)) ^ 2 ≤ (v x - w x) ^ 2 := by
        nlinarith [sq_nonneg (v x - w x), sq_nonneg (cubeCutoff Q r x),
          mul_nonneg (show 0 ≤ 1 - cubeCutoff Q r x ^ 2 by nlinarith) (sq_nonneg (v x - w x))]
      have hb : ((1 - cubeCutoff Q r x) * (u x - w x)) ^ 2 ≤ (u x - w x) ^ 2 := by
        nlinarith [sq_nonneg (u x - w x),
          mul_nonneg (show 0 ≤ 1 - (1 - cubeCutoff Q r x) ^ 2 by nlinarith) (sq_nonneg (u x - w x))]
      simp only [hs, if_true]
      unfold patch
      nlinarith [sq_nonneg (cubeCutoff Q r x * (v x - w x) -
        (1 - cubeCutoff Q r x) * (u x - w x))]
    · have h1 : cubeCutoff Q r x = 1 := by
        apply le_antisymm (cubeCutoff_le_one Q r x)
        apply le_of_not_gt
        intro h
        apply hs
        refine Finset.mem_inter.2 ⟨hx, Finset.mem_filter.2 ⟨(Finset.filter_subset _ _) hx, ?_⟩⟩
        obtain ⟨k, hk⟩ := exists_coord_of_cubeCutoff_ne_one Q hr (ne_of_lt h)
        refine ⟨k, ?_⟩
        push_cast
        rcases hk with hk | hk <;> omega
      rw [patch_of_eq_one v u h1]
      simp only [hs, if_false, add_zero]
      nlinarith [sq_nonneg (v x - w x)]
  have hsum := Finset.sum_le_sum hpoint
  have hfilter : C.filter (fun x => x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter, S, Finset.mem_inter]
    tauto
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hfilter] at hsum
  exact hsum

/-- If `f` and `w` have the same lattice boundary trace, the cluster layer discrepancy is
controlled by the mismatch to `f` and the layer gradients of `f - w`. -/
theorem sum_sq_cluster_layer_sub_le_of_trace (U : TriadicCube d) (r : ℕ)
    (u f w : Vertex d → ℝ)
    (htrace : ∀ x, x ∉ cubeInterior U.toIntegerCube → f x = w x) :
    ∑ x ∈ crossingClusterVertices ω U ∩ cubeLayer U.toIntegerCube r, (u x - w x) ^ 2 ≤
      2 * ∑ x ∈ crossingClusterVertices ω U ∩ cubeLayer U.toIntegerCube r, (u x - f x) ^ 2 +
      2 * (2 * (d : ℝ) * (r : ℝ) ^ 2 *
        ∑ x ∈ cubeLayer U.toIntegerCube r, ∑ j : Fin d,
          ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2) := by
  let S := crossingClusterVertices ω U ∩ cubeLayer U.toIntegerCube r
  have hS : S ⊆ cubeLayer U.toIntegerCube r := Finset.inter_subset_right
  have hzero : ∀ x, x ∉ cubeInterior U.toIntegerCube → (f x - w x) = 0 := by
    intro x hx
    rw [htrace x hx, sub_self]
  have hmass := sum_sq_cubeLayer_le_of_zero_trace U.toIntegerCube r (fun x => f x - w x) hzero
  have hsub : ∑ x ∈ S, (f x - w x) ^ 2 ≤
      ∑ x ∈ cubeLayer U.toIntegerCube r, (f x - w x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
  calc ∑ x ∈ S, (u x - w x) ^ 2 ≤
      ∑ x ∈ S, (2 * (u x - f x) ^ 2 + 2 * (f x - w x) ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        nlinarith [sq_nonneg ((u x - f x) - (f x - w x))]
    _ = 2 * ∑ x ∈ S, (u x - f x) ^ 2 + 2 * ∑ x ∈ S, (f x - w x) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact hsub.trans hmass

end Rigidity.Dirichlet
