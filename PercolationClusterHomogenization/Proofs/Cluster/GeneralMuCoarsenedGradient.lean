import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedBadEvent
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuNuComparison

/-!
# Gradient estimates on the trimmed cube

Restriction to the trim decreases the lattice gradient norm. The trim
contains a fixed fraction of the original cube, and weighted coarsening
controls the first absolute moment by the open gradient energy.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d}

/-- The trim occupies at least a fraction `3^(-d)` of a cube. -/
theorem latticeVolume_le_innerCube_card_mul {n : ℕ} (hn : n < U.scale) :
    U.latticeVolume ≤ (3 : ℝ) ^ d * ((innerCube U n).vertices.card : ℝ) := by
  have hmul : 3 * (3 : ℕ) ^ n ≤ 3 ^ U.scale := by
    have h : (3 : ℕ) ^ (n + 1) ≤ 3 ^ U.scale :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ, mul_comm] at h
    exact h
  have hsize : U.toIntegerCube.size ≤ 3 * (innerCube U n).size := by
    change 3 ^ U.scale ≤ 3 * (3 ^ U.scale - 2 * 3 ^ n)
    omega
  have hsize' : (U.toIntegerCube.size : ℝ) ≤ 3 * (innerCube U n).size := by exact_mod_cast hsize
  rw [U.latticeVolume_eq_size_pow, IntegerCube.card_vertices_eq, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsize' _

/-- The gradient norm at a point of a finite set uses only values on the
set. -/
theorem gradNormIn_congrOn (G : SimpleGraph (Vertex d)) (D : Finset (Vertex d))
    {f g : Vertex d → ℝ} (hfg : ∀ y ∈ D, f y = g y) {x : Vertex d} (hx : x ∈ D) :
    gradNormIn G D f x = gradNormIn G D g x := by
  unfold gradNormIn
  rw [show (∑ y ∈ D, if G.Adj x y then (f x - f y) ^ 2 else 0) =
    ∑ y ∈ D, if G.Adj x y then (g x - g y) ^ 2 else 0 by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hfg x hx, hfg y hy]]

/-- The gradient sum can only decrease upon restriction of the vertex set. -/
theorem sum_gradNormIn_le_of_subset (G : SimpleGraph (Vertex d)) {D S : Finset (Vertex d)}
    (hDS : D ⊆ S) (f : Vertex d → ℝ) :
    (∑ x ∈ D, gradNormIn G D f x) ≤ ∑ x ∈ S, gradNormIn G S f x := by
  calc
    _ ≤ ∑ x ∈ D, gradNormIn G S f x := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact (sq_le_sq₀ (gradNormIn_nonneg _ _ _ _) (gradNormIn_nonneg _ _ _ _)).1
        (gradNormIn_sq_le_of_subset G hDS f x)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hDS (fun x _ _ => gradNormIn_nonneg _ _ _ _)

/-- The norm of a difference of lattice gradients is bounded by the
two separate gradient norms, up to a constant depending on dimension. -/
theorem gradNormIn_lattice_sub_le (D : Finset (Vertex d)) (f g : Vertex d → ℝ) (x : Vertex d) :
    gradNormIn (nearestNeighborGraph d) D (f - g) x ≤
      2 * √(d : ℝ) * (gradNormIn (nearestNeighborGraph d) D f x +
        gradNormIn (nearestNeighborGraph d) D g x) := by
  rw [← openGraph_allOpen]
  have hvar : vertexVariation (allOpen d) D (f - g) x ≤
      vertexVariation (allOpen d) D f x + vertexVariation (allOpen d) D g x := by
    unfold vertexVariation
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · simp only [Pi.sub_apply]
      rw [show f x - g x - (f y - g y) = (f x - f y) - (g x - g y) by ring]
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (f x - f y) 0 (g x - g y)
    · simp
  calc
    _ ≤ vertexVariation (allOpen d) D (f - g) x := gradNormIn_le _ _ _ _
    _ ≤ _ := hvar
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (vertexVariation_le_gradNormIn _ _ _ _) (vertexVariation_le_gradNormIn _ _ _ _)

/-- Weighted coarsening bounds the squared sum of coarsened gradients by
the cell-size moment times the open energy. -/
theorem sq_sum_gradNormIn_cubeCoarsen_le (hd : 0 < d) (hP : PartitionEvent ω)
    (hU : PartitionResolved ω U) (u : CubeFun ω U) :
    (∑ x ∈ U.toIntegerCube.vertices,
      gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U u) x) ^ 2 ≤
      coarseGradConstant d ^ 2 * partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) *
        cubeForm ω U u u := by
  let S := crossingClusterVertices ω U
  let g := gradNormIn (openGraph ω) S (cubeExtend ω U u)
  let a (z : Vertex d) := ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (d - 1)
  let G := gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U u)
  have hL := partition_sum_gradNormIn_coarseAnchor_rpow_le hd hP hU
    (cubeExtend ω U u) (le_refl (1 : ℝ))
  have hexp : (1 : ℝ) * d - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  simp only [Real.rpow_one, hexp, Real.rpow_natCast] at hL
  have hsum : (∑ x ∈ U.toIntegerCube.vertices, G x) ≤
      coarseGradConstant d * ∑ z ∈ S, a z * g z := hL
  have hG : 0 ≤ ∑ x ∈ U.toIntegerCube.vertices, G x :=
    Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hsq := (sq_le_sq₀ hG (hG.trans hsum)).2 hsum
  have hsize : (∑ z ∈ S, a z ^ 2) ≤
      partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) := by
    have ha2 (z : Vertex d) : a z ^ 2 =
        ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (2 * (d - 1)) := by
      dsimp only [a]
      rw [← pow_mul, mul_comm (d - 1) 2]
    simp only [ha2, partitionSizeSum, stoppingSize_goodCubes_eq hP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have hE : (∑ z ∈ S, g z ^ 2) = cubeForm ω U u u := sum_gradNormIn_sq_eq_cubeForm u
  refine hsq.trans ?_
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_mul_sq_le_sq_mul_sq S a g).trans ?_) (sq_nonneg _)
  rw [hE]
  exact mul_le_mul_of_nonneg_right hsize (cubeForm_self_nonneg u)

end Rigidity.Percolation
