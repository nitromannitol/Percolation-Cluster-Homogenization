import PercolationClusterHomogenization.Percolation.TriadicBoundary
import PercolationClusterHomogenization.Proofs.Cluster.GeneralInnerCube
import PercolationClusterHomogenization.Proofs.Dirichlet.BoundaryLayer
import PercolationClusterHomogenization.Proofs.Dirichlet.CubeStokes
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuNuComparison

/-!
# The edge collar of the interior cube

A single extra lattice step covers the starts of edges having an endpoint
outside the interior. The layer has a volume fraction of order `3^(n-m)`
in a cube of scale `m` trimmed by `3^n`.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.Dirichlet

variable {d : ℕ} {U : TriadicCube d} {n : ℕ}

/-- The trimmed integer cube has the same vertices as the interior defined
by distance to the inner boundary. -/
theorem mem_innerCube_vertices_iff_mem_boundaryInterior
    (hn : n < U.scale) (x : Vertex d) :
    x ∈ (innerCube U n).vertices ↔ x ∈ U.boundaryInterior n := by
  rw [U.boundaryInterior_eq_interiorVertices, IntegerCube.mem_vertices]
  simp only [TriadicCube.interiorVertices, Set.mem_setOf_eq]
  have hcoord (i : Fin d) :
      ((innerCube U n).corner i ≤ x i ∧
        x i < (innerCube U n).corner i + (innerCube U n).size) ↔
      2 * |x i - U.center i| + 2 * (3 : ℤ) ^ n ≤ U.side := by
    rw [cast_innerCube_size hn]
    have hcorner : (innerCube U n).corner i =
        U.center i - U.radius + (3 : ℤ) ^ n := rfl
    have hsize : (3 : ℤ) ^ U.scale = U.side := rfl
    rw [hcorner, hsize, U.side_eq_two_mul_radius_add_one]
    rw [show 2 * |x i - U.center i| + 2 * (3 : ℤ) ^ n ≤ 2 * U.radius + 1 ↔
      |x i - U.center i| ≤ U.radius - (3 : ℤ) ^ n by omega, abs_le]
    omega
  constructor
  · intro hx
    refine ⟨(U.mem_vertices_iff x).mpr fun i => ?_, fun i => (hcoord i).mp (hx i)⟩
    have hi := (hcoord i).mp (hx i)
    have hpow : 0 ≤ (3 : ℤ) ^ n := by positivity
    have hs := U.side_eq_two_mul_radius_add_one
    omega
  · exact fun hx i => (hcoord i).mpr (hx.2 i)

/-- Off the enlarged layer, both ends of a positive unit edge are in the
trimmed cube. -/
theorem mem_innerCube_vertices_and_add_unit_of_not_mem_cubeLayer
    (hn : n < U.scale) {x : Vertex d} (hx : x ∈ U.toIntegerCube.vertices)
    (haway : x ∉ cubeLayer U.toIntegerCube (3 ^ n + 1)) (i : Fin d) :
    x ∈ (innerCube U n).vertices ∧ x + unit i ∈ (innerCube U n).vertices := by
  have hcoord (j : Fin d) :
      U.toIntegerCube.corner j + ((3 ^ n + 1 : ℕ) : ℤ) ≤ x j ∧
        x j + ((3 ^ n + 1 : ℕ) : ℤ) < U.toIntegerCube.corner j + U.toIntegerCube.size := by
    have hj : ¬(x j < U.toIntegerCube.corner j + ((3 ^ n + 1 : ℕ) : ℤ) ∨
        U.toIntegerCube.corner j + U.toIntegerCube.size ≤ x j + ((3 ^ n + 1 : ℕ) : ℤ)) :=
      fun h => haway (Finset.mem_filter.mpr ⟨hx, j, h⟩)
    omega
  rw [IntegerCube.mem_vertices, IntegerCube.mem_vertices]
  have hsize : (U.toIntegerCube.size : ℤ) = 3 ^ U.scale := by
    change ((3 ^ U.scale : ℕ) : ℤ) = _
    push_cast
    rfl
  have hinside (j : Fin d) (z : ℤ) (hlo : x j ≤ z) (hhi : z ≤ x j + 1) :
      (innerCube U n).corner j ≤ z ∧
        z < (innerCube U n).corner j + (innerCube U n).size := by
    have h := hcoord j
    push_cast at h
    rw [hsize] at h
    rw [cast_innerCube_size hn]
    change U.toIntegerCube.corner j + (3 : ℤ) ^ n ≤ z ∧
      z < U.toIntegerCube.corner j + (3 : ℤ) ^ n + (3 ^ U.scale - 2 * 3 ^ n)
    omega
  refine ⟨fun j => hinside j (x j) le_rfl (by omega), fun j => ?_⟩
  rw [Rigidity.Dirichlet.add_unit_apply]
  split_ifs <;> apply hinside <;> omega

/-- The extra lattice step increases the bound on the collar fraction by at
most a factor of two. -/
theorem card_cubeLayer_pow_add_one_div_le (hn : n ≤ U.scale) :
    ((cubeLayer U.toIntegerCube (3 ^ n + 1)).card : ℝ) / U.latticeVolume ≤
      4 * (d : ℝ) * ((1 : ℝ) / 3) ^ (U.scale - n) := by
  have hs : 0 < U.toIntegerCube.size := by
    change 0 < 3 ^ U.scale
    positivity
  rw [U.latticeVolume_eq_size_pow]
  refine (card_cubeLayer_div_le _ hs _).trans ?_
  push_cast
  rw [U.cast_size_toIntegerCube, div_pow, one_pow]
  have hpow : (3 : ℝ) ^ U.scale = 3 ^ n * 3 ^ (U.scale - n) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [hpow]
  have hpos : (0 : ℝ) < 3 ^ n := by positivity
  have hlarge : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have hcount : 2 * (d : ℝ) * (3 ^ n + 1) ≤ 4 * (d : ℝ) * 3 ^ n := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hlarge)]
  rw [mul_one_div, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ hpos).2 hcount

end Rigidity.Percolation
