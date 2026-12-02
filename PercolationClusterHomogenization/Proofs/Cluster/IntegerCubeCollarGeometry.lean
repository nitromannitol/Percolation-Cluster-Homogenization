import PercolationClusterHomogenization.Proofs.Cluster.IntegerCubeTrimTranslation
import PercolationClusterHomogenization.Proofs.Dirichlet.BoundaryLayer
import PercolationClusterHomogenization.Proofs.Dirichlet.CubeStokes

/-!
# Collar geometry of an integer cube

Away from a one-step enlargement of the boundary layer, both endpoints of
a positive lattice edge lie in the triadic trim. The layer has a controlled
fraction of the cube's vertices.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.Dirichlet

variable {d : ℕ}

/-- Off the enlarged layer, both endpoints of a positive unit edge lie in the trim. -/
theorem IntegerCube.mem_triadicTrim_vertices_and_add_unit_of_not_mem_cubeLayer
    (B : IntegerCube d) (n : ℕ) (hsize : 2 * 3 ^ n ≤ B.size)
    {x : Vertex d} (hx : x ∈ B.vertices) (haway : x ∉ cubeLayer B (3 ^ n + 1)) (i : Fin d) :
    x ∈ (B.triadicTrim n).vertices ∧ x + unit i ∈ (B.triadicTrim n).vertices := by
  have hcoord (j : Fin d) :
      B.corner j + ((3 ^ n + 1 : ℕ) : ℤ) ≤ x j ∧
        x j + ((3 ^ n + 1 : ℕ) : ℤ) < B.corner j + B.size := by
    have hj : ¬(x j < B.corner j + ((3 ^ n + 1 : ℕ) : ℤ) ∨
        B.corner j + B.size ≤ x j + ((3 ^ n + 1 : ℕ) : ℤ)) :=
      fun h => haway (Finset.mem_filter.mpr ⟨hx, j, h⟩)
    omega
  rw [IntegerCube.mem_vertices, IntegerCube.mem_vertices]
  have hinside (j : Fin d) (z : ℤ) (hlo : x j ≤ z) (hhi : z ≤ x j + 1) :
      (B.triadicTrim n).corner j ≤ z ∧
        z < (B.triadicTrim n).corner j + (B.triadicTrim n).size := by
    have h := hcoord j
    push_cast at h
    change B.corner j + (3 : ℤ) ^ n ≤ z ∧
      z < B.corner j + (3 : ℤ) ^ n + ((B.size - 2 * 3 ^ n : ℕ) : ℤ)
    rw [Nat.cast_sub hsize]
    push_cast
    omega
  refine ⟨fun j => hinside j (x j) le_rfl (by omega), fun j => ?_⟩
  rw [Rigidity.Dirichlet.add_unit_apply]
  split_ifs <;> apply hinside <;> omega

/-- The fraction of a triadic-sized integer cube in the enlarged layer is at
most `4 d 3^{n-m}`. -/
theorem IntegerCube.card_cubeLayer_pow_add_one_div_le (B : IntegerCube d) {m n : ℕ}
    (hsize : B.size = 3 ^ m) (hn : n ≤ m) :
    ((cubeLayer B (3 ^ n + 1)).card : ℝ) / (B.vertices.card : ℝ) ≤
      4 * (d : ℝ) * ((1 : ℝ) / 3) ^ (m - n) := by
  have hs : 0 < B.size := by rw [hsize]; positivity
  rw [Rigidity.Dirichlet.card_vertices, Nat.cast_pow]
  refine (card_cubeLayer_div_le B hs _).trans ?_
  rw [hsize]
  push_cast
  rw [div_pow, one_pow]
  have hpow : (3 : ℝ) ^ m = 3 ^ n * 3 ^ (m - n) := by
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
