import PercolationClusterHomogenization.Proofs.Dirichlet.GridTiles
import PercolationClusterHomogenization.Proofs.Cluster.GeneralInnerCube

/-!
# The domains of the moving averages
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ}

/-- Enlarging the side of a cube at its corner contains all the translated samples. -/
theorem cornerCube_subset_enlarge_of_mem (Q : IntegerCube d) (N : ℕ)
    {x : Vertex d} (hx : x ∈ Q.vertices) :
    (cornerCube x N).vertices ⊆ (cornerCube Q.corner (Q.size + N)).vertices := by
  intro y hy
  rw [IntegerCube.mem_vertices] at hx hy ⊢
  intro i
  have h₁ := hx i
  have h₂ := hy i
  simp only [cornerCube, Nat.cast_add] at h₂ ⊢
  omega

private theorem origin_succ_corner (m : ℕ) (j : Fin d) :
    (⟨m + 1, 0⟩ : TriadicCube d).toIntegerCube.corner j =
      (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner j - (3 : ℕ) ^ m := by
  simp only [TriadicCube.toIntegerCube, TriadicCube.side, Pi.zero_apply, mul_zero, zero_sub, pow_succ]
  push_cast
  omega

/-- The target cube is far enough from the boundary of its parent for the tile
test of each translated sample. -/
theorem origin_vertices_subset_parent_trim_core {m N : ℕ} (hN : N + 2 ≤ 3 ^ m) :
    let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
    let U := (⟨m + 1, 0⟩ : TriadicCube d).toIntegerCube
    Q.vertices ⊆ (trimCube U N).vertices \ cubeLayer (trimCube U N) 1 := by
  dsimp only
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  let U := (⟨m + 1, 0⟩ : TriadicCube d).toIntegerCube
  have hQ : Q.size = 3 ^ m := rfl
  have hU : U.size = 3 ^ m * 3 := by change 3 ^ (m + 1) = _; rw [pow_succ]
  intro x hx
  have hcoord (i : Fin d) := (IntegerCube.mem_vertices _ x).1 hx i
  have hsize : ((trimCube U N).size : ℤ) = (3 : ℕ) ^ m * 3 - (N : ℤ) := by
    have hNU : N ≤ U.size := by rw [hU]; omega
    change ((U.size - N : ℕ) : ℤ) = _
    rw [Nat.cast_sub hNU, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hc (i : Fin d) : (trimCube U N).corner i + 1 ≤ x i ∧
      x i + 1 < (trimCube U N).corner i + (trimCube U N).size := by
    have hh := hcoord i
    change Q.corner i ≤ x i ∧ x i < Q.corner i + Q.size at hh
    rw [hQ] at hh
    have hO : (trimCube U N).corner i = Q.corner i - ((3 : ℕ) ^ m : ℤ) := origin_succ_corner m i
    rw [hO, hsize]
    have hNZ : (N : ℤ) + 2 ≤ ((3 : ℕ) ^ m : ℤ) := by exact_mod_cast hN
    omega
  refine Finset.mem_sdiff.2 ⟨(IntegerCube.mem_vertices _ _).2 (fun i => ?_), ?_⟩
  · change (trimCube U N).corner i ≤ x i ∧
      x i < (trimCube U N).corner i + (trimCube U N).size
    obtain ⟨hl, hr⟩ := hc i
    omega
  · rintro h
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.1 h
    change x i < (trimCube U N).corner i + 1 ∨
      (trimCube U N).corner i + (trimCube U N).size ≤ x i + 1 at hi
    obtain ⟨hl, hr⟩ := hc i
    omega

/-- The starting vertices and positive-edge endpoints of all samples are interior to the parent. -/
theorem enlarged_origin_mem_parent_interior {m N : ℕ} (hN : N + 2 ≤ 3 ^ m) :
    let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
    let U := (⟨m + 1, 0⟩ : TriadicCube d).toIntegerCube
    ∀ y ∈ (cornerCube Q.corner (Q.size + N)).vertices,
      y ∈ cubeInterior U ∧ ∀ j : Fin d, y + unit j ∈ cubeInterior U := by
  dsimp only
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  let U := (⟨m + 1, 0⟩ : TriadicCube d).toIntegerCube
  have hQ : Q.size = 3 ^ m := rfl
  have hU : U.size = 3 ^ m * 3 := by change 3 ^ (m + 1) = _; rw [pow_succ]
  intro y hy
  have hN' : (N : ℤ) + 2 ≤ ((3 : ℕ) ^ m : ℤ) := by exact_mod_cast hN
  have hc (i : Fin d) : U.corner i + 1 ≤ y i ∧ y i + 3 ≤ U.corner i + U.size := by
    have hh := (IntegerCube.mem_vertices _ y).1 hy i
    change Q.corner i ≤ y i ∧ y i < Q.corner i + ((Q.size + N : ℕ) : ℤ) at hh
    rw [hQ, Nat.cast_add] at hh
    rw [hU, Nat.cast_mul, Nat.cast_ofNat]
    have hO : U.corner i = Q.corner i - ((3 : ℕ) ^ m : ℤ) := origin_succ_corner m i
    rw [hO]
    omega
  have hint {z : Vertex d} (hz : ∀ i, U.corner i + 1 ≤ z i ∧ z i + 2 ≤ U.corner i + U.size) :
      z ∈ cubeInterior U :=
    Finset.mem_filter.2 ⟨(IntegerCube.mem_vertices _ _).2 (fun i => by have := hz i; omega), hz⟩
  refine ⟨hint (fun i => by have := hc i; omega), fun j => hint (fun i => ?_)⟩
  have := hc i
  rw [add_unit_apply]
  split_ifs <;> omega

/-- The extra sites in the enlarged sample and in the layer occupy at most
a fixed multiple of the layer and enlargement widths times the face area. -/
theorem card_enlarged_sdiff_core_le {Q : IntegerCube d} {N : ℕ} (hN : N ≤ Q.size) (r : ℕ) :
    (((cornerCube Q.corner (Q.size + N)).vertices \ (Q.vertices \ cubeLayer Q r)).card : ℝ) ≤
      (d : ℝ) * (2 ^ (d - 1) * N + 2 * r) * (Q.size : ℝ) ^ (d - 1) := by
  let B := (cornerCube Q.corner (Q.size + N)).vertices
  have hQB : Q.vertices ⊆ B := by
    intro x hx
    rw [IntegerCube.mem_vertices] at hx
    change x ∈ (cornerCube Q.corner (Q.size + N)).vertices
    rw [IntegerCube.mem_vertices]
    intro i
    have h := hx i
    simp only [cornerCube, Nat.cast_add]
    omega
  have hB : (B.card : ℝ) = ((Q.size : ℝ) + N) ^ d := by
    dsimp [B]
    rw [card_vertices]
    simp only [cornerCube, Nat.cast_pow, Nat.cast_add]
  have hQ : (Q.vertices.card : ℝ) = (Q.size : ℝ) ^ d := by rw [card_vertices, Nat.cast_pow]
  have hcore : Q.vertices \ cubeLayer Q r ⊆ B := Finset.sdiff_subset.trans hQB
  change ((B \ (Q.vertices \ cubeLayer Q r)).card : ℝ) ≤ _
  rw [Finset.card_sdiff_of_subset hcore, Nat.cast_sub (Finset.card_le_card hcore),
    Finset.card_sdiff_of_subset (cubeLayer_subset _ _),
    Nat.cast_sub (Finset.card_le_card (cubeLayer_subset _ _)), hB, hQ]
  have hN' : (N : ℝ) ≤ Q.size := by exact_mod_cast hN
  have h₀ : (0 : ℝ) ≤ (Q.size : ℝ) := Nat.cast_nonneg _
  have h₁ : (0 : ℝ) ≤ (Q.size : ℝ) + N := by positivity
  have h₂ : (Q.size : ℝ) ≤ (Q.size : ℝ) + N := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hpow := abs_pow_sub_pow_le ((Q.size : ℝ) + N) (Q.size : ℝ) d
  rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h₀ h₂ d)), add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg h₁, abs_of_nonneg h₀, max_eq_left h₂] at hpow
  have hp := pow_le_pow_left₀ h₁ (show (Q.size : ℝ) + N ≤ 2 * Q.size by linarith) (d - 1)
  rw [mul_pow] at hp
  have hpow' := hpow.trans (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (N : ℝ) * (d : ℝ) by positivity))
  have hL : ((cubeLayer Q r).card : ℝ) ≤ 2 * d * r * (Q.size : ℝ) ^ (d - 1) := by
    exact_mod_cast card_cubeLayer_le Q r
  linarith only [hpow', hL]

/-- The moving sample set stays inside the part of the parent that can be
covered by scale-`j` cubes with their triples also inside the parent. -/
theorem enlarged_origin_subset_innerCube {j N : ℕ} (hN : N ≤ 3 ^ j) :
    let Q := (⟨j + 1, 0⟩ : TriadicCube d).toIntegerCube
    let U : TriadicCube d := ⟨j + 2, 0⟩
    (cornerCube Q.corner (Q.size + N)).vertices ⊆ (innerCube U j).vertices := by
  dsimp only
  let Q := (⟨j + 1, 0⟩ : TriadicCube d).toIntegerCube
  let U : TriadicCube d := ⟨j + 2, 0⟩
  have hN' : (N : ℤ) ≤ (3 : ℤ) ^ j := by exact_mod_cast hN
  have hQ : (Q.size : ℤ) = 3 * (3 : ℤ) ^ j := by
    change (((3 ^ (j + 1) : ℕ) : ℤ)) = _
    push_cast
    rw [pow_succ']
  have hU : (3 : ℤ) ^ U.scale = 9 * (3 : ℤ) ^ j := by
    change (3 : ℤ) ^ (j + 2) = _
    rw [pow_add]
    ring
  have hsize := cast_innerCube_size (V := U) (show j < U.scale by dsimp [U]; omega)
  intro x hx
  rw [IntegerCube.mem_vertices]
  intro i
  have hx' := (IntegerCube.mem_vertices _ x).1 hx i
  change Q.corner i ≤ x i ∧ x i < Q.corner i + ((Q.size + N : ℕ) : ℤ) at hx'
  rw [Nat.cast_add, hQ] at hx'
  have hc : U.toIntegerCube.corner i = Q.corner i - 3 * (3 : ℤ) ^ j := by
    have h := origin_succ_corner (j + 1) i
    change U.toIntegerCube.corner i = Q.corner i - (((3 ^ (j + 1) : ℕ) : ℤ)) at h
    rw [show (((3 ^ (j + 1) : ℕ) : ℤ)) = (Q.size : ℤ) from rfl, hQ] at h
    exact h
  change U.toIntegerCube.corner i + (3 : ℕ) ^ j ≤ x i ∧
    x i < U.toIntegerCube.corner i + (3 : ℕ) ^ j + ((innerCube U j).size : ℤ)
  rw [hsize, hc, hU]
  push_cast
  have h3 : (0 : ℤ) < 3 ^ j := by positivity
  omega

end Rigidity.Dirichlet
