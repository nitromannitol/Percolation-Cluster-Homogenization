import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationCubes

/-!
# L² error on a crossing cube
-/

open Finset LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

namespace Rigidity.Proofs.Regularity

variable {d : ℕ} {ω : Configuration d}

/-- The norm of a function on a crossing cluster follows from an unnormalized square-sum
bound on the containing lattice cube. -/
theorem clusterCubeL2_le_of_sum_sq_le (m : ℕ) (u : Vertex d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, u x ^ 2 ≤
      ((3 : ℝ) ^ m) ^ d * M ^ 2) :
    clusterCubeL2 ω m u ≤ M := by
  rw [clusterCubeL2, Real.sqrt_le_left hM, div_le_iff₀ (by positivity)]
  refine ((sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _).trans h).trans_eq
    (mul_comm _ _)
  exact Finset.filter_subset _ _

/-- A pointwise bound on a crossing cluster controls its ambient-volume-normalized norm. -/
theorem clusterCubeL2_le_of_abs_le (m : ℕ) (u : Vertex d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ crossingClusterVertices ω ⟨m, 0⟩, |u x| ≤ M) :
    clusterCubeL2 ω m u ≤ M := by
  let U : TriadicCube d := ⟨m, 0⟩
  let D := crossingClusterVertices ω U
  have hCard : (D.card : ℝ) ≤ ((3 : ℝ) ^ m) ^ d := by
    have h := card_le_card (show D ⊆ U.toIntegerCube.vertices from filter_subset _ _)
    have h' : (D.card : ℝ) ≤ U.toIntegerCube.vertices.card := by exact_mod_cast h
    rw [IntegerCube.card_vertices_eq, Nat.cast_pow] at h'
    exact h'.trans_eq (by
      change ((↑((3 : ℕ) ^ m) : ℝ)) ^ d = _
      push_cast
      rfl)
  rw [clusterCubeL2, Real.sqrt_le_left hM, div_le_iff₀ (by positivity)]
  calc
    ∑ x ∈ D, u x ^ 2 ≤ ∑ _x ∈ D, M ^ 2 := sum_le_sum fun x hx => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) _
    _ = (D.card : ℝ) * M ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((3 : ℝ) ^ m) ^ d * M ^ 2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- The cluster approximation, the whole-cube trace comparison, and the lattice-to-continuum
basis comparison add in the same normalization. -/
theorem clusterCubeL2_sub_le_of_dirichlet_errors (m : ℕ) (u v f g : Vertex d → ℝ)
    {A B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hApprox : clusterCubeL2 ω m (u - v) ≤ A)
    (hBoundary : ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, (v x - f x) ^ 2 ≤
      ((3 : ℝ) ^ m) ^ d * B ^ 2)
    (hBasis : ∀ x ∈ crossingClusterVertices ω ⟨m, 0⟩, |f x - g x| ≤ C) :
    clusterCubeL2 ω m (u - g) ≤ A + B + C := by
  have h₁ := clusterCubeL2_le_of_sum_sq_le (ω := ω) m (v - f) hB hBoundary
  have h₂ := clusterCubeL2_le_of_abs_le (ω := ω) m (f - g) hC hBasis
  have he₁ : u - f = (u - v) + (v - f) := by abel
  have he₂ : u - g = (u - f) + (f - g) := by abel
  have h₃ := clusterCubeL2_add_le ω m (u - v) (v - f)
  have h₄ := clusterCubeL2_add_le ω m (u - f) (f - g)
  change clusterCubeL2 ω m ((u - v) + (v - f)) ≤ _ at h₃
  change clusterCubeL2 ω m ((u - f) + (f - g)) ≤ _ at h₄
  rw [← he₁] at h₃
  rw [he₂]
  exact h₄.trans (add_le_add (h₃.trans (add_le_add hApprox h₁)) h₂)

end Rigidity.Proofs.Regularity
