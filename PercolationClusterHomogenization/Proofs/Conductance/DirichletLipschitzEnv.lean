import PercolationClusterHomogenization.Proofs.Conductance.DirichletBoundedEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterGradientNorm

/-!
# The energy of a weighted cluster Dirichlet solution with Lipschitz datum

The weighted version of `cubeForm_le_of_lipschitz_datum` of `ClusterGradientNorm`: the harmonic
extension minimizes the weighted energy, the conductances are at most `1` and the lattice degree is
at most `2d`, so the energy is at most `d Λ² |C_*(U)|`, as for unit conductances.
-/

namespace Rigidity.Conductance

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted energy of a crossing-cluster solution with Lipschitz datum, counted with the
number of vertices of the cluster. -/
theorem envForm_le_card_mul_of_lipschitz_datum {a : Environment d lam} (m : ℕ)
    (u f : Vertex d → ℝ) {Λ : ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val) ∈
      envCubeHarmonic a ⟨m, 0⟩)
    (huf : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val - f x.val) ∈
      envCubeZeroBoundary a ⟨m, 0⟩)
    (hf : ∀ x ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
      ∀ y ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
        (openGraph (openEdges a)).Adj x y → |f x - f y| ≤ Λ) :
    envForm a (crossingClusterVertices (openEdges a) ⟨m, 0⟩) (fun x => u x.val)
        (fun x => u x.val) ≤
      ((crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d)).card : ℝ) *
        (d * Λ ^ 2) := by
  let D := crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d)
  have hE := envForm_self_le_of_eq_on_boundary (a := a) hu huf
  refine hE.trans ?_
  rw [envForm_apply]
  have hpt (x : ↥D) : ∑ y : ↥D, ((f x.1 - f y.1) * edgeConductance a x.1 y.1 *
      (f x.1 - f y.1)) ≤ 2 * (d * Λ ^ 2) := by
    let N := (openGraph (openEdges a)).neighborFinset x.1
    have hterm (y : ↥D) : (f x.1 - f y.1) * edgeConductance a x.1 y.1 * (f x.1 - f y.1) ≤
        if (openGraph (openEdges a)).Adj x.1 y.1 then Λ ^ 2 else 0 := by
      by_cases hadj : (openGraph (openEdges a)).Adj x.1 y.1
      · rw [if_pos hadj]
        have hc := edgeConductance_mem_Icc a x.1 y.1
        have hsq : (f x.1 - f y.1) ^ 2 ≤ Λ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf x.1 x.2 y.1 y.2 hadj) _
        calc (f x.1 - f y.1) * edgeConductance a x.1 y.1 * (f x.1 - f y.1)
            = edgeConductance a x.1 y.1 * (f x.1 - f y.1) ^ 2 := by ring
          _ ≤ 1 * Λ ^ 2 := mul_le_mul hc.2 hsq (sq_nonneg _) zero_le_one
          _ = Λ ^ 2 := one_mul _
      · rw [if_neg hadj, edgeConductance_eq_ite_openGraph, if_neg hadj]
        simp
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [Finset.sum_coe_sort D (fun y => if (openGraph (openEdges a)).Adj x.1 y then Λ ^ 2 else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hCard :
        (((D.filter fun y => (openGraph (openEdges a)).Adj x.1 y).card : ℕ) : ℝ) ≤ 2 * d := by
      have hsub : D.filter (fun y => (openGraph (openEdges a)).Adj x.1 y) ⊆ N := fun y hy =>
        (SimpleGraph.mem_neighborFinset _ _ _).2 (Finset.mem_filter.1 hy).2
      have hle := (Finset.card_le_card hsub).trans (show N.card ≤ 2 * d by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact openGraph_degree_le (openEdges a) x.1)
      exact_mod_cast hle
    nlinarith only [mul_le_mul_of_nonneg_right hCard (sq_nonneg Λ)]
  calc (1 / 2 : ℝ) * ∑ x : ↥D, ∑ y : ↥D, ((f x.1 - f y.1) * edgeConductance a x.1 y.1 *
        (f x.1 - f y.1))
      ≤ (1 / 2 : ℝ) * ∑ _x : ↥D, 2 * (d * Λ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by norm_num)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring

/-- The weighted Dirichlet energy of a crossing-cluster solution with Lipschitz datum. -/
theorem envForm_le_of_lipschitz_datum {a : Environment d lam} (m : ℕ) (u f : Vertex d → ℝ)
    {Λ : ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val) ∈
      envCubeHarmonic a ⟨m, 0⟩)
    (huf : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x.val - f x.val) ∈
      envCubeZeroBoundary a ⟨m, 0⟩)
    (hf : ∀ x ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
      ∀ y ∈ crossingClusterVertices (openEdges a) (⟨m, 0⟩ : TriadicCube d),
        (openGraph (openEdges a)).Adj x y → |f x - f y| ≤ Λ) :
    envForm a (crossingClusterVertices (openEdges a) ⟨m, 0⟩) (fun x => u x.val)
        (fun x => u x.val) ≤
      (d : ℝ) * Λ ^ 2 * ((3 : ℝ) ^ m) ^ d := by
  let U : TriadicCube d := ⟨m, 0⟩
  let D := crossingClusterVertices (openEdges a) U
  let c : ℝ := d * Λ ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hCard : (D.card : ℝ) ≤ ((3 : ℝ) ^ m) ^ d := by
    have h := card_le_card (show D ⊆ U.toIntegerCube.vertices from filter_subset _ _)
    have h' : (D.card : ℝ) ≤ U.toIntegerCube.vertices.card := by exact_mod_cast h
    rwa [IntegerCube.card_vertices_eq, Nat.cast_pow, U.cast_size_toIntegerCube] at h'
  exact (envForm_le_card_mul_of_lipschitz_datum m u f hu huf hf).trans
    ((mul_le_mul_of_nonneg_right hCard hc).trans_eq (by dsimp [c]; ring))

end Rigidity.Conductance
