import PercolationClusterHomogenization.Proofs.Dirichlet.CutoffComparisonRate

/-!
# Comparing with the solution of the smoothed Dirichlet problem
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- An arbitrary lattice datum with small smoothing mismatch on the cluster and
small residual gradient in the cutoff layer gives the same squared-error bound
as the cutoff comparison. -/
theorem sum_sq_cluster_sub_dirichletSolution_le_of_small_errors {m : ℕ}
    {σ P₀ E₀ Z η : ℝ} (hP₀ : 0 ≤ P₀) (hE₀ : 0 ≤ E₀) (hZ : 0 ≤ Z)
    (hη : 0 < η) (hη₁ : η ≤ 1)
    (hpoincare : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧
        (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩, f x ^ 2 ≤
        (P₀ * ((3 : ℝ) ^ m) ^ 2) * ∑ z ∈ crossingClusterVertices ω ⟨m, 0⟩, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧
            (openGraph ω).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0))
    {r : ℕ} (hr : 0 < r) (hrL : (r : ℝ) ≤ (3 : ℝ) ^ m) {u v f : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x) ∈ cubeHarmonic ω ⟨m, 0⟩) :
    let U : TriadicCube d := ⟨m, 0⟩
    let Q := U.toIntegerCube
    let C := crossingClusterVertices ω U
    let c := cubeCond ω U
    let S := C ∩ cubeLayer Q (r + 1)
    let w := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) f
    let E := innerEdgeEnergy (constCond fun _ => σ) Q w
    E ≤ E₀ * Z →
    E ≤ innerEdgeEnergy c Q u + Z * η →
    innerEdgeEnergy c Q v ≤ E + Z * η →
    (∑ x ∈ C, (v x - w x) ^ 2) ≤ (r : ℝ) ^ 2 * Z * η ^ 2 / 3 →
    (∑ x ∈ C, (u x - f x) ^ 2) ≤ (r : ℝ) ^ 2 * Z * η ^ 2 / 6 →
    48 * (d : ℝ) * (∑ x ∈ cubeLayer Q (r + 1), ∑ j : Fin d,
      ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2) ≤ Z * η ^ 2 →
    edgeEnergy (innerCond c Q) S u ≤ Z * η →
    ∑ x ∈ C, (u x - w x) ^ 2 ≤
      (2 * P₀ * (E₀ + 5 + 4 * d) + 4) * ((3 : ℝ) ^ m) ^ 2 * Z * η := by
  dsimp only
  intro hE hEu hEv hdiff hsmooth hgrad hlayer
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := U.toIntegerCube
  let C := crossingClusterVertices ω U
  let S := C ∩ cubeLayer Q (r + 1)
  let w := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) f
  let A := ∑ x ∈ cubeLayer Q (r + 1), ∑ j : Fin d,
    ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2
  let D := (r : ℝ) ^ 2 * Z * η ^ 2
  have htrace (x : Vertex d) (hx : x ∉ cubeInterior Q) : f x = w x :=
    (dirichletSolution_eq_of_not_mem _ _ _ hx).symm
  have hS := sum_sq_cluster_layer_sub_le_of_trace (ω := ω) U (r + 1) u f w htrace
  have hS' : ∑ x ∈ S, (u x - f x) ^ 2 ≤ D / 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => sq_nonneg _)).trans hsmooth
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoeff : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
      (show 0 ≤ 3 * (r : ℝ) + 1 by linarith)]
  have hmass : (∑ x ∈ C, (v x - w x) ^ 2) + (∑ x ∈ S, (u x - w x) ^ 2) ≤ D := by
    change _ ≤ D / 3 at hdiff
    change 48 * (d : ℝ) * A ≤ Z * η ^ 2 at hgrad
    change (∑ x ∈ S, (u x - w x) ^ 2) ≤
      2 * (∑ x ∈ S, (u x - f x) ^ 2) + 2 * (2 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * A) at hS
    have h₁ := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ 4 * (d : ℝ) * A by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ (r : ℝ) ^ 2 / 3 by positivity)
    dsimp only [D] at hdiff hS' ⊢
    linarith only [hdiff, hS', hS, h₁, h₂]
  exact sum_sq_cluster_sub_le_of_small_cutoff_errors (by positivity) hE₀ hZ hη hη₁ le_rfl
    hpoincare hr hrL hu hE hEu hEv hmass hlayer

end Rigidity.Dirichlet
