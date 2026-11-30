import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedClusterComparison

/-!
# The rate of the cutoff comparison
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- When the comparison costs are small relative to quadratic energy, choosing the same
small parameter in the cutoff Young inequality gives a small squared error. -/
theorem sum_sq_cluster_sub_le_of_small_cutoff_errors {m : ℕ}
    {σ P P₀ E₀ L Z η : ℝ} (hP : 0 ≤ P) (hE₀ : 0 ≤ E₀)
    (hZ : 0 ≤ Z) (hη : 0 < η) (hη₁ : η ≤ 1) (hPL : P ≤ P₀ * L ^ 2)
    (hpoincare : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧
        (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩, f x ^ 2 ≤
        P * ∑ z ∈ crossingClusterVertices ω ⟨m, 0⟩, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧ (openGraph ω).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0))
    {r : ℕ} (hr : 0 < r) (hrL : (r : ℝ) ≤ L) {u v w : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x) ∈ cubeHarmonic ω ⟨m, 0⟩) :
    let U : TriadicCube d := ⟨m, 0⟩
    let Q := U.toIntegerCube
    let C := crossingClusterVertices ω U
    let c := cubeCond ω U
    let S := C ∩ cubeLayer Q (r + 1)
    let E := innerEdgeEnergy (constCond fun _ => σ) Q w
    E ≤ E₀ * Z →
    E ≤ innerEdgeEnergy c Q u + Z * η →
    innerEdgeEnergy c Q v ≤ E + Z * η →
    (∑ x ∈ C, (v x - w x) ^ 2) + (∑ x ∈ S, (u x - w x) ^ 2) ≤ (r : ℝ) ^ 2 * Z * η ^ 2 →
    edgeEnergy (innerCond c Q) S u ≤ Z * η →
    ∑ x ∈ C, (u x - w x) ^ 2 ≤ (2 * P₀ * (E₀ + 5 + 4 * d) + 4) * L ^ 2 * Z * η := by
  dsimp only
  intro hE henergy htrial hmass hlayer
  let C := crossingClusterVertices ω ⟨m, 0⟩
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  let S := C ∩ cubeLayer Q (r + 1)
  let E := innerEdgeEnergy (constCond fun _ => σ) Q w
  let D₁ : ℝ := ∑ x ∈ C, (v x - w x) ^ 2
  let D₂ : ℝ := ∑ x ∈ S, (u x - w x) ^ 2
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hη₁) hη.le]
  have hcomp := sum_sq_cluster_sub_le_of_cutoff_trial hP hpoincare hr hη hu
    henergy htrial (show D₁ ≤ D₁ from le_rfl) (show D₂ ≤ D₂ from le_rfl) hlayer
  have hbound : η * (E + Z * η) ≤ (E₀ + 1) * (Z * η) := by
    have h := mul_le_mul_of_nonneg_left hE hη.le
    have h₂ := mul_le_mul_of_nonneg_left hηsq hZ
    linarith only [h, h₂]
  have hcollar : (1 + η) * (Z * η) ≤ 2 * (Z * η) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcut : 2 * (1 + 1 / η) * (d : ℝ) / (r : ℝ) ^ 2 * (D₁ + D₂) ≤
      4 * (d : ℝ) * (Z * η) := by
    refine (mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2 * (1 + 1 / η) * (d : ℝ) /
      (r : ℝ) ^ 2 by positivity)).trans ?_
    have he : 2 * (1 + 1 / η) * (d : ℝ) / (r : ℝ) ^ 2 * ((r : ℝ) ^ 2 * Z * η ^ 2) =
        2 * (d : ℝ) * Z * (η ^ 2 + η) := by field_simp
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hηsq (show 0 ≤ 2 * (d : ℝ) * Z by positivity)]
  have hD : D₁ + D₂ ≤ L ^ 2 * Z * η := by
    exact hmass.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr'.le hrL 2) hZ)
      hηsq (sq_nonneg _) (by positivity))
  have he : Z * η + Z * η + η * (E + Z * η) + (1 + η) * (Z * η) +
      2 * (1 + 1 / η) * (d : ℝ) / (r : ℝ) ^ 2 * (D₁ + D₂) ≤
        (E₀ + 5 + 4 * d) * (Z * η) := by
    linarith only [hbound, hcollar, hcut]
  have hcoef : 0 ≤ (E₀ + 5 + 4 * (d : ℝ)) * (Z * η) := by positivity
  refine hcomp.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * P by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hPL hcoef
  linarith only [h₁, h₂, hD]

end Rigidity.Dirichlet
