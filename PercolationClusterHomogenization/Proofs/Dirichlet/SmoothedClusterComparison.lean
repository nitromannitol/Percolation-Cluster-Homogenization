import PercolationClusterHomogenization.Proofs.Dirichlet.ClusterCollarComparison
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPropSixOne

/-!
# Cluster comparison with a smoothed lattice trace
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- A multiplicative comparison with coefficient within one half of one
implies a comparison with a purely additive error. -/
theorem le_add_loss_of_mul_le {E H δ ρ : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1 / 2) (h : (1 - ρ) * E ≤ H + δ) :
    E ≤ H + δ + 2 * ρ * (H + δ) := by
  have hE : E ≤ 2 * (H + δ) := by
    by_cases hE : 0 ≤ E
    · linarith only [h, mul_le_mul_of_nonneg_right hρ₁ hE]
    · linarith only [hE, hH, hδ]
  linarith only [h, mul_le_mul_of_nonneg_left hE hρ₀]

/-- Comparing with a trial function and cutting it off to the original trace
gives an (L^2) error bound. The hypotheses are precisely the whole-cube
energy errors and the energy and mass in the cutoff layer. -/
theorem sum_sq_cluster_sub_le_of_cutoff_trial {m : ℕ}
    {σ P : ℝ} (hP : 0 ≤ P)
    (hpoincare : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧
        (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω ⟨m, 0⟩, f x ^ 2 ≤
        P * ∑ z ∈ crossingClusterVertices ω ⟨m, 0⟩, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices ω ⟨m, 0⟩ ∧ (openGraph ω).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0))
    {r : ℕ} (hr : 0 < r) {ξ : ℝ} (hξ : 0 < ξ) {u v w : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u x) ∈ cubeHarmonic ω ⟨m, 0⟩)
    {δ₁ δ₂ D₁ D₂ L : ℝ} :
    let U : TriadicCube d := ⟨m, 0⟩
    let Q := U.toIntegerCube
    let C := crossingClusterVertices ω U
    let c := cubeCond ω U
    let S := C ∩ cubeLayer Q (r + 1)
    let E := innerEdgeEnergy (constCond fun _ => σ) Q w
    E ≤ innerEdgeEnergy c Q u + δ₁ →
    innerEdgeEnergy c Q v ≤ E + δ₂ →
    (∑ x ∈ C, (v x - w x) ^ 2) ≤ D₁ →
    (∑ x ∈ S, (u x - w x) ^ 2) ≤ D₂ →
    edgeEnergy (innerCond c Q) S u ≤ L →
    ∑ x ∈ C, (u x - w x) ^ 2 ≤
      2 * P * (δ₁ + δ₂ + ξ * (E + δ₂) + (1 + ξ) * L +
        2 * (1 + 1 / ξ) * (d : ℝ) / (r : ℝ) ^ 2 * (D₁ + D₂)) + 4 * (D₁ + D₂) := by
  dsimp only
  intro hE htrial hD₁ hD₂ hL
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := U.toIntegerCube
  let C := crossingClusterVertices ω U
  let c := cubeCond ω U
  let S := C ∩ cubeLayer Q (r + 1)
  let E := innerEdgeEnergy (constCond fun _ => σ) Q w
  let v' := patch (cubeCutoff Q r) v u
  let B := (1 + 1 / ξ) * (d : ℝ) / (r : ℝ) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₁' : ∑ x ∈ S, (v x - w x) ^ 2 ≤ D₁ :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      (fun _ _ _ => sq_nonneg _)).trans hD₁
  have hdiff : ∑ x ∈ S, (v x - u x) ^ 2 ≤ 2 * (D₁ + D₂) := by
    calc
      _ ≤ ∑ x ∈ S, (2 * (v x - w x) ^ 2 + 2 * (u x - w x) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith only [sq_nonneg ((v x - w x) + (u x - w x))]
      _ = 2 * ((∑ x ∈ S, (v x - w x) ^ 2) + ∑ x ∈ S, (u x - w x) ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hD₁' hD₂) (by norm_num)
  have hV : ∀ x ∈ C, x ∉ cubeInterior Q → v' x = u x := fun x _ hx =>
    patch_cubeCutoff_eq_on_cluster_boundary U r v u hx
  have henergy := innerEdgeEnergy_cubeCond_patch_le (ω := ω) U hr v u hξ
  have hlead : 0 ≤ 1 + ξ := by linarith
  have hEt : innerEdgeEnergy c Q v' ≤ E +
      (δ₂ + ξ * (E + δ₂) + (1 + ξ) * L + 2 * B * (D₁ + D₂)) := by
    change innerEdgeEnergy c Q v' ≤ (1 + ξ) * innerEdgeEnergy c Q v +
      (1 + ξ) * edgeEnergy (innerCond c Q) S u + B * ∑ x ∈ S, (v x - u x) ^ 2 at henergy
    refine henergy.trans ?_
    linarith only [mul_le_mul_of_nonneg_left htrial hlead,
      mul_le_mul_of_nonneg_left hL hlead, mul_le_mul_of_nonneg_left hdiff hB]
  have hmass : ∑ x ∈ C, (v' x - w x) ^ 2 ≤ 2 * (D₁ + D₂) := by
    have h := sum_sq_cluster_patch_cubeCutoff_sub_le (ω := ω) U hr v u w
    linarith only [h, hD₁, hD₂]
  have hclose := cube_sum_sq_sub_comparison_le_of_poincare hP hpoincare hu hV hE hEt hmass
  refine hclose.trans_eq ?_
  dsimp only [B]
  ring

end Rigidity.Dirichlet
