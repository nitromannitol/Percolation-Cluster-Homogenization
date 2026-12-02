import PercolationClusterHomogenization.Proofs.Dirichlet.SubcubeMuTest

/-!
# Energy of a moving-average slope

Testing the tile energies against the slope of a moving average bounds its pointwise
quadratic energy. The difference between the full slope and the average of the tile
slopes enters as a separate squared error.
-/

namespace Rigidity.Dirichlet

open Finset

/-- Summing the tile tests and using Young's inequality leaves a slope energy coefficient
that approaches one as the tile convergence error and the Young parameter tend to zero. -/
theorem mesoscopic_slope_energy_le_of_mu_test {ι : Type*} {d : ℕ}
    (S : Finset ι) (a p : Fin d → ℝ) (G : ι → Fin d → ℝ)
    (μ E : ι → ℝ) {V W A δ ξ : ℝ} (hV : 0 < V) (hW : 0 < W)
    (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, a j ≤ A) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hξ : 0 < ξ)
    (hvol : (S.card : ℝ) * W ≤ V)
    (htest : ∀ i ∈ S, μ i ≤ E i / W / 2 - ∑ j, a j * p j * G i j)
    (hconv : ∀ i ∈ S, -(∑ j, a j * (p j) ^ 2) / 2 - δ * ∑ j, (a j * p j) ^ 2 ≤ μ i) :
    (1 - 2 * δ * A - ξ) * (∑ j, a j * (p j) ^ 2) ≤
      (∑ i ∈ S, E i) / V +
        (∑ j, a j * (p j - (∑ i ∈ S, W * G i j) / V) ^ 2) / ξ := by
  let F := ∑ j, a j * (p j) ^ 2
  let J (j : Fin d) := p j - (∑ i ∈ S, W * G i j) / V
  have hF : 0 ≤ F := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _)
  have hAδ : 0 ≤ δ * A := mul_nonneg hδ hA
  have hnorm : (∑ j, (a j * p j) ^ 2) ≤ A * F := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_right (ha' j) (mul_nonneg (ha j) (sq_nonneg (p j)))
    nlinarith only [h]
  have hone (i : ι) (hi : i ∈ S) :
      2 * W * (∑ j, a j * p j * G i j) ≤ E i + W * ((1 + 2 * δ * A) * F) := by
    have hc := (hconv i hi).trans (htest i hi)
    have h := mul_le_mul_of_nonneg_left hnorm hδ
    have h' : 2 * (∑ j, a j * p j * G i j) ≤ E i / W + (1 + 2 * δ * A) * F := by
      linarith only [hc, h]
    have h'' := mul_le_mul_of_nonneg_left h' hW.le
    rw [mul_add, mul_div_cancel₀ _ hW.ne'] at h''
    linarith only [h'']
  have hswap :
      ∑ i ∈ S, 2 * W * (∑ j, a j * p j * G i j) =
        ∑ j, 2 * (a j * p j) * (∑ i ∈ S, W * G i j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hC : 0 ≤ (1 + 2 * δ * A) * F := mul_nonneg (by linarith only [hAδ]) hF
  have htotal := Finset.sum_le_sum hone
  rw [hswap, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htotal
  have hcard := mul_le_mul_of_nonneg_right hvol hC
  have htotal' : ∑ j, 2 * (a j * p j) * (∑ i ∈ S, W * G i j) ≤
      (∑ i ∈ S, E i) + V * ((1 + 2 * δ * A) * F) := by
    linarith only [htotal, hcard]
  have hdecomp :
      (∑ j, 2 * (a j * p j) * (∑ i ∈ S, W * G i j)) / V =
        2 * F - 2 * ∑ j, a j * p j * J j := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp [J]; ring
  have hbase := div_le_div_of_nonneg_right htotal' hV.le
  rw [hdecomp, add_div, mul_div_cancel_left₀ _ hV.ne'] at hbase
  have hyoung (j : Fin d) :
      2 * (a j * p j * J j) ≤ ξ * (a j * (p j) ^ 2) + a j * (J j) ^ 2 / ξ := by
    have heq : ξ * (a j * p j ^ 2) + a j * J j ^ 2 / ξ - 2 * (a j * p j * J j) =
        a j * (ξ * p j - J j) ^ 2 / ξ := by
      field_simp
      ring
    have hnonneg := div_nonneg (mul_nonneg (ha j) (sq_nonneg (ξ * p j - J j))) hξ.le
    linarith only [heq, hnonneg]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin d))) => hyoung j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  change (1 - 2 * δ * A - ξ) * F ≤ (∑ i ∈ S, E i) / V + (∑ j, a j * (J j) ^ 2) / ξ
  linarith only [hbase, hsum]

end Rigidity.Dirichlet
