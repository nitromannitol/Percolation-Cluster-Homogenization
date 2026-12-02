import PercolationClusterHomogenization.Proofs.Dirichlet.LayerEnergyBound
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralClusterEdges
import PercolationClusterHomogenization.Proofs.Dirichlet.PropSixOne

/-!
# Energy in the comparison layer
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- Normalized Hölder on a subset for a nonnegative energy density. -/
theorem sum_nonneg_div_le_card_div_rpow_mul {ι : Type*} {S T : Finset ι} (hST : S ⊆ T)
    (e : ι → ℝ) (he : ∀ x, 0 ≤ e x) {q : ℝ} (hq : 1 ≤ q) {V : ℝ} (hV : 0 < V) :
    (∑ x ∈ S, e x) / V ≤
      ((S.card : ℝ) / V) ^ (1 - 1 / q) * ((∑ x ∈ T, e x ^ q) / V) ^ (1 / q) := by
  have h := sum_sq_div_le_card_div_rpow_mul hST (fun x => √(e x))
    (show 2 ≤ 2 * q by linarith) hV
  have hs (x : ι) : |√(e x)| ^ (2 * q) = e x ^ q := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (he x)]
    congr 1
    ring
  have he' : (2 : ℝ) / (2 * q) = 1 / q := by field_simp
  simpa only [Real.sq_sqrt (he _), hs, he'] using h

/-- If two crossing clusters are nested, the energy in a layer of the smaller
cluster is controlled by the larger cluster's energy on the same starting sites. -/
theorem edgeEnergy_cluster_layer_le_sum_cubeEnergy {U T : TriadicCube d}
    (hTU : crossingClusterVertices ω T ⊆ crossingClusterVertices ω U)
    (u : Vertex d → ℝ) (r : ℕ) :
    edgeEnergy (innerCond (cubeCond ω T) T.toIntegerCube)
      (crossingClusterVertices ω T ∩ cubeLayer T.toIntegerCube r) u ≤
        ∑ x ∈ cubeLayer T.toIntegerCube r, cubeEnergy ω U u x := by
  unfold edgeEnergy cubeEnergy
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun x _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (cubeCond_nonneg U (x, j)) (sq_nonneg _)))
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold innerCond
  split_ifs
  · unfold cubeCond
    split_ifs with h h'
    · exact le_rfl
    · exact False.elim (h' ⟨hTU h.1, hTU h.2.1, h.2.2⟩)
    · norm_num
    · exact le_rfl
  · exact cubeCond_nonneg U (x, j)

/-- In the Hardy estimate the layer energy of the residual between the
homogenized solution and its trace is controlled by the datum's power moment. -/
theorem sum_layer_residual_grad_div_le {q γ σ : ℝ} (hq : 1 < q) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 16) (hγq : γ * (q / (q - 1)) < 1) (hd : 0 < d)
    (hσ : 0 < σ) (Q : IntegerCube d) (hL : 0 < Q.size) (w f : Vertex d → ℝ)
    (hw : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => σ) w x = 0)
    (htrace : ∀ x, x ∉ cubeInterior Q → w x = f x) (r : ℕ) :
    let V := (Q.size : ℝ) ^ d
    let F x := ∑ j : Fin d, (f (x + unit j) - f x) ^ 2
    let θ := 1 - 1 / q
    let H := 88 * Real.exp (γ + 4 * γ ^ 2) *
      ((2 * (d : ℝ)) ^ (q / (q - 1)) / (1 - γ * (q / (q - 1)))) ^ θ
    (∑ x ∈ cubeLayer Q (r + 1), ∑ j : Fin d,
      ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2) / V ≤
      (6 * (2 * (d : ℝ) * ((r : ℝ) + 1) / Q.size) ^ θ +
        2 * H * (((r : ℝ) + 1) / Q.size) ^ γ) * ((∑ x ∈ Q.vertices, F x ^ q) / V) ^ (1 / q) := by
  dsimp only
  let V := (Q.size : ℝ) ^ d
  let F (x : Vertex d) := ∑ j : Fin d, (f (x + unit j) - f x) ^ 2
  let S := cubeLayer Q (r + 1)
  let θ := 1 - 1 / q
  let H := 88 * Real.exp (γ + 4 * γ ^ 2) *
    ((2 * (d : ℝ)) ^ (q / (q - 1)) / (1 - γ * (q / (q - 1)))) ^ θ
  have hV : 0 < V := by dsimp [V]; positivity
  have hθ : 0 ≤ θ := sub_nonneg.2 ((div_le_one (by linarith)).2 hq.le)
  have hF (x : Vertex d) : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcard := card_cubeLayer_div_le Q hL (r + 1)
  have hdata := sum_nonneg_div_le_card_div_rpow_mul (cubeLayer_subset Q (r + 1)) F hF hq.le hV
  have hdata' : (∑ x ∈ S, F x) / V ≤
      (2 * (d : ℝ) * ((r : ℝ) + 1) / Q.size) ^ θ * ((∑ x ∈ Q.vertices, F x ^ q) / V) ^ (1 / q) := by
    exact hdata.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hcard) hθ) (by positivity))
  have hratio : 2 * q / (2 * q - 2) = q / (q - 1) := by field_simp
  have hexp : (2 : ℝ) / (2 * q) = 1 / q := by field_simp
  have hp : 2 < 2 * q := by linarith
  have hh := sum_energy_cubeLayer_div_le hγ0 hγ hp (by rwa [hratio]) hd
    (fun _ => σ) (fun _ => hσ) (fun _ => le_rfl) Q hL w f hw htrace r
  have hsqrt (x : Vertex d) : √(F x) ^ (2 * q) = F x ^ q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hF x)]
    congr 1
    ring
  have hweights (v : Vertex d → ℝ) :
      ∑ x ∈ S, ∑ j : Fin d, σ * (v (x + unit j) - v x) ^ 2 =
        σ * ∑ x ∈ S, ∑ j : Fin d, (v (x + unit j) - v x) ^ 2 := by
    simp only [Finset.mul_sum]
  change (∑ x ∈ S, ∑ j : Fin d, σ * (w (x + unit j) - w x) ^ 2) / V ≤
    2 * ((∑ x ∈ S, ∑ j : Fin d, σ * (f (x + unit j) - f x) ^ 2) / V) +
      88 * σ * Real.exp (γ + 4 * γ ^ 2) *
        ((2 * (d : ℝ)) ^ (2 * q / (2 * q - 2)) / (1 - γ * (2 * q / (2 * q - 2)))) ^
          (1 - 2 / (2 * q)) * (((r : ℝ) + 1) / Q.size) ^ γ *
          ((∑ x ∈ Q.vertices, √(F x) ^ (2 * q)) / V) ^ (2 / (2 * q)) at hh
  simp only [hratio, hexp, hsqrt] at hh
  rw [hweights w, hweights f, mul_div_assoc, mul_div_assoc] at hh
  have hh' : (∑ x ∈ S, ∑ j : Fin d, (w (x + unit j) - w x) ^ 2) / V ≤
      2 * ((∑ x ∈ S, F x) / V) +
        H * (((r : ℝ) + 1) / Q.size) ^ γ * ((∑ x ∈ Q.vertices, F x ^ q) / V) ^ (1 / q) := by
    apply (mul_le_mul_iff_left₀ hσ).1
    dsimp only [H, θ]
    linarith only [hh]
  have hdiff : (∑ x ∈ S, ∑ j : Fin d,
      ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2) / V ≤
        2 * ((∑ x ∈ S, F x) / V) +
        2 * ((∑ x ∈ S, ∑ j : Fin d, (w (x + unit j) - w x) ^ 2) / V) := by
    have hp' (x : Vertex d) (j : Fin d) :
        ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2 ≤
          2 * (f (x + unit j) - f x) ^ 2 + 2 * (w (x + unit j) - w x) ^ 2 := by
      nlinarith only [sq_nonneg ((f (x + unit j) - f x) + (w (x + unit j) - w x))]
    refine (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => hp' x j) hV.le).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F, add_div, mul_div_assoc]
  exact hdiff.trans (by linarith only [hdata', hh'])

end Rigidity.Dirichlet
