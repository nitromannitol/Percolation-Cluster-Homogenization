import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedLayerBounds

/-!
# Power bounds for localized energies
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ}

private theorem normalized_power_moment_le {q H M V S : ℝ}
    (hq : 0 < q) (hH : 0 ≤ H) (hM : 0 ≤ M) (hV : 0 < V) (hS : 0 ≤ S)
    (h : S ≤ H * (V * M ^ (2 * q))) :
    (S / V) ^ (1 / q) ≤ H ^ (1 / q) * M ^ 2 := by
  have hS' : S / V ≤ H * M ^ (2 * q) := (div_le_iff₀ hV).2 (h.trans_eq (by ring))
  refine (Real.rpow_le_rpow (div_nonneg hS hV.le) hS' (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hH (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 2 * q * (1 / q) = 2 by field_simp, Real.rpow_two]

/-- The moment bound and the power bound for the layer density give a power
bound for the energy in the layer. -/
theorem sum_nonneg_le_of_rpow_and_card_decay {ι : Type*} {S T : Finset ι} (hST : S ⊆ T)
    (e : ι → ℝ) (he : ∀ x, 0 ≤ e x) {q V C H M b L : ℝ}
    (hq : 1 ≤ q) (hV : 0 < V) (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M) (hL : 0 < L)
    (hcard : (S.card : ℝ) / V ≤ C * L ^ (-b))
    (hmom : ∑ x ∈ T, e x ^ q ≤ H * (V * M ^ (2 * q))) :
    ∑ x ∈ S, e x ≤
      (C ^ (1 - 1 / q) * H ^ (1 / q)) * (V * M ^ 2) * L ^ (-b * (1 - 1 / q)) := by
  have hq₀ : 0 < q := by linarith
  have hθ : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one hq₀).2 hq)
  have hcard' := Real.rpow_le_rpow (show 0 ≤ (S.card : ℝ) / V by positivity) hcard hθ
  rw [Real.mul_rpow hC (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le] at hcard'
  have hsum : 0 ≤ ∑ x ∈ T, e x ^ q := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (he x) _
  have hm := normalized_power_moment_le hq₀ hH hM hV hsum hmom
  have h := (sum_nonneg_div_le_card_div_rpow_mul hST e he hq hV).trans
    (mul_le_mul hcard' hm (by positivity) (by positivity))
  exact ((div_le_iff₀ hV).1 h).trans_eq (by ring)

/-- Inserting a power bound on the relative cutoff width into the Hardy
estimate gives an explicit power bound for the residual layer gradients. -/
theorem sum_layer_residual_grad_le_of_decay {q γ σ H b : ℝ} (hq : 1 < q) (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 16) (hγq : γ * (q / (q - 1)) < 1) (hd : 0 < d)
    (hσ : 0 < σ) (Q : IntegerCube d) (hL : 0 < Q.size) (w f : Vertex d → ℝ)
    (hw : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => σ) w x = 0)
    (htrace : ∀ x, x ∉ cubeInterior Q → w x = f x) (r : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hr : ((r : ℝ) + 1) / Q.size ≤ 2 * (Q.size : ℝ) ^ (-b))
    (hF : ∑ x ∈ Q.vertices, (∑ j : Fin d, (f (x + unit j) - f x) ^ 2) ^ q ≤
      H * ((Q.size : ℝ) ^ d * M ^ (2 * q))) :
    let L := (Q.size : ℝ)
    let θ := 1 - 1 / q
    let C := 88 * Real.exp (γ + 4 * γ ^ 2) *
      ((2 * (d : ℝ)) ^ (q / (q - 1)) / (1 - γ * (q / (q - 1)))) ^ θ
    ∑ x ∈ cubeLayer Q (r + 1), ∑ j : Fin d,
      ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2 ≤
      (6 * (4 * (d : ℝ)) ^ θ + 2 * C * 2 ^ γ) * H ^ (1 / q) *
        (L ^ d * M ^ 2) * L ^ (-(b * min θ γ)) := by
  dsimp only
  let L := (Q.size : ℝ)
  let V := L ^ d
  let θ := 1 - 1 / q
  let F (x : Vertex d) := ∑ j : Fin d, (f (x + unit j) - f x) ^ 2
  let C := 88 * Real.exp (γ + 4 * γ ^ 2) *
    ((2 * (d : ℝ)) ^ (q / (q - 1)) / (1 - γ * (q / (q - 1)))) ^ θ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hθ : 0 ≤ θ := sub_nonneg.2 ((div_le_one (by linarith)).2 hq.le)
  have hL₁ : 1 ≤ L := by
    change (1 : ℝ) ≤ (Q.size : ℝ)
    exact_mod_cast (show 1 ≤ Q.size by omega)
  have hL₀ := zero_lt_one.trans_le hL₁
  have hV : 0 < V := by dsimp only [V]; positivity
  have hsumF : 0 ≤ ∑ x ∈ Q.vertices, F x ^ q := Finset.sum_nonneg fun x _ => by
    exact Real.rpow_nonneg (show 0 ≤ F x by dsimp only [F]; positivity) _
  have hm := normalized_power_moment_le (show 0 < q by linarith) hH hM hV hsumF hF
  have hr₁ : 2 * (d : ℝ) * ((r : ℝ) + 1) / L ≤ 4 * d * L ^ (-b) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * (d : ℝ))).trans_eq (by ring)
  have hpow {a : ℝ} (ha : min θ γ ≤ a) : L ^ (-b * a) ≤ L ^ (-(b * min θ γ)) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [mul_le_mul_of_nonneg_left ha hb])
  have hθ' := Real.rpow_le_rpow (by positivity) hr₁ hθ
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * (d : ℝ)) (Real.rpow_nonneg hL₀.le _),
    ← Real.rpow_mul hL₀.le] at hθ'
  have hγ' := Real.rpow_le_rpow (by positivity : 0 ≤ ((r : ℝ) + 1) / L) hr hγ0.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hL₀.le _),
    ← Real.rpow_mul hL₀.le] at hγ'
  have hθ'' := hθ'.trans (mul_le_mul_of_nonneg_left (hpow (min_le_left _ _)) (by positivity))
  have hγ'' := hγ'.trans (mul_le_mul_of_nonneg_left (hpow (min_le_right _ _)) (by positivity))
  have hsum : 6 * (2 * (d : ℝ) * ((r : ℝ) + 1) / L) ^ θ + 2 * C * (((r : ℝ) + 1) / L) ^ γ ≤
      (6 * (4 * (d : ℝ)) ^ θ + 2 * C * 2 ^ γ) * L ^ (-(b * min θ γ)) := by
    linarith only [mul_le_mul_of_nonneg_left hθ'' (by norm_num : (0 : ℝ) ≤ 6),
      mul_le_mul_of_nonneg_left hγ'' (show 0 ≤ 2 * C by positivity)]
  have h := sum_layer_residual_grad_div_le hq hγ0 hγ hγq hd hσ Q hL w f hw htrace r
  dsimp only at h
  refine ((div_le_iff₀ hV).1 (h.trans (mul_le_mul hsum hm
    (by positivity) (by positivity)))).trans_eq ?_
  ring

end Rigidity.Dirichlet
