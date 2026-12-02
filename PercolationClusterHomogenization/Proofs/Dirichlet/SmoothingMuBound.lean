import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDatumRate
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingLayerRatios
import PercolationClusterHomogenization.Proofs.Dirichlet.LayerEnergyRates
import PercolationClusterHomogenization.Proofs.Dirichlet.PowerErrorThreshold

/-!
# The energy rate of a smoothed datum from mesoscopic μ estimates
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ}

/-- Smoothed boundary data with near-minimal energy and bounded higher
gradient moment, above a deterministic scale. -/
theorem exists_smoothed_datum_mu_bounds (hd : 2 ≤ d)
    {σ δ E q A A₀ J₀ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hE : 0 ≤ E) (hq : 1 < q)
    (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀) (hJ₀ : 0 ≤ J₀) :
    ∃ b X C H : ℝ, 0 < b ∧ 1 ≤ X ∧ 0 ≤ C ∧ 0 ≤ H ∧
      ∀ (ω : Configuration d) (hP : PartitionEvent ω) (m k₀ : ℕ),
      let t := datumSubquadraticExponent d
      let T : TriadicCube d := ⟨m, 0⟩
      let U : TriadicCube d := ⟨m + 1, 0⟩
      let Q := T.toIntegerCube
      let L := (3 : ℝ) ^ m
      let N := (3 : ℕ) ^ smoothingScaleIndex d m
      let k := (m + 8) / 8
      let B := (cornerCube Q.corner (Q.size + N)).vertices
      ∀ (hU : PartitionResolved ω U) (hT : PartitionResolved ω T)
        (u : Vertex d → ℝ) (M : ℝ),
      let Z := L ^ d * M ^ 2
      let f := cubeAverage N (fun x => u (partitionAnchor ω x))
      16 ≤ m → X ≤ L → k₀ ≤ k → 16 * k₀ ≤ m → 0 ≤ M →
      (∀ x ∈ U.vertices, (partitionCube ω x).scale ≤ k₀) →
      (fun x : ↥(crossingClusterVertices ω U) => u x) ∈ cubeHarmonic ω U →
      (∀ S : TriadicCube d, S.scale = k → S.vertices ⊆ U.vertices →
        ∀ ξ : Fin d → ℝ, |(∑ j, ξ j ^ 2 / σ) / 2 + cubeMu ω S ξ| ≤
          (E * L ^ (-δ)) * ∑ j, ξ j ^ 2) →
      innerRpowSum U.toIntegerCube (cubeDatum (by omega) hP (m + 1) hU u) t /
          ((3 : ℝ) ^ (m + 1)) ^ d ≤ A * M ^ t →
      innerEdgeEnergy (cubeCond ω T) Q u ≤ A₀ * Z →
      (∑ x ∈ B, cubeEnergy ω U u x ^ q) ≤ J₀ * (L ^ d * M ^ (2 * q)) →
      innerEdgeEnergy (constCond fun _ => σ) Q f ≤
        innerEdgeEnergy (cubeCond ω T) Q u + C * Z * L ^ (-b) ∧
      (∑ x ∈ Q.vertices, (∑ j : Fin d, (f (x + unit j) - f x) ^ 2) ^ q) ≤ H * (L ^ d * M ^ (2 * q)) := by
  let θ := 1 - 1 / q
  let a := 1 / (256 * (d : ℝ))
  let b := min δ (min (1 / 32) (a * θ))
  have hθ : 0 < θ := by dsimp only [θ]; exact sub_pos.2 ((div_lt_one (by linarith)).2 hq)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := lt_min hδ (lt_min (by norm_num) (mul_pos ha hθ))
  have hbδ : b ≤ δ := min_le_left _ _
  have hbξ : b ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hbθ : b ≤ a * θ := (min_le_right _ _).trans (min_le_right _ _)
  let t := datumSubquadraticExponent d
  let A' := (3 : ℝ) ^ (2 * d) * A
  let J := (d : ℝ) * σ * ((d : ℝ) + 1) ^ 2 * A' ^ (2 / t)
  let S₀ := ((d : ℝ) * (2 ^ (d - 1) + 10)) ^ θ * J₀ ^ (1 / q)
  let Cρ := 2 * E * σ + 1
  let X := max 1 ((2 * Cρ) ^ (1 / b))
  let H := σ ^ (-q) * 2 ^ (2 * q - 1) * (J₀ + J ^ q)
  let C := (S₀ + J) + 2 * Cρ * (A₀ + S₀ + J)
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hCρ : 0 ≤ Cρ := by dsimp only [Cρ]; positivity
  refine ⟨b, X, C, H, hb, le_max_left _ _, by dsimp [C]; positivity, by dsimp [H]; positivity, ?_⟩
  intro ω hP m k₀
  dsimp only
  intro hU hT u M
  try dsimp only
  intro hm hLX hk₀ hk₀m hM hcap hu hμ hF hE₀ hmoment
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let Q := T.toIntegerCube
  let L := (3 : ℝ) ^ m
  let n := smoothingScaleIndex d m
  let N := (3 : ℕ) ^ n
  let k := (m + 8) / 8
  let K := (3 : ℝ) ^ k
  let B := (cornerCube Q.corner (Q.size + N)).vertices
  let S := Q.vertices \ cubeLayer Q (3 ^ (k₀ + 1) + 2)
  let e := cubeEnergy ω U u
  let Z := L ^ d * M ^ 2
  let ε := E * L ^ (-δ)
  let ξ := K ^ (-(1 / 4 : ℝ))
  let ρ := 2 * ε * σ + ξ
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL := zero_lt_one.trans_le hL₁
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hξ : ξ ≤ L ^ (-b) :=
    (tile_rpow_neg_le_domain_rpow (show m ≤ 8 * k by dsimp [k]; omega)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
        (Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith))
  have hξ₁ : ξ ≤ 1 := hξ.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (neg_nonpos.2 hb.le))
  have hρ : ρ ≤ Cρ * L ^ (-b) := by
    dsimp only [ρ, ε, Cρ]
    have h := Real.rpow_le_rpow_of_exponent_le hL₁ (neg_le_neg hbδ)
    linarith only [hξ, mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * E * σ by positivity)]
  have hρ₁ : ρ ≤ 1 / 2 := by
    have hX' : (2 * Cρ) ^ (1 / (b - 0)) ≤ L := by
      simpa only [sub_zero] using (le_max_right _ _ : (2 * Cρ) ^ (1 / b) ≤ X).trans hLX
    have h := mul_rpow_neg_le_of_threshold (show 0 ≤ 2 * Cρ by positivity) hb hL₁ hX'
    rw [neg_zero, Real.rpow_zero] at h
    linarith only [hρ, h]
  obtain ⟨hkn, -, hN, hratio⟩ := smoothingScaleIndex_bounds hd hm
  have hF' : innerRpowSum U.toIntegerCube (cubeDatum (by omega) hP (m + 1) hU u) t /
      (N : ℝ) ^ d ≤ A' * K ^ (1 / 16 : ℝ) * M ^ t := by
    have hU₀ : 0 < ((3 : ℝ) ^ (m + 1)) ^ d := by positivity
    have hN₀ : 0 < (N : ℝ) ^ d := by dsimp [N]; positivity
    have h :=
      (div_le_div_of_nonneg_right ((div_le_iff₀ hU₀).1 hF) hN₀.le)
    refine h.trans ?_
    have he : (A * M ^ t * ((3 : ℝ) ^ (m + 1)) ^ d) / (N : ℝ) ^ d =
        (A * M ^ t) * (((3 : ℝ) ^ (m + 1)) / (N : ℝ)) ^ d := by rw [div_pow, mul_div_assoc]
    rw [he]
    have hratio' : (((3 : ℝ) ^ (m + 1)) / (N : ℝ)) ^ d ≤ (3 : ℝ) ^ (2 * d) * K ^ (1 / 16 : ℝ) := by
      simpa only [N, k, K, n, Nat.cast_pow, Nat.cast_ofNat] using hratio
    exact (mul_le_mul_of_nonneg_left hratio' (by positivity)).trans_eq (by dsimp only [A']; ring)
  have hS : ∑ x ∈ B \ S, e x ≤ S₀ * Z * L ^ (-(a * θ)) := by
    have hcard := card_smoothing_shell_div_le hd hm hk₀m
    have h := sum_nonneg_le_of_rpow_and_card_decay (Finset.sdiff_subset : B \ S ⊆ B)
      e (cubeEnergy_nonneg _ _) hq.le (show 0 < L ^ d by positivity)
      (show 0 ≤ (d : ℝ) * (2 ^ (d - 1) + 10) by positivity) hJ₀ hM hL hcard hmoment
    simpa only [S₀, Z, θ, neg_mul] using h
  have hθL : L ^ (-(a * θ)) ≤ L ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_le hL₁ (neg_le_neg hbθ)
  have hθL₁ : L ^ (-(a * θ)) ≤ 1 :=
    hθL.trans (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (neg_nonpos.2 hb.le))
  have ht : 3 / 2 ≤ t := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [t, datumSubquadraticExponent]
    have h : (1 : ℝ) / (16 * d) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  obtain ⟨hmain, hG⟩ := smoothed_datum_rate_of_parent_bounds (by omega : 0 < d) hP
    hkn (by omega) hk₀ hN hU hT hcap hu hσ hε hμ ht hq.le hM
    hA' hS₀ (by positivity : 0 ≤ L ^ (-(a * θ))) hρ₁ hF' hE₀ hS hmoment
  refine ⟨hmain.trans ?_, hG⟩
  have hsmall : S₀ * L ^ (-(a * θ)) + J * ξ ≤ (S₀ + J) * L ^ (-b) := by
    linarith only [mul_le_mul_of_nonneg_left hθL hS₀, mul_le_mul_of_nonneg_left hξ hJ]
  have hsmall₁ : A₀ + S₀ * L ^ (-(a * θ)) + J * ξ ≤ A₀ + S₀ + J := by
    linarith only [mul_le_mul_of_nonneg_left hθL₁ hS₀, mul_le_mul_of_nonneg_left hξ₁ hJ]
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hρ (by norm_num : (0 : ℝ) ≤ 2))
    hsmall₁ (by positivity) (by positivity)
  apply add_le_add le_rfl
  dsimp only [C]
  have h := mul_le_mul_of_nonneg_left (add_le_add hsmall hprod) hZ
  linarith only [h]

end Rigidity.Dirichlet
