import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDatumEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedSlopeRate
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedDatumMoments
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedClusterComparison

/-!
# The energy and gradient moment of a smoothed Dirichlet datum
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The real ratio of the tiled side and the sample side is one minus the
ratio of one tile side to the sample side. -/
theorem smoothing_tile_ratio_eq {n k : ℕ} (hk : k ≤ n) :
    (((((3 : ℕ) ^ (n - k) - 1) * 3 ^ k : ℕ) : ℝ) / (3 : ℝ) ^ n) =
      1 - (3 : ℝ) ^ k / (3 : ℝ) ^ n := by
  have hn : (3 : ℕ) ^ n = 3 ^ (n - k) * 3 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [Nat.sub_mul, one_mul, ← hn, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hk)]
  push_cast
  rw [sub_div, div_self (by positivity)]

/-- Bounds on the parent energy and on the subquadratic datum moment give
additive energy loss and a fixed higher moment for the smoothed datum. -/
theorem smoothed_datum_rate_of_parent_bounds (hd : 0 < d) (hP : PartitionEvent ω)
    {m n k k₀ : ℕ} (hkn : 2 * k ≤ n) (hkm : k ≤ m + 1) (hk₀k : k₀ ≤ k)
    (hN : 3 ^ n + 2 ≤ (3 : ℕ) ^ m)
    (hU : PartitionResolved ω ⟨m + 1, 0⟩) (hQ : PartitionResolved ω ⟨m, 0⟩)
    (hcap : ∀ y ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices, (partitionCube ω y).scale ≤ k₀)
    {u : Vertex d → ℝ}
    (hu : (fun y : ↥(crossingClusterVertices ω ⟨m + 1, 0⟩) => u y) ∈ cubeHarmonic ω ⟨m + 1, 0⟩)
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hconv : ∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m + 1, 0⟩ : TriadicCube d).vertices →
      ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + cubeMu ω T q| ≤ ε * ∑ j, q j ^ 2)
    {t q A A₀ A₁ J₀ M a : ℝ} (ht : 3 / 2 ≤ t) (hq : 1 ≤ q) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁) (ha : 0 ≤ a) :
    let T : TriadicCube d := ⟨m, 0⟩
    let U : TriadicCube d := ⟨m + 1, 0⟩
    let Q := T.toIntegerCube
    let L := (3 : ℝ) ^ m
    let N := (3 : ℕ) ^ n
    let K := (3 : ℝ) ^ k
    let v := cubeAverage N (fun y => u (partitionAnchor ω y))
    let B := (cornerCube Q.corner (Q.size + N)).vertices
    let C := Q.vertices \ cubeLayer Q (3 ^ (k₀ + 1) + 2)
    let e := cubeEnergy ω U u
    let E := innerEdgeEnergy (cubeCond ω T) Q u
    let Z := L ^ d * M ^ 2
    let J := (d : ℝ) * σ * ((d : ℝ) + 1) ^ 2 * A ^ (2 / t)
    let ρ := 2 * ε * σ + K ^ (-(1 / 4 : ℝ))
    ρ ≤ 1 / 2 →
    innerRpowSum U.toIntegerCube (cubeDatum hd hP (m + 1) hU u) t / (N : ℝ) ^ d ≤
      A * K ^ (1 / 16 : ℝ) * M ^ t →
    E ≤ A₀ * Z →
    (∑ x ∈ B \ C, e x) ≤ A₁ * Z * a →
    (∑ x ∈ B, e x ^ q) ≤ J₀ * (L ^ d * M ^ (2 * q)) →
    innerEdgeEnergy (constCond fun _ => σ) Q v ≤
      E + Z * (A₁ * a + J * K ^ (-(1 / 4 : ℝ)) +
        2 * ρ * (A₀ + A₁ * a + J * K ^ (-(1 / 4 : ℝ)))) ∧
    (∑ x ∈ Q.vertices, (∑ j : Fin d, (v (x + unit j) - v x) ^ 2) ^ q) ≤
      σ ^ (-q) * 2 ^ (2 * q - 1) * (J₀ + J ^ q) * (L ^ d * M ^ (2 * q)) := by
  dsimp only
  intro hρ hF hE hshell hmoment
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let Q := T.toIntegerCube
  let L := (3 : ℝ) ^ m
  let N := (3 : ℕ) ^ n
  let K := (3 : ℝ) ^ k
  let v := cubeAverage N (fun y => u (partitionAnchor ω y))
  let B := (cornerCube Q.corner (Q.size + N)).vertices
  let C := Q.vertices \ cubeLayer Q (3 ^ (k₀ + 1) + 2)
  let e := cubeEnergy ω U u
  let E := innerEdgeEnergy (cubeCond ω T) Q u
  let Z := L ^ d * M ^ 2
  let ξ := K ^ (-(1 / 4 : ℝ))
  let r := ((((3 : ℕ) ^ (n - k) - 1) * 3 ^ k : ℕ) : ℝ) / (N : ℝ)
  let β := (1 - r ^ d) ^ (1 - 1 / t) + (1 / K) ^ (1 - 1 / t)
  let F := A * K ^ (1 / 16 : ℝ) * M ^ t
  let J := (d : ℝ) * σ * ((d : ℝ) + 1) ^ 2 * A ^ (2 / t)
  let ρ := 2 * ε * σ + ξ
  let J' := (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 / ξ
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hK₀ := zero_lt_one.trans_le hK₁
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hK₀ _
  have hξ₁ : ξ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hK₁ (by norm_num)
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hc : 0 < 1 - 2 * ε * σ - ξ := by change ρ ≤ 1 / 2 at hρ; linarith only [hρ]
  have hKN : K ^ 2 ≤ (N : ℝ) := by
    dsimp only [K, N]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm k 2]
    exact pow_le_pow_right₀ (by norm_num) hkn
  have hr : r = 1 - K / (N : ℝ) := by
    simpa only [r, N, K, Nat.cast_pow, Nat.cast_ofNat] using smoothing_tile_ratio_eq (show k ≤ n by omega)
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hr₁ : r ≤ 1 := by rw [hr]; exact sub_le_self _ (by positivity)
  have hdef : 1 - r ^ d ≤ (d : ℝ) / K := by
    rw [hr]
    exact one_sub_pow_tile_ratio_le hK₁ hKN d
  have hJ : J' ≤ J * M ^ 2 * ξ :=
    subquadratic_slope_error_le hd hK₁ hr₀ hr₁ hdef ht (show 0 ≤ F by dsimp [F]; positivity)
      hA hM hσ.le (le_refl F)
  obtain ⟨hbase, hhigh⟩ := smoothed_datum_energy_le_of_subquadratic hd hP (by omega : k ≤ n)
    hkm hk₀k hN hU hQ hcap hu hσ hε hξ hc hconv (by linarith : 1 < t) hq hF
  have hratio : ((((3 : ℕ) ^ (n - k) - 1) * 3 ^ k : ℕ) : ℝ) ^ d / (N : ℝ) ^ d = r ^ d :=
    (div_pow _ _ _).symm
  have hKcast : (((3 : ℕ) ^ k : ℕ) : ℝ) = K := by simp only [Nat.cast_pow, Nat.cast_ofNat, K]
  rw [hratio, hKcast] at hbase hhigh
  have hcard : (Q.vertices.card : ℝ) = L ^ d :=
    T.card_toIntegerCube_vertices
  have hE₀ : 0 ≤ E := by
    dsimp only [E]
    rw [innerEdgeEnergy_eq_sum_ite]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (cubeCond_nonneg T _) (sq_nonneg _)
      · exact le_rfl
  have hδ : (∑ x ∈ B \ C, e x) + Q.vertices.card * J' ≤ Z * (A₁ * a + J * ξ) := by
    rw [hcard]
    have h := add_le_add hshell (mul_le_mul_of_nonneg_left hJ (show 0 ≤ L ^ d by positivity))
    dsimp only [Z] at h ⊢
    linarith only [h]
  have hpre : (1 - ρ) * innerEdgeEnergy (constCond fun _ => σ) Q v ≤ E + Z * (A₁ * a + J * ξ) := by
    change (1 - 2 * ε * σ - ξ) * innerEdgeEnergy (constCond fun _ => σ) Q v ≤
      E + (∑ x ∈ B \ C, e x) + Q.vertices.card * J' at hbase
    dsimp only [ρ]
    linarith only [hbase, hδ]
  refine ⟨?_, ?_⟩
  · have h := le_add_loss_of_mul_le hE₀ (by positivity : 0 ≤ Z * (A₁ * a + J * ξ)) hρ₀ hρ hpre
    have h' := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * ρ by positivity)
    change innerEdgeEnergy (constCond fun _ => σ) Q v ≤
      E + Z * (A₁ * a + J * ξ + 2 * ρ * (A₀ + A₁ * a + J * ξ))
    linarith only [h, h']
  · let G (x : Vertex d) := ∑ j : Fin d, (v (x + unit j) - v x) ^ 2
    have hg (x : Vertex d) : (∑ j : Fin d, σ * (v (x + unit j) - v x) ^ 2) ^ q =
        σ ^ q * G x ^ q := by
      rw [← Finset.mul_sum, Real.mul_rpow hσ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    change (∑ x ∈ Q.vertices, (∑ j : Fin d, σ * (v (x + unit j) - v x) ^ 2) ^ q) ≤
      (1 - 2 * ε * σ - ξ) ^ (-q) * 2 ^ (q - 1) *
        ((∑ x ∈ B, e x ^ q) + Q.vertices.card * J' ^ q) at hhigh
    simp only [hg] at hhigh
    rw [← Finset.mul_sum] at hhigh
    rw [hcard] at hhigh
    have hJ' : J' ^ q ≤ J ^ q * M ^ (2 * q) := by
      have hJ₀' : 0 ≤ J' := by dsimp only [J']; positivity
      have hJ₁' : J' ≤ J * M ^ 2 :=
        hJ.trans (mul_le_of_le_one_right (by dsimp [J]; positivity) hξ₁)
      refine (Real.rpow_le_rpow hJ₀' hJ₁' (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by dsimp [J]; positivity) (sq_nonneg _),
        ← Real.rpow_two, ← Real.rpow_mul hM]
    have hsum : (∑ x ∈ B, e x ^ q) + L ^ d * J' ^ q ≤
        (J₀ + J ^ q) * (L ^ d * M ^ (2 * q)) := by
      linarith only [hmoment, mul_le_mul_of_nonneg_left hJ' (show 0 ≤ L ^ d by positivity)]
    have hc₁ : (1 : ℝ) / 2 ≤ 1 - 2 * ε * σ - ξ := by change ρ ≤ 1 / 2 at hρ; linarith
    have hc' := Real.rpow_le_rpow_of_nonpos (by norm_num) hc₁ (show -q ≤ 0 by linarith)
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg] at hc'
    have hsum₀ : 0 ≤ (∑ x ∈ B, e x ^ q) + L ^ d * J' ^ q :=
      add_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (cubeEnergy_nonneg _ _ _) _)
        (by dsimp only [J']; positivity)
    have hpower : σ ^ q * ∑ x ∈ Q.vertices, G x ^ q ≤
        2 ^ (2 * q - 1) * ((J₀ + J ^ q) * (L ^ d * M ^ (2 * q))) := by
      refine hhigh.trans ?_
      rw [show 2 * q - 1 = q + (q - 1) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      gcongr
    have hσ' := Real.rpow_pos_of_pos hσ q
    apply (mul_le_mul_iff_left₀ hσ').1
    change (∑ x ∈ Q.vertices, G x ^ q) * σ ^ q ≤
      (σ ^ (-q) * 2 ^ (2 * q - 1) * (J₀ + J ^ q) * (L ^ d * M ^ (2 * q))) * σ ^ q
    rw [mul_comm (∑ x ∈ Q.vertices, G x ^ q) (σ ^ q)]
    refine hpower.trans_eq ?_
    rw [Real.rpow_neg hσ.le]
    field_simp [hσ'.ne']

end Rigidity.Dirichlet
