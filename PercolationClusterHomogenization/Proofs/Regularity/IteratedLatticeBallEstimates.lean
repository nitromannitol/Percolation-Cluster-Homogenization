import PercolationClusterHomogenization.Proofs.Regularity.IteratedLatticeDifferences
import PercolationClusterHomogenization.Proofs.Regularity.LatticeHarmonicExcess

/-!
# Interior difference bounds on lattice balls

The interior estimates for iterated forward differences take the normalized
lattice-ball form when the interior box has radius comparable to the ball.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation

variable {d : ℕ}

/-- The normalized lattice-ball norm bounds interior differences of any fixed order. -/
theorem exists_iteratedFwd_le_componentBallL2 [NeZero d] {A : ℝ} (hA : 0 < A) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (is : List (Fin d)), is.length = n →
    ∀ (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (m : ℕ) (R : ℝ),
      0 < m → 1 ≤ R → R ≤ A * m →
      Real.sqrt d * (differenceRadius n (4 ^ d * (2 * m)) : ℕ) < R →
      (∀ y : Fin d → ℤ, dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding z) < R →
        latticeLaplacian f y = 0) →
      ∀ x ∈ supBox z m, |iteratedFwd is f x| ≤
        K / R ^ n * componentBallL2 (latticeComponent d) z R (fun y => f y.val) := by
  let B : ℝ := 4 ^ d * (64 * d) ^ d
  let E : ℝ := 16 * d
  let K : ℝ := B * A ^ d * ((E * A ^ 2) ^ n * 5 ^ d)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro is his f z m R hm hR hRA hbox hhar x hx
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let ρ := 4 ^ d * (2 * m)
  have hmρ : m ≤ ρ := by
    dsimp only [ρ]
    calc
      _ ≤ 2 * m := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hInv {q : ℝ} (hmq : (m : ℝ) ≤ q) : q⁻¹ ≤ A / R := by
    have hq : 0 < q := hm0.trans_le hmq
    rw [inv_eq_one_div, div_le_div_iff₀ hq hR0, one_mul]
    exact hRA.trans (mul_le_mul_of_nonneg_left hmq hA.le)
  have hInvm : ((m : ℝ) + 1)⁻¹ ≤ A / R := hInv (by linarith)
  have hInvρ : ((ρ : ℕ) : ℝ)⁻¹ ≤ A / R := hInv (by exact_mod_cast hmρ)
  have h1 : B / ((m : ℝ) + 1) ^ d ≤ B * (A / R) ^ d := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInvm d) hB.le
  have h2 : (E / (ρ : ℝ) ^ 2) ^ n ≤ (E * (A / R) ^ 2) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInvρ 2) hE.le
  let V := componentBallL2 (latticeComponent d) z R (fun y => f y.val)
  have hV : 0 ≤ V := componentBallL2_nonneg _ _ _ _
  have hsum : ∑ y ∈ supBox z (differenceRadius n ρ), f y ^ 2 ≤ (5 * R) ^ d * V ^ 2 := by
    calc
      _ ≤ ∑ y ∈ componentEuclideanBall (latticeComponent d) z R, f y.val ^ 2 :=
        sum_sq_supBox_le_ball z hbox f
      _ = (↑(componentEuclideanBall (latticeComponent d) z R).card : ℝ) * V ^ 2 :=
        sum_sq_eq_card_mul_componentBallL2_sq (latticeComponent d) z R (fun y => f y.val)
      _ ≤ (2 * R + 3) ^ d * V ^ 2 :=
        mul_le_mul_of_nonneg_right (card_componentEuclideanBall_le (latticeComponent d) z hR0.le)
          (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hR]) d) (sq_nonneg _)
  have hsq := sq_iteratedFwd_le is f z hm hx (fun y hy =>
    hhar y ((dist_le_of_mem_supBox hy).trans_lt (by simpa only [his] using hbox)))
  rw [his] at hsq
  change iteratedFwd is f x ^ 2 ≤ B / ((m : ℝ) + 1) ^ d * (E / (ρ : ℝ) ^ 2) ^ n *
    (∑ y ∈ supBox z (differenceRadius n ρ), f y ^ 2) at hsq
  have hcoef := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hupper := hsq.trans (mul_le_mul hcoef hsum
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have he : B * (A / R) ^ d * (E * (A / R) ^ 2) ^ n * ((5 * R) ^ d * V ^ 2) =
      (Real.sqrt K / R ^ n * V) ^ 2 := by
    have hmain : (A / R) ^ d * (5 * R) ^ d = (A * 5) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp
    have herr : (E * (A / R) ^ 2) ^ n = (E * A ^ 2) ^ n / (R ^ n) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, div_pow, pow_right_comm R 2 n]
    rw [herr, mul_pow (Real.sqrt K / R ^ n), div_pow (Real.sqrt K) (R ^ n), Real.sq_sqrt hK.le]
    calc
      _ = (B * ((A / R) ^ d * (5 * R) ^ d) * (E * A ^ 2) ^ n) / (R ^ n) ^ 2 * V ^ 2 := by ring
      _ = _ := by rw [hmain, mul_pow]; dsimp only [K]; ring
  rw [he] at hupper
  calc
    _ = Real.sqrt (iteratedFwd is f x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.sqrt K / R ^ n * V) ^ 2) := Real.sqrt_le_sqrt hupper
    _ = _ := Real.sqrt_sq (by positivity)

theorem differenceRadius_add_two (n m : ℕ) :
    differenceRadius n m + 2 = 2 ^ n * (m + 2) := by
  induction n with
  | zero => simp [differenceRadius]
  | succ n ih =>
    rw [differenceRadius, Function.iterate_succ_apply']
    change 2 * differenceRadius n m + 2 + 2 = 2 ^ (n + 1) * (m + 2)
    rw [pow_succ', mul_assoc, ← ih]
    omega

/-- At large radii a lattice ball contains an interior box whose size is comparable to the ball
radius after the enlargement for all prescribed differences. -/
theorem exists_differenceRadius_le_ball [NeZero d] (n : ℕ) :
    ∃ A X : ℝ, 0 < A ∧ 1 ≤ X ∧ ∀ R : ℝ, X ≤ R →
      ∃ m : ℕ, 0 < m ∧ 4 * n ≤ m ∧ R ≤ A * m ∧
        Real.sqrt d * (differenceRadius n (4 ^ d * (2 * m)) : ℕ) < R := by
  let B : ℝ := 2 ^ n * (4 ^ d * 2 + 2)
  let Q : ℝ := 2 * Real.sqrt d * B
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd
  have hB : 1 ≤ B := by
    dsimp only [B]
    have h4 : 0 ≤ (4 : ℝ) ^ d * 2 := by positivity
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hQ : 1 ≤ Q := by
    dsimp only [Q]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hs) hB
  let X := Q * (4 * n + 2 : ℕ)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hQ
    (Nat.one_le_cast.mpr (by omega))
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨2 * Q, X, by positivity, hX, fun R hR => ?_⟩
  let m := ⌊R / Q⌋₊
  have hR0 : 0 < R := zero_lt_one.trans_le (hX.trans hR)
  have hNm : 4 * n + 2 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ hQ0, mul_comm]
    exact hR
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm1
  have hmR : (m : ℝ) ≤ R / Q := Nat.floor_le (by positivity)
  refine ⟨m, hm1, by omega, ?_, ?_⟩
  · have hmLt : R / Q < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hQ0] at hmLt
    have hm2 : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc
      R ≤ ((m : ℝ) + 1) * Q := hmLt.le
      _ ≤ (2 * (m : ℝ)) * Q := mul_le_mul_of_nonneg_right hm2 hQ0.le
      _ = _ := by ring
  · have hmB : (differenceRadius n (4 ^ d * (2 * m)) : ℝ) ≤ B * m := by
      have hbound : (differenceRadius n (4 ^ d * (2 * m)) : ℝ) ≤
          (2 : ℝ) ^ n * ((4 : ℝ) ^ d * (2 * m) + 2) := by
        have he := congrArg (fun t : ℕ => (t : ℝ)) (differenceRadius_add_two n (4 ^ d * (2 * m)))
        push_cast at he
        linarith
      calc
        _ ≤ _ := hbound
        _ ≤ (2 : ℝ) ^ n * (((4 : ℝ) ^ d * 2 + 2) * m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hm1R]
        _ = _ := by dsimp only [B]; ring
    have h := mul_le_mul_of_nonneg_left (hmB.trans (mul_le_mul_of_nonneg_left hmR
      (zero_le_one.trans hB))) (Real.sqrt_nonneg (d : ℝ))
    have he : Real.sqrt d * (B * (R / Q)) = R / 2 := by
      dsimp only [Q]
      field_simp
    rw [he] at h
    exact h.trans_lt (by linarith)


end Rigidity.Proofs.Regularity
