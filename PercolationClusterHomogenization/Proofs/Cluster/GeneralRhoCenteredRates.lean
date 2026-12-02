import PercolationClusterHomogenization.Proofs.Cluster.GeneralSubaddTailMain

/-!
# Fixed cap scales for concentration of the energy defect

The deterministic polynomial factors can be absorbed into fixed geometric errors.
The geometric decay of the mean is treated separately.
-/

open LatticeProb.Percolation

namespace Rigidity.Percolation

/-- The divisor used in the mesoscopic partition cap. -/
def centeredRhoCapDivisor (d : ℕ) : ℕ := 16 * (2 * d + 1)

theorem centeredRhoCapDivisor_pos (d : ℕ) : 0 < centeredRhoCapDivisor d := by
  unfold centeredRhoCapDivisor
  omega

/-- The cap event decays with this dimension-only exponent at the outer scale. -/
noncomputable def centeredRhoTailExponent (d : ℕ) : ℝ :=
  1 / (2 * (centeredRhoCapDivisor d : ℝ))

theorem centeredRhoTailExponent_pos (d : ℕ) : 0 < centeredRhoTailExponent d := by
  have hD : (0 : ℝ) < centeredRhoCapDivisor d := by
    exact_mod_cast centeredRhoCapDivisor_pos d
  unfold centeredRhoTailExponent
  positivity

/-- A fixed polynomial in the cap side has growth at most the corresponding real power
of the mesoscopic side. -/
theorem three_pow_centeredRhoCap_pow_le (d n b : ℕ) :
    (((3 : ℝ) ^ (n / centeredRhoCapDivisor d)) ^ b) ≤
      ((3 : ℝ) ^ n) ^ ((b : ℝ) / centeredRhoCapDivisor d) := by
  let D := centeredRhoCapDivisor d
  have hD : (0 : ℝ) < D := by exact_mod_cast centeredRhoCapDivisor_pos d
  have hdiv : ((n / D : ℕ) : ℝ) ≤ (n : ℝ) / D := by
    rw [le_div_iff₀ hD]
    exact_mod_cast Nat.div_mul_le_self n D
  change (((3 : ℝ) ^ (n / D)) ^ b) ≤ ((3 : ℝ) ^ n) ^ ((b : ℝ) / D)
  rw [← pow_mul, ← Real.rpow_natCast (3 : ℝ), Nat.cast_mul,
    ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  calc _ ≤ (n : ℝ) / D * b := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem centeredRhoCap_exponent_le (d : ℕ) {b : ℕ} (hb : b ≤ 4 * d + 2) :
    (b : ℝ) / centeredRhoCapDivisor d ≤ 1 / 8 := by
  have hD : (0 : ℝ) < centeredRhoCapDivisor d := by
    exact_mod_cast centeredRhoCapDivisor_pos d
  have hb' : (b : ℝ) ≤ 4 * (d : ℝ) + 2 := by exact_mod_cast hb
  rw [div_le_iff₀ hD]
  unfold centeredRhoCapDivisor
  push_cast
  linarith

/-- The fixed cap dominates the outer scale raised to its concentration exponent. -/
theorem three_pow_centeredRhoTailExponent_le (d m : ℕ) :
    ((3 : ℝ) ^ m) ^ centeredRhoTailExponent d ≤
      (3 : ℝ) ^ ((m / 2) / centeredRhoCapDivisor d + 3) := by
  let D := centeredRhoCapDivisor d
  have hD : 0 < D := centeredRhoCapDivisor_pos d
  have hrem : m / 2 < D * ((m / 2) / D + 1) := by
    rw [Nat.mul_succ]
    have h := Nat.mod_add_div (m / 2) D
    have hm := Nat.mod_lt (m / 2) hD
    omega
  have hm : m ≤ 2 * D * ((m / 2) / D + 3) := by
    have h := Nat.mod_add_div m 2
    have hk : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    calc m ≤ 2 * (m / 2 + 1) := by omega
      _ ≤ 2 * (D * ((m / 2) / D + 1)) := Nat.mul_le_mul_left 2 (by omega)
      _ ≤ 2 * (D * ((m / 2) / D + 3)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D (by omega))
      _ = _ := (mul_assoc 2 D _).symm
  exact three_pow_rpow_le_three_pow hD hm

/-- In Lemma 5.11 the deterministic error decays at a fixed rate with the fixed cap. -/
theorem rhoSubaddConst_centeredCap_mul_le (d : ℕ) (S : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      rhoSubaddConst d S (n / centeredRhoCapDivisor d) * (1 / √((3 : ℝ) ^ n)) ≤
        A * ((3 : ℝ) ^ n) ^ (-(1 / 4 : ℝ)) := by
  let A : ℝ := d * (muSubaddConst d * (1 + 8 * d * Real.exp 1) / 2 +
    3 ^ d / 4 * S ^ 2 * (8 * d * Real.exp 1 + 1))
  have hA : 0 ≤ A := by
    dsimp [A]
    have := muSubaddConst_nonneg d
    positivity
  refine ⟨A, hA, fun n => ?_⟩
  have hpow := (three_pow_centeredRhoCap_pow_le d n (2 * d + 1)).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      (centeredRhoCap_exponent_le d (by omega)))
  have hC := (rhoSubaddConst_le S (n / centeredRhoCapDivisor d)).trans
    (mul_le_mul_of_nonneg_left hpow hA)
  have hR : 1 / √((3 : ℝ) ^ n) = ((3 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, one_div]
  rw [hR]
  calc
    _ ≤ A * ((3 : ℝ) ^ n) ^ (1 / 8 : ℝ) * ((3 : ℝ) ^ n) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = A * ((3 : ℝ) ^ n) ^ (-(3 / 8 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)) hA

/-- The capped statistic grows at most as the mesoscopic side to the power `1/8`. -/
theorem cubeRhoCap_centered_le (d : ℕ) (S : ℝ) (n : ℕ) :
    cubeRhoCap d S (n / centeredRhoCapDivisor d) ≤
      (3 ^ d / 4 * S ^ 2 * d + d * d * coarseGradConstant d ^ 2 + 1) *
        ((3 : ℝ) ^ n) ^ (1 / 8 : ℝ) :=
  (cubeRhoCap_le S _).trans (mul_le_mul_of_nonneg_left
    ((three_pow_centeredRhoCap_pow_le d n (2 * d)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (centeredRhoCap_exponent_le d (by omega)))) (by positivity))

/-- At the fixed cap, the centered Hoeffding exponent controls a fixed power of the outer side. -/
theorem centeredRho_hoeffding_exponent_le {d m : ℕ} (hd : 2 ≤ d) (hm : 24 ≤ m) (S : ℝ) :
    let n := m / 2
    let j := m - n - 3
    let X := (3 : ℝ) ^ n
    let A : ℝ := 3 ^ d / 4 * S ^ 2 * d + d * d * coarseGradConstant d ^ 2 + 1
    (2 / A ^ 2) * ((3 : ℝ) ^ m) ^ centeredRhoTailExponent d ≤
      2 * ((3 : ℝ) ^ j) ^ d * (X ^ (-(1 / 8 : ℝ))) ^ 2 /
        cubeRhoCap d S (n / centeredRhoCapDivisor d) ^ 2 := by
  dsimp only
  set n := m / 2
  set j := m - n - 3
  set X : ℝ := (3 : ℝ) ^ n
  set C := cubeRhoCap d S (n / centeredRhoCapDivisor d)
  set A : ℝ := 3 ^ d / 4 * S ^ 2 * d + d * d * coarseGradConstant d ^ 2 + 1
  have hC : 0 < C := cubeRhoCap_pos d S _
  have hA : 0 < A := by dsimp [A]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hYX : ((3 : ℝ) ^ m) ^ centeredRhoTailExponent d ≤ X ^ (1 / 2 : ℝ) := by
    have hD : (6 : ℝ) ≤ centeredRhoCapDivisor d := by
      exact_mod_cast (show 6 ≤ centeredRhoCapDivisor d by unfold centeredRhoCapDivisor; omega)
    have hs : centeredRhoTailExponent d ≤ 1 / 6 := by
      unfold centeredRhoTailExponent
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * centeredRhoCapDivisor d) (by norm_num)]
      linarith
    rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num), show X = (3 : ℝ) ^ n from rfl,
      ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmn : (m : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast (show m ≤ 3 * n by dsimp [n]; omega)
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)]
  have hXj : X ≤ ((3 : ℝ) ^ j) ^ d := by
    rw [show X = (3 : ℝ) ^ n from rfl, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    have hj : n ≤ 2 * j := by dsimp [j, n]; omega
    exact hj.trans (by simpa [mul_comm] using Nat.mul_le_mul_right j hd)
  have hCap : C ≤ A * X ^ (1 / 8 : ℝ) := cubeRhoCap_centered_le d S n
  refine (mul_le_mul_of_nonneg_left hYX (by positivity : 0 ≤ 2 / A ^ 2)).trans ?_
  calc
    _ = 2 * X * (X ^ (-(1 / 8 : ℝ))) ^ 2 / (A * X ^ (1 / 8 : ℝ)) ^ 2 := by
      have hpow (r : ℝ) : (X ^ r) ^ 2 = X ^ (r * 2) :=
        (Real.rpow_mul_natCast hX.le r 2).symm
      rw [mul_pow, hpow, hpow]
      norm_num
      rw [div_mul_eq_mul_div]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      have hcombined : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) = X * X ^ (-(1 / 4 : ℝ)) := by
        calc _ = X ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX]; norm_num
          _ = X ^ (1 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hX]; norm_num
          _ = _ := by rw [Real.rpow_one]
      calc _ = (2 * A ^ 2) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [hcombined]; ring
    _ ≤ _ := by
      gcongr

end Rigidity.Percolation
