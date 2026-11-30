import PercolationClusterHomogenization.Proofs.Dirichlet.SubquadraticDatumFixedScale

/-!
# Partition cap from the fixed datum moment scale
-/

namespace Rigidity.Dirichlet

/-- The cap accompanying the fixed datum moment is small enough for the
mesoscopic cubes and the coarsening estimates. -/
theorem partition_scale_le_div_of_datum_cap {d m j : ℕ} (hd : 2 ≤ d)
    (h : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ ((d : ℝ) * m / (d + (datumPartitionMomentOrder d : ℕ)))) :
    j ≤ m / (32 * d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (d : ℝ) + (datumPartitionMomentOrder d : ℝ) = d * (64 * d + 2) := by
    simp only [datumPartitionMomentOrder, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hden, mul_div_mul_left _ _ hdR.ne',
    ← Real.rpow_natCast] at h
  have hj := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).1 h
  have hJ : (j : ℝ) * (32 * d) ≤ m := by
    have hj' := (le_div_iff₀ (by positivity : 0 < 64 * (d : ℝ) + 2)).1 hj
    exact (mul_le_mul_of_nonneg_left (show (32 : ℝ) * d ≤ 64 * d + 2 by linarith)
      (Nat.cast_nonneg j)).trans hj'
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by exact_mod_cast hJ)

/-- Partition and tile scale separations for the large-cube comparison. -/
theorem datum_cap_and_tile_geometry {d m : ℕ} (hd : 2 ≤ d) (hm : 16 ≤ m) :
    let k := (m + 7) / 8
    let k₀ := (m + 1) / (32 * d)
    2 * k₀ ≤ k ∧ 8 * k ≤ m + 7 ∧
      2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ (3 : ℕ) ^ m ∧
      k₀ + 2 ≤ m ∧ 2 * d * (m / (32 * d)) ≤ m := by
  dsimp only
  let k := (m + 7) / 8
  let k₀ := (m + 1) / (32 * d)
  have hk₀ : k₀ * (32 * d) ≤ m + 1 := Nat.div_mul_le_self _ _
  have hk₀' : k₀ * 32 ≤ m + 1 :=
    (Nat.mul_le_mul_left _ (show 32 ≤ 32 * d by omega)).trans hk₀
  have hk : 4 * k + 2 ≤ m := by dsimp [k]; omega
  have h₁ : (3 : ℕ) ^ k ≤ 3 ^ (4 * k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : (3 : ℕ) ≤ 3 ^ (4 * k) :=
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by dsimp [k]; omega)
  have h₃ : 2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ (3 : ℕ) ^ m := by
    calc
      _ ≤ 9 * (3 : ℕ) ^ (4 * k) := by linarith only [h₁, h₂]
      _ = 3 ^ (4 * k + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨?_, ?_, h₃, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 2 * d ≤ 32 * d by omega)).trans
      (Nat.div_mul_le_self _ _)

end Rigidity.Dirichlet
