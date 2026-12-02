import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingDomain
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingCutoffScales

/-!
# Layer volumes and mesoscopic side ratios
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation

/-- A tile at either ceiling scale has its negative powers bounded by the
corresponding eighth powers of the domain side. -/
theorem tile_rpow_neg_le_domain_rpow {m k : ℕ} (hmk : m ≤ 8 * k)
    {a : ℝ} (ha : 0 ≤ a) :
    ((3 : ℝ) ^ k) ^ (-a) ≤ ((3 : ℝ) ^ m) ^ (-(a / 8)) := by
  rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_natCast (3 : ℝ) m,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (m : ℝ) ≤ 8 * k := by exact_mod_cast hmk
  nlinarith only [mul_le_mul_of_nonneg_right h ha]

/-- The square of a mesoscopic tile side divided by the square of the cutoff width
decays at least like the reciprocal domain side. -/
theorem tile_sq_div_cutoff_sq_le_domain_inv {d m k : ℕ} (hd : 2 ≤ d)
    (hm : 1 ≤ m) (hk : 8 * k ≤ m + 7) :
    ((3 : ℝ) ^ k / (3 : ℝ) ^ smoothingCutoffIndex d m) ^ 2 ≤
      81 * (((3 : ℝ) ^ m) ^ (-1 : ℝ)) := by
  let L := (3 : ℝ) ^ m
  let r := (3 : ℝ) ^ smoothingCutoffIndex d m
  let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hζ : ζ ≤ 3 / 8 := by
    dsimp only [ζ]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hdR, mul_nonneg (show 0 ≤ (d : ℝ) - 2 by linarith)
      (show 0 ≤ (d : ℝ) + 2 by positivity)]
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL := zero_lt_one.trans_le hL₁
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrbound : L ^ (1 - ζ) / 3 ≤ r := (smoothingCutoffIndex_bounds hd hm).2.1
  have hK : (3 : ℝ) ^ k ≤ 3 * L ^ (1 / 8 : ℝ) := by
    dsimp only [L]
    rw [← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num)]
    calc
      _ ≤ (3 : ℝ) ^ (1 + (m : ℝ) * (1 / 8)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h : (8 : ℝ) * k ≤ (m : ℝ) + 7 := by exact_mod_cast hk
        linarith
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hratio : (3 : ℝ) ^ k / r ≤ 9 * L ^ (ζ - 7 / 8) := by
    calc
      _ ≤ (3 * L ^ (1 / 8 : ℝ)) / (L ^ (1 - ζ) / 3) :=
        div_le_div₀ (by positivity) hK (by positivity) hrbound
      _ = _ := by
        rw [div_div_eq_mul_div, mul_assoc, mul_comm (L ^ (1 / 8 : ℝ)), ← mul_assoc,
          mul_div_assoc, ← Real.rpow_sub hL]
        congr 2 <;> ring
  refine (pow_le_pow_left₀ (by positivity) hratio 2).trans ?_
  rw [mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_mul hL.le]
  norm_num
  exact Real.rpow_le_rpow_of_exponent_le hL₁ (show (ζ - 7 / 8) * 2 ≤ -1 by linarith)

/-- The enlarged smoothing shell occupies a fraction that decays as a
dimension-dependent positive power of the domain side. -/
theorem card_smoothing_shell_div_le {d m k₀ : ℕ} (hd : 2 ≤ d) (hm : 16 ≤ m)
    (hk₀ : 16 * k₀ ≤ m) :
    let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
    let N := (3 : ℕ) ^ smoothingScaleIndex d m
    let L := (3 : ℝ) ^ m
    let η := 1 / (256 * (d : ℝ))
    (((cornerCube Q.corner (Q.size + N)).vertices \ (Q.vertices \ cubeLayer Q (3 ^ (k₀ + 1) + 2))).card : ℝ) /
      L ^ d ≤ (d : ℝ) * (2 ^ (d - 1) + 10) * L ^ (-η) := by
  dsimp only
  let Q := (⟨m, 0⟩ : TriadicCube d).toIntegerCube
  let N := (3 : ℕ) ^ smoothingScaleIndex d m
  let L := (3 : ℝ) ^ m
  let η := 1 / (256 * (d : ℝ))
  let r := (3 : ℕ) ^ (k₀ + 1) + 2
  have hsz : Q.size = 3 ^ m := rfl
  have hL : 0 < L := by dsimp only [L]; positivity
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : N ≤ Q.size := by
    rw [hsz]
    have := (smoothingScaleIndex_bounds hd hm).2.2.1
    dsimp only [N] at *
    omega
  have hN : (N : ℝ) / L ≤ L ^ (-η) := by
    simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using (smoothingCutoffIndex_bounds hd (by omega)).1
  have hη : η ≤ 15 / 16 := by
    dsimp only [η]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hk : (3 : ℝ) ^ k₀ ≤ L ^ (1 / 16 : ℝ) := by
    dsimp only [L]
    rw [← Real.rpow_natCast (3 : ℝ) k₀, ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (16 : ℝ) * k₀ ≤ m := by exact_mod_cast hk₀
    linarith
  have hr : (r : ℝ) ≤ 5 * L ^ (1 / 16 : ℝ) := by
    dsimp only [r]
    push_cast
    rw [pow_succ]
    linarith only [hk, Real.one_le_rpow hL₁ (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  have hr' : (r : ℝ) / L ≤ 5 * L ^ (-η) := by
    refine (div_le_div_of_nonneg_right hr hL.le).trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ = L ^ (1 / 16 - 1 : ℝ) := by rw [Real.rpow_sub hL, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)
  have hcard := card_enlarged_sdiff_core_le (d := d) hn r
  change (((cornerCube Q.corner (Q.size + N)).vertices \ (Q.vertices \ cubeLayer Q r)).card : ℝ) / L ^ d ≤ _
  refine (div_le_div_of_nonneg_right hcard (show 0 ≤ L ^ d by positivity)).trans ?_
  rw [hsz]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  change (d : ℝ) * (2 ^ (d - 1) * N + 2 * r) * L ^ (d - 1) / L ^ d ≤ _
  have he : L ^ d = L ^ (d - 1) * L := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [he, mul_comm (L ^ (d - 1)) L, mul_div_mul_right _ _ (show L ^ (d - 1) ≠ 0 by positivity), mul_div_assoc, add_div]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_div_assoc, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ (2 : ℝ) ^ (d - 1) by positivity), hr']

end Rigidity.Dirichlet
