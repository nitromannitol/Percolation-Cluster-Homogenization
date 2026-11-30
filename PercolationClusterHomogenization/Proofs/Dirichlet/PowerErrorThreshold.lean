import PercolationClusterHomogenization.Proofs.Dirichlet.ChainSums

/-!
# Absorbing a fixed coefficient in a power bound
-/

namespace Rigidity.Dirichlet

/-- Above a deterministic side threshold, a fixed coefficient is absorbed by
any strictly smaller power of decay. -/
theorem mul_rpow_neg_le_of_threshold {C a b L : ℝ} (hC : 0 ≤ C) (hab : a < b)
    (hL₁ : 1 ≤ L) (hL : C ^ (1 / (b - a)) ≤ L) :
    C * L ^ (-b) ≤ L ^ (-a) := by
  have hb : 0 < b - a := sub_pos.2 hab
  have hL₀ := zero_lt_one.trans_le hL₁
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hC _) hL hb.le
  rw [← Real.rpow_mul hC, one_div_mul_cancel hb.ne', Real.rpow_one] at h
  calc
    _ ≤ L ^ (b - a) * L ^ (-b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hL₀, show b - a + -b = -a by ring]

/-- A triadic side comparison converts one coefficient from box scale to tile scale. -/
theorem domain_rpow_neg_le_mul_tile_rpow {m k : ℕ} (hk : 8 * k ≤ m + 7)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 8 * a) :
    ((3 : ℝ) ^ m) ^ (-a) ≤ 3 ^ (7 * a) * ((3 : ℝ) ^ k) ^ (-b) := by
  rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_natCast (3 : ℝ) k,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ : (8 : ℝ) * k ≤ (m : ℝ) + 7 := by exact_mod_cast hk
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha
  have h₃ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  nlinarith only [h₂, h₃]

/-- A finite family of error coefficients can be absorbed above one side scale.
Using a squared target accommodates both the energy and mass comparison terms. -/
theorem exists_common_power_error_threshold {n : ℕ} (C b : Fin n → ℝ) {a : ℝ}
    (hC : ∀ i, 0 ≤ C i) (ha : 0 < a) (hb : ∀ i, 2 * a < b i) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ L : ℝ, X ≤ L → ∀ i,
      C i * L ^ (-(b i)) ≤ (L ^ (-a)) ^ 2 ∧ C i * L ^ (-(b i)) ≤ L ^ (-a) := by
  classical
  let T (i : Fin n) := (C i) ^ (1 / (b i - 2 * a))
  let X := 1 + ∑ i, T i
  have hT (i : Fin n) : 0 ≤ T i := Real.rpow_nonneg (hC i) _
  have hX : 1 ≤ X := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hT i)
  refine ⟨X, hX, fun L hL i => ?_⟩
  have hL₁ := hX.trans hL
  have hL₀ := zero_lt_one.trans_le hL₁
  have hTi : T i ≤ L :=
    (Finset.single_le_sum (f := T) (fun k _ => hT k) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num)).trans hL)
  have h := mul_rpow_neg_le_of_threshold (hC i) (hb i) hL₁ hTi
  have he : L ^ (-(2 * a)) = (L ^ (-a)) ^ 2 := by
    rw [← Real.rpow_natCast (L ^ (-a)), ← Real.rpow_mul hL₀.le]
    congr 1
    push_cast
    ring
  refine ⟨h.trans_eq he, h.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith)

end Rigidity.Dirichlet
