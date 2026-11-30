import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralChainBound

/-!
# The Section 6 error rate for squared-side Poincaré constants
-/

namespace Rigidity.Dirichlet

/-- With squared-side Poincaré constants, the partition cap only enters the boundary error.
A cap at most half the tile scale gives a geometric bound on that contribution. -/
theorem cube_chain_le_of_side_poincare {d : ℕ} (hd : 1 ≤ d)
    {σ ε γ t E A2 At c₀ M S2 St P C₃ CA : ℝ} {m k k₀ : ℕ} (hσ : 0 < σ)
    (ht : 2 < t) (hγ0 : 0 < γ) (hγt : γ * (t / (t - 2)) < 1) (hE : 0 ≤ E) (hA2 : 0 ≤ A2)
    (hAt : 0 ≤ At) (hM : 0 ≤ M) (hP : 0 ≤ P) (hC₃ : 0 ≤ C₃) (hCA : 0 ≤ CA)
    (hc₀ : c₀ ≤ 1 / 2) (hc₀t : c₀ ≤ 4 * (1 - 2 / t)) (hc₀γ : c₀ ≤ 4 * γ) (hkm : 8 * k ≤ m + 7)
    (hcap : 2 * k₀ ≤ k) (hε : ε ≤ E * ((3 : ℝ) ^ k) ^ (-c₀)) (hS20 : 0 ≤ S2)
    (hS2 : S2 ≤ ((3 : ℝ) ^ m) ^ d * (A2 * M ^ 2)) (hSt0 : 0 ≤ St)
    (hSt : St / ((3 : ℝ) ^ m) ^ d ≤ At * M ^ t) :
    2 * (cubeChainP d P m 0 * ((cubeChainDeltaOne d σ ε t m k S2 St +
        cubeChainDeltaTwoWithPoincare d σ ε γ t (cubeChainPT d P k 0) CA m k k₀ S2 St) / 1)) +
        2 * cubeChainDeltaThreeWithPoincare σ (cubeChainPT d P k 0) C₃ k S2 ≤
      cubeChainBound d σ (E + 4 * d) γ t A2 At P C₃ CA *
        (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2 * ((3 : ℝ) ^ k) ^ (-c₀)) := by
  let K : ℝ := (3 : ℝ) ^ k
  let L : ℝ := (3 : ℝ) ^ k₀
  let B : ℝ := d * (3 * L + 1) / K
  let ε' := ε + B
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hL : L ≤ K ^ (1 / 2 : ℝ) := by
    dsimp [L, K]
    rw [← Real.rpow_natCast (3 : ℝ) k₀, ← Real.rpow_natCast (3 : ℝ) k,
      ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have he : (2 : ℝ) * k₀ ≤ k := by exact_mod_cast hcap
    linarith
  have hKhalf : 1 ≤ K ^ (1 / 2 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
  have hB0 : 0 ≤ B := by dsimp [B, L]; positivity
  have hB : B ≤ 4 * d * K ^ (-c₀) := by
    have h1 : 3 * L + 1 ≤ 4 * K ^ (1 / 2 : ℝ) := by linarith
    have h2 : K ^ (1 / 2 : ℝ) / K = K ^ (-(1 / 2 : ℝ)) := by
      calc _ = K ^ (1 / 2 : ℝ) / K ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hK]; norm_num
    calc B ≤ d * (4 * K ^ (1 / 2 : ℝ)) / K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hK.le
      _ = 4 * d * (K ^ (1 / 2 : ℝ) / K) := by ring
      _ ≤ _ := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith))
          (by positivity)
  have hε' : ε' ≤ (E + 4 * d) * ((3 : ℝ) ^ k) ^ (-c₀) := by
    change ε + B ≤ (E + 4 * d) * K ^ (-c₀)
    linarith only [hε, hB]
  have hD1 : cubeChainDeltaOne d σ ε t m k S2 St ≤ cubeChainDeltaOne d σ ε' t m k S2 St := by
    unfold cubeChainDeltaOne
    gcongr
    exact le_add_of_nonneg_right hB0
  have hD2 : cubeChainDeltaTwoWithPoincare d σ ε γ t (cubeChainPT d P k 0) CA m k k₀ S2 St ≤
      cubeChainDeltaTwo d σ ε' γ t P CA m k 0 S2 St := by
    unfold cubeChainDeltaTwo cubeChainDeltaTwoWithPoincare
    refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    push_cast
    rw [pow_succ (3 : ℝ) k₀]
    change ε + d * (L * 3 + 1) / K ≤ (ε + B) + d * (3 ^ (0 + 1 : ℕ) + 1) / K
    have hnonneg : (0 : ℝ) ≤ d * (3 ^ (0 + 1 : ℕ) + 1) / K := by positivity
    dsimp only [B]
    rw [mul_comm L 3]
    linarith only [hnonneg]
  have hchain := cube_chain_le hd (k₀ := 0) (K₀ := P) (C₃ := C₃) (CA := CA) hσ ht hγ0 hγt
    (show 0 ≤ E + 4 * d by positivity) hA2 hAt hM hP hC₃ hCA hc₀ hc₀t hc₀γ hkm
    hε' hS20 hS2 hSt0 hSt
  refine le_trans ?_ (by simpa only [pow_zero, one_pow, one_mul] using hchain)
  rw [cubeChainDeltaThree]
  refine add_le_add ?_ le_rfl
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (cubeChainP_nonneg d hP m 0)) (by norm_num)
  exact div_le_div_of_nonneg_right (add_le_add hD1 hD2) (by norm_num)

end Rigidity.Dirichlet
