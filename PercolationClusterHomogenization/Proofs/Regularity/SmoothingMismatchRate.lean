import PercolationClusterHomogenization.Proofs.Regularity.SmoothedClusterMismatch
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingCutoffScales

/-!
# The mismatch at the cutoff width
-/

namespace Rigidity.Proofs.Regularity

open Rigidity.Dirichlet

/-- The interpolation exponent can be written directly in terms of the dimension. -/
theorem fixedMismatch_interpolation_exponent {d : ℕ} (hd : 2 ≤ d) :
    (fixedMismatchExponent d - 2) / (fixedMismatchExponent d - 1) = 1 / (2 * (d : ℝ) + 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let x := 2 * (d : ℝ)
  have hx : 0 < x := by dsimp only [x]; positivity
  unfold fixedMismatchExponent
  change (2 + 1 / x - 2) / (2 + 1 / x - 1) = 1 / (x + 1)
  have h : 2 + 1 / x - 1 = (x + 1) / x := by rw [add_div, div_self hx.ne']; ring
  rw [show 2 + 1 / x - 2 = 1 / x by ring, h, div_div_div_cancel_right₀ hx.ne']

/-- Scaling the squared mismatch at the parent volume still gives a positive
decay power after dividing by the squared width of the cutoff layer. -/
theorem smoothing_mismatch_le_cutoff_rate {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {F K M : ℝ} (hK : 0 ≤ K) :
    let L := (3 : ℝ) ^ m
    let L' := (3 : ℝ) ^ (m + 1)
    let N := (3 : ℕ) ^ smoothingScaleIndex d m
    let r := (3 : ℕ) ^ smoothingCutoffIndex d m
    let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
    F / L' ^ d ≤ K * (L' * M) ^ 2 * ((N : ℝ) / L') ^
      ((fixedMismatchExponent d - 2) / (fixedMismatchExponent d - 1)) →
    F ≤ (81 * (3 : ℝ) ^ d * K) * ((r : ℝ) ^ 2 * (L ^ d * M ^ 2)) * L ^ (-(2 * ζ)) := by
  dsimp only
  intro hF
  let L := (3 : ℝ) ^ m
  let L' := (3 : ℝ) ^ (m + 1)
  let N := (3 : ℕ) ^ smoothingScaleIndex d m
  let r := (3 : ℕ) ^ smoothingCutoffIndex d m
  let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
  let θ := 1 / (2 * (d : ℝ) + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hL' : 0 < L' := by dsimp [L']; positivity
  have hr : (0 : ℝ) < r := by dsimp only [r]; positivity
  have he : L' = 3 * L := by dsimp only [L', L]; ring
  have hside : L ≤ L' := by rw [he]; linarith
  have hratio : (N : ℝ) / L' ≤ (N : ℝ) / L :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL hside
  have hθ := Real.rpow_le_rpow (show 0 ≤ (N : ℝ) / L' by positivity) hratio
    (show 0 ≤ θ by dsimp [θ]; positivity)
  have hcut : L ^ 2 / (r : ℝ) ^ 2 * ((N : ℝ) / L) ^ θ ≤ 9 * L ^ (-(2 * ζ)) := by
    simpa only [N, r, L, θ, ζ, Nat.cast_pow, Nat.cast_ofNat, neg_mul] using
      (smoothingCutoffIndex_bounds hd hm).2.2.2.2
  have hcut' : L ^ 2 * ((N : ℝ) / L) ^ θ ≤ 9 * (r : ℝ) ^ 2 * L ^ (-(2 * ζ)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr)] at hcut
    exact hcut.trans_eq (by ring)
  rw [fixedMismatch_interpolation_exponent hd] at hF
  have hF' := (div_le_iff₀ (pow_pos hL' d)).1 hF
  change F ≤ K * (L' * M) ^ 2 * ((N : ℝ) / L') ^ θ * L' ^ d at hF'
  rw [he] at hF' hθ
  simp only [mul_pow] at hF'
  have hmul' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ (sq_nonneg L)) (by positivity :
    0 ≤ 9 * (3 : ℝ) ^ d * K * L ^ d * M ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hcut' (by positivity :
    0 ≤ 9 * (3 : ℝ) ^ d * K * L ^ d * M ^ 2)
  linarith only [hF', hmul', hmul]

end Rigidity.Proofs.Regularity
