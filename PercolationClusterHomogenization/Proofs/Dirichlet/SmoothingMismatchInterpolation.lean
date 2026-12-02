import PercolationClusterHomogenization.Proofs.Dirichlet.Averages

/-!
# Interpolation for the smoothing error on the cluster
-/

namespace Rigidity.Dirichlet

open Finset

/-- Interpolating a small (L^1) difference with a bounded above-quadratic
moment gives a small normalized squared difference. -/
theorem sum_sq_div_le_of_sum_abs_and_rpow {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {b V H J K : ℝ} (hb : 2 < b) (hV : 0 < V) (hH : 0 ≤ H) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (h₁ : ∑ x ∈ S, |g x| ≤ V * H * J)
    (h₂ : ∑ x ∈ S, |g x| ^ b ≤ V * H ^ b * K) :
    let θ := (b - 2) / (b - 1)
    (∑ x ∈ S, g x ^ 2) / V ≤ H ^ 2 * J ^ θ * K ^ (1 - θ) := by
  let θ := (b - 2) / (b - 1)
  let q := (b - 1) / (b - 2)
  let r := b - 1
  have hb₁ : 0 < b - 1 := by linarith
  have hb₂ : 0 < b - 2 := by linarith
  have hq : 1 < q := (lt_div_iff₀ hb₂).2 (by linarith)
  have hr : 1 < r := by dsimp [r]; linarith
  have hqi : 1 / q = θ := by dsimp [q, θ]; field_simp
  have hsum : 1 / q + 1 / r = 1 := by
    rw [hqi]
    dsimp [r, θ]
    field_simp
    ring
  have htwo : 1 / q + b * (1 / r) = 2 := by
    rw [hqi]
    dsimp [r, θ]
    field_simp
    ring
  have hri : 1 / r = 1 - θ := by linarith only [hsum, hqi]
  have hqr : q.HolderConjugate r := Real.holderConjugate_iff.2
    ⟨hq, by simpa only [one_div] using hsum⟩
  have hpowq (x : ι) : (|g x| ^ (1 / q)) ^ q = |g x| := by
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one]
  have hpowr (x : ι) : (|g x| ^ (b * (1 / r))) ^ r = |g x| ^ b := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_assoc, one_div_mul_cancel (by linarith : r ≠ 0), mul_one]
  have hsq (x : ι) : |g x| ^ (1 / q) * |g x| ^ (b * (1 / r)) = g x ^ 2 := by
    rw [← Real.rpow_add' (abs_nonneg _) (by rw [htwo]; norm_num), htwo, Real.rpow_two, sq_abs]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S hqr
    (f := fun x => |g x| ^ (1 / q)) (g := fun x => |g x| ^ (b * (1 / r)))
    (fun x _ => Real.rpow_nonneg (abs_nonneg _) _) (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [hpowq, hpowr, hsq] at h
  have hH₁ := Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => abs_nonneg (g x)) h₁
    (by positivity [hq] : 0 ≤ 1 / q)
  have hH₂ := Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) h₂
    (by positivity [hr] : 0 ≤ 1 / r)
  refine (div_le_div_of_nonneg_right (h.trans (mul_le_mul hH₁ hH₂ (by positivity) (by positivity)))
    hV.le).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hV.le hH) hJ, Real.mul_rpow hV.le hH,
    Real.mul_rpow (mul_nonneg hV.le (Real.rpow_nonneg hH _)) hK,
    Real.mul_rpow hV.le (Real.rpow_nonneg hH _), ← Real.rpow_mul hH]
  have he : V ^ (1 / q) * H ^ (1 / q) * J ^ (1 / q) *
      (V ^ (1 / r) * H ^ (b * (1 / r)) * K ^ (1 / r)) =
        (V ^ (1 / q) * V ^ (1 / r)) * (H ^ (1 / q) * H ^ (b * (1 / r))) *
          J ^ (1 / q) * K ^ (1 / r) := by ring
  rw [he, ← Real.rpow_add hV, hsum, Real.rpow_one,
    ← Real.rpow_add' hH (by rw [htwo]; norm_num), htwo, Real.rpow_two, hqi, hri]
  rw [mul_assoc, mul_assoc, mul_div_cancel_left₀ _ hV.ne']
  change H ^ 2 * (J ^ θ * K ^ (1 - θ)) = H ^ 2 * J ^ θ * K ^ (1 - θ)
  ring

end Rigidity.Dirichlet
