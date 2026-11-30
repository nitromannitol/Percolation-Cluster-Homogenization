import PercolationClusterHomogenization.Proofs.Regularity.FixedReachSobolev

/-!
# Higher cluster moments with a specified reference constant
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- A density lower bound controls the difference between a prescribed constant
and the mean of a cluster function. -/
theorem sum_abs_rpow_le_of_centered_moment {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {s V H κ A : ℝ} (hs : 1 ≤ s) (hV : 0 < V) (hH : 0 ≤ H) (hκ : 0 < κ)
    (hcard₁ : κ * V ≤ S.card) (hcard₂ : (S.card : ℝ) ≤ V)
    (hL2 : ∑ x ∈ S, f x ^ 2 ≤ V * H ^ 2)
    (hcent : ∀ a : ℝ, (∑ x ∈ S, (f x - a)) = 0 →
      ∑ x ∈ S, |f x - a| ^ s ≤ A * V * H ^ s) :
    ∑ x ∈ S, |f x| ^ s ≤ (2 : ℝ) ^ (s - 1) * (A + (√κ)⁻¹ ^ s) * V * H ^ s := by
  let Z : ℝ := S.card
  let b := (∑ x ∈ S, f x) / Z
  have hZ : 0 < Z := (mul_pos hκ hV).trans_le hcard₁
  have hz : ∑ x ∈ S, (f x - b) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (∑ x ∈ S, f x) - Z * b = 0
    dsimp only [b]
    rw [mul_div_cancel₀ _ hZ.ne', sub_self]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := f)
  change (∑ x ∈ S, f x) ^ 2 ≤ Z * (∑ x ∈ S, f x ^ 2) at hcs
  have hb : |b| ≤ (√κ)⁻¹ * H := by
    have hZκ : V / Z ≤ 1 / κ := by
      rw [div_le_div_iff₀ hZ hκ, one_mul]
      simpa only [mul_comm] using hcard₁
    have hrs : b ^ 2 ≤ (V / Z) * H ^ 2 := by
      dsimp only [b]
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine (hcs.trans (mul_le_mul_of_nonneg_left hL2 hZ.le)).trans_eq ?_
      field_simp
    have hsqrt := Real.sqrt_le_sqrt (hrs.trans (mul_le_mul_of_nonneg_right hZκ (sq_nonneg H)))
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
      Real.sqrt_one, one_div, Real.sqrt_sq hH] at hsqrt
  have hB : (∑ x ∈ S, |b| ^ s) ≤ (√κ)⁻¹ ^ s * V * H ^ s := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hb' := Real.rpow_le_rpow (abs_nonneg _) hb (show 0 ≤ s by linarith)
    rw [Real.mul_rpow (by positivity) hH] at hb'
    refine (mul_le_mul hcard₂ hb' (Real.rpow_nonneg (abs_nonneg _) _) hV.le).trans_eq ?_
    ring
  have hpoint (x : ι) : |f x| ^ s ≤ (2 : ℝ) ^ (s - 1) * (|f x - b| ^ s + |b| ^ s) := by
    have h := abs_add_le (f x - b) b
    rw [sub_add_cancel] at h
    exact (Real.rpow_le_rpow (abs_nonneg _) h (by linarith)).trans
      (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hs)
  calc
    _ ≤ ∑ x ∈ S, (2 : ℝ) ^ (s - 1) * (|f x - b| ^ s + |b| ^ s) :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = (2 : ℝ) ^ (s - 1) * ((∑ x ∈ S, |f x - b| ^ s) + ∑ x ∈ S, |b| ^ s) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add (hcent b hz) hB) (by positivity)).trans_eq (by ring)

end Rigidity.Proofs.Regularity
