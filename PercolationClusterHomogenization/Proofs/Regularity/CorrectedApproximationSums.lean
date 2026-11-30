import PercolationClusterHomogenization.Proofs.Regularity.CorrectorSublinearFromRegularity
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Telescoping bounds for corrected approximations

Earlier corrections grow at a lower polynomial rate, and later corrected increments decay on
a fixed ball. Two geometric sums control the error on that ball uniformly along the sequence.
-/

namespace Rigidity.Proofs.Regularity

open Finset

variable {F : Type*} [AddCommGroup F]

private theorem seminorm_sum_range_le (N : AddGroupSeminorm F) (f : ℕ → F) (n : ℕ) :
    N (∑ j ∈ range n, f j) ≤ ∑ j ∈ range n, N (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (map_add_le_add N _ _).trans (add_le_add_left ih _)

/-- A uniform error bound from geometric estimates on the earlier corrections and the later
residual increments. All seminorms are evaluated at the fixed index `j`. -/
theorem seminorm_corrected_approximations_le (N : ℕ → AddGroupSeminorm F)
    (v w : ℕ → F) (f : F) (A P T : ℕ → ℝ) {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb₀ : 0 ≤ b) (hb : b < 1)
    (hP : ∀ j, 0 ≤ P j) (hT : ∀ j, 0 ≤ T j)
    (hV : ∀ j, N j (v j - f) ≤ A j)
    (hPast : ∀ j i : ℕ, i < j → N j (w i) ≤ P j * a ^ (j - 1 - i))
    (hLater : ∀ j i : ℕ, j ≤ i → N j (v (i + 1) - v i - w i) ≤ T j * b ^ (i - j)) :
    ∀ j n : ℕ, j ≤ n →
      N j (v n - (∑ i ∈ range n, w i) - f) ≤ A j + P j / (1 - a) + T j / (1 - b) := by
  intro j n hn
  let V (n : ℕ) := v n - (∑ i ∈ range n, w i)
  have hPast' : N j (∑ i ∈ range j, w i) ≤ P j / (1 - a) := by
    calc
      _ ≤ ∑ i ∈ range j, N j (w i) := seminorm_sum_range_le (N j) w j
      _ ≤ ∑ i ∈ range j, P j * a ^ (j - 1 - i) :=
        sum_le_sum fun i hi => hPast j i (mem_range.1 hi)
      _ = P j * (∑ i ∈ range j, a ^ i) := by
        rw [← mul_sum, sum_range_reflect (fun i => a ^ i)]
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (geom_sum_le_one_div ha₀ ha j) (hP j)
  have hInit : N j (V j - f) ≤ A j + P j / (1 - a) := by
    have e : V j - f = (v j - f) - (∑ i ∈ range j, w i) := by dsimp [V]; abel
    rw [e, sub_eq_add_neg]
    exact (map_add_le_add (N j) _ _).trans
      (add_le_add (hV j) (by rw [map_neg_eq_map]; exact hPast'))
  have hFinite (m : ℕ) :
      N j (V (j + m) - f) ≤ A j + P j / (1 - a) + T j * (∑ i ∈ range m, b ^ i) := by
    induction m with
    | zero => simpa only [Nat.add_zero, range_zero, sum_empty, mul_zero, add_zero] using hInit
    | succ m ih =>
      have e : V (j + (m + 1)) - f =
          (V (j + m) - f) + (v (j + m + 1) - v (j + m) - w (j + m)) := by
        rw [← Nat.add_assoc]
        dsimp only [V]
        rw [sum_range_succ]
        abel
      rw [e, sum_range_succ, mul_add, ← add_assoc]
      have hm := hLater j (j + m) (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left] at hm
      exact (map_add_le_add (N j) _ _).trans (add_le_add ih hm)
  have hm := hFinite (n - j)
  rw [Nat.add_sub_of_le hn] at hm
  refine hm.trans (add_le_add_right ?_ _)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geom_sum_le_one_div hb₀ hb (n - j)) (hT j)


end Rigidity.Proofs.Regularity
