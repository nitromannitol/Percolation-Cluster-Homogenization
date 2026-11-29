import PercolationClusterHomogenization.Proofs.Regularity.LatticeHarmonicRegularity

/-!
# Interior estimates for iterated lattice differences

Forward differences preserve harmonicity on a smaller box. Iterating the Caccioppoli estimate
and combining it with the pointwise interior estimate bounds differences of every order.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb

variable {d : ℕ}

/-- Successive forward differences along a list of coordinate directions. -/
def iteratedFwd : List (Fin d) → ((Fin d → ℤ) → ℝ) → (Fin d → ℤ) → ℝ
  | [], f => f
  | i :: is, f => fwd i (iteratedFwd is f)

/-- Radius obtained by enlarging a box once for each Caccioppoli step. -/
def differenceRadius (n r : ℕ) : ℕ := (fun t : ℕ => 2 * t + 2)^[n] r

theorem add_le_differenceRadius (n r : ℕ) : r + n ≤ differenceRadius n r := by
  induction n with
  | zero => simp [differenceRadius]
  | succ n ih =>
    rw [differenceRadius, Function.iterate_succ_apply']
    change r + (n + 1) ≤ 2 * differenceRadius n r + 2
    omega

theorem latticeLaplacian_iteratedFwd_eq_zero {f : (Fin d → ℤ) → ℝ} {z : Fin d → ℤ}
    (is : List (Fin d)) {L : ℕ}
    (hf : ∀ x ∈ supBox z (L + is.length), latticeLaplacian f x = 0) :
    ∀ x ∈ supBox z L, latticeLaplacian (iteratedFwd is f) x = 0 := by
  induction is generalizing L with
  | nil => simpa [iteratedFwd] using hf
  | cons i is ih =>
    apply latticeLaplacian_fwd_eq_zero (i := i)
    apply ih
    intro x hx
    apply hf x
    rw [mem_supBox_iff_supDist_le] at hx ⊢
    simp only [List.length_cons] at ⊢
    omega

/-- The squared differences on a box, bounded by the squared function on a larger box. -/
theorem sum_sq_iteratedFwd_le (is : List (Fin d)) (f : (Fin d → ℤ) → ℝ)
    (z : Fin d → ℤ) {ρ : ℕ} (hρ : 0 < ρ)
    (hf : ∀ x ∈ supBox z (differenceRadius is.length ρ), latticeLaplacian f x = 0) :
    ∑ x ∈ supBox z ρ, iteratedFwd is f x ^ 2 ≤
      (16 * d / (ρ : ℝ) ^ 2) ^ is.length *
        ∑ x ∈ supBox z (differenceRadius is.length ρ), f x ^ 2 := by
  induction is generalizing ρ with
  | nil => simp [iteratedFwd, differenceRadius]
  | cons i is ih =>
    have hr : 0 < 2 * ρ + 2 := by omega
    have heq : differenceRadius (List.length (i :: is)) ρ =
        differenceRadius is.length (2 * ρ + 2) := by
      simp only [List.length_cons, differenceRadius, Function.iterate_succ_apply]
    have hftail : ∀ x ∈ supBox z (2 * ρ + is.length), latticeLaplacian f x = 0 := by
      intro x hx
      apply hf x
      rw [mem_supBox_iff_supDist_le] at hx ⊢
      rw [heq]
      have := add_le_differenceRadius is.length (2 * ρ + 2)
      omega
    have htail := latticeLaplacian_iteratedFwd_eq_zero is hftail
    have h1 := sum_sq_fwd_le (iteratedFwd is f) z hρ htail i
    have h2 := ih hr (by simpa only [heq] using hf)
    have hcoef : 16 * (d : ℝ) / ((2 * ρ + 2 : ℕ) : ℝ) ^ 2 ≤
        16 * (d : ℝ) / (ρ : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show ρ ≤ 2 * ρ + 2 by omega)
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      16 * d / ((2 * ρ + 2 : ℕ) : ℝ) ^ 2) hcoef is.length
    have hsum : 0 ≤ ∑ x ∈ supBox z (differenceRadius is.length (2 * ρ + 2)), f x ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hpow hsum
    simp only [iteratedFwd, List.length_cons]
    calc
      ∑ x ∈ supBox z ρ, fwd i (iteratedFwd is f) x ^ 2 ≤
          16 * d / (ρ : ℝ) ^ 2 * ∑ x ∈ supBox z (2 * ρ + 2), iteratedFwd is f x ^ 2 := h1
      _ ≤ (16 * d / (ρ : ℝ) ^ 2) *
          ((16 * d / (ρ : ℝ) ^ 2) ^ is.length *
            ∑ x ∈ supBox z (differenceRadius is.length (2 * ρ + 2)), f x ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by rw [← heq, List.length_cons, pow_succ]; ring

/-- Pointwise interior estimate for any iterated forward difference. -/
theorem sq_iteratedFwd_le (is : List (Fin d)) (f : (Fin d → ℤ) → ℝ)
    (z : Fin d → ℤ) {m : ℕ} (hm : 0 < m) {x : Fin d → ℤ}
    (hx : x ∈ supBox z m)
    (hf : ∀ y ∈ supBox z (differenceRadius is.length (4 ^ d * (2 * m))),
      latticeLaplacian f y = 0) :
    iteratedFwd is f x ^ 2 ≤
      (4 ^ d * (64 * d) ^ d / ((m : ℝ) + 1) ^ d) *
        (16 * d / ((4 ^ d * (2 * m) : ℕ) : ℝ) ^ 2) ^ is.length *
          ∑ y ∈ supBox z (differenceRadius is.length (4 ^ d * (2 * m))), f y ^ 2 := by
  set ρ := 4 ^ d * (2 * m)
  have hρ : 0 < ρ := by positivity
  have hfh : ∀ y ∈ supBox z (ρ + is.length), latticeLaplacian f y = 0 := by
    intro y hy
    apply hf y
    rw [mem_supBox_iff_supDist_le] at hy ⊢
    have := add_le_differenceRadius is.length ρ
    omega
  have hiter := latticeLaplacian_iteratedFwd_eq_zero is hfh
  have hpoint := sq_le_of_latticeHarmonic (iteratedFwd is f) z hm hiter hx
  have hsum := sum_sq_iteratedFwd_le is f z hρ hf
  calc
    iteratedFwd is f x ^ 2 ≤
        (4 ^ d * (64 * d) ^ d / ((m : ℝ) + 1) ^ d) *
          ∑ y ∈ supBox z ρ, iteratedFwd is f y ^ 2 := hpoint
    _ ≤ (4 ^ d * (64 * d) ^ d / ((m : ℝ) + 1) ^ d) *
        ((16 * d / (ρ : ℝ) ^ 2) ^ is.length *
          ∑ y ∈ supBox z (differenceRadius is.length ρ), f y ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Rigidity.Proofs.Regularity
