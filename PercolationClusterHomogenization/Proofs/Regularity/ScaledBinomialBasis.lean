import PercolationClusterHomogenization.Proofs.Regularity.CenteredBinomial
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rescaled centered binomial basis

Products of rescaled centered falling factorials approximate monomials and have uniform
Lipschitz bounds on bounded sets.
-/

namespace Rigidity.Proofs.Regularity

open Finset Polynomial

variable {d : ℕ}

/-- The centered falling-factorial product in rescaled coordinates. -/
noncomputable def scaledBinomialBasis (a : Fin d →₀ ℕ) (x : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∏ i, ∏ j ∈ range (a i), (x i + (((a i / 2 : ℕ) : ℝ) - j) * t)

@[simp] theorem scaledBinomialBasis_zero (a : Fin d →₀ ℕ) (x : Fin d → ℝ) :
    scaledBinomialBasis a x 0 = ∏ i, x i ^ (a i) := by
  simp [scaledBinomialBasis]

private theorem centeredBinomial_scaled (n : ℕ) (x R : ℝ) (hR : 0 < R) :
    (∏ j ∈ range n, (x + (((n / 2 : ℕ) : ℝ) - j) * (1 / R))) =
      ((n.factorial : ℝ) * (centeredBinomial n).eval (R * x)) / R ^ n := by
  have hne : R ≠ 0 := ne_of_gt hR
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : (∏ j ∈ range n, (x + (((n / 2 : ℕ) : ℝ) - j) * (1 / R))) =
      (∏ j ∈ range n, ((R * x + ((n / 2 : ℕ) : ℝ) - j) / R)) := by
    apply prod_congr rfl
    intro j _
    field_simp
    ring
  rw [hp, prod_div_distrib]
  simp only [prod_const, card_range]
  rw [centeredBinomial_eval_eq_normalizedDescPochhammer, normalizedDescPochhammer,
    descPochhammer_eval_eq_prod_range]
  rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]

/-- Exact scaling of the product in terms of centered binomial polynomials. -/
theorem scaledBinomialBasis_inv (a : Fin d →₀ ℕ) (x : Fin d → ℝ) (R : ℝ) (hR : 0 < R) :
    scaledBinomialBasis a x (1 / R) =
      (∏ i, ((a i).factorial : ℝ) * (centeredBinomial (a i)).eval (R * x i)) /
        (∏ i, R ^ (a i)) := by
  simp only [scaledBinomialBasis, centeredBinomial_scaled _ _ _ hR, prod_div_distrib]


/-- Exact scaling expressed through the leading coefficients of the centered polynomials. -/
theorem scaledBinomialBasis_inv_leadingCoeff (a : Fin d →₀ ℕ) (x : Fin d → ℝ)
    (R : ℝ) (hR : 0 < R) :
    scaledBinomialBasis a x (1 / R) =
      (∏ i, (centeredBinomial (a i)).leadingCoeff⁻¹ *
        (centeredBinomial (a i)).eval (R * x i)) / (∏ i, R ^ (a i)) := by
  simpa only [centeredBinomial_leadingCoeff, inv_inv] using scaledBinomialBasis_inv a x R hR

private theorem abs_prod_le_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ M) :
    |∏ i ∈ s, f i| ≤ M ^ s.card := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i ∈ s, M := prod_le_prod (fun _ _ => abs_nonneg _) hf
    _ = _ := by simp

private theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℝ) (M D : ℝ) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ i ∈ s, |f i| ≤ M) (hg : ∀ i ∈ s, |g i| ≤ M)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ D) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * M ^ s.card * D := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, |f j| ≤ M := fun j hj => hf j (mem_insert_of_mem hj)
    have hgs : ∀ j ∈ s, |g j| ≤ M := fun j hj => hg j (mem_insert_of_mem hj)
    have hds : ∀ j ∈ s, |f j - g j| ≤ D := fun j hj => hfg j (mem_insert_of_mem hj)
    have hprod := abs_prod_le_pow_card s g M hgs
    have hrec := ih hfs hgs hds
    have hfi := hf i (mem_insert_self i s)
    have hdi := hfg i (mem_insert_self i s)
    have hpow : 0 ≤ M ^ s.card := by positivity
    have hpowle : M ^ s.card ≤ M * M ^ s.card := by
      nlinarith [mul_nonneg hpow (sub_nonneg.mpr hM)]
    have hh : |(f i - g i) * (∏ j ∈ s, g j) +
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| ≤
        D * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card * D) := by
      calc
        _ ≤ |(f i - g i) * (∏ j ∈ s, g j)| +
            |f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| := abs_add_le _ _
        _ ≤ _ := add_le_add (by rw [abs_mul]; exact mul_le_mul hdi hprod (abs_nonneg _) hD)
          (by rw [abs_mul]; exact mul_le_mul hfi hrec (abs_nonneg _) (by linarith))
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      pow_succ]
    have he : f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i - g i) * (∏ j ∈ s, g j) +
          f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) := by ring
    rw [he]
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hpowle)]

private def scaledBasisIndices (a : Fin d →₀ ℕ) : Finset (Σ _ : Fin d, ℕ) :=
  univ.sigma (fun i => range (a i))

private theorem scaledBasisIndices_card_le (a : Fin d →₀ ℕ) (k : ℕ)
    (ha : ∀ i, a i ≤ k) : (scaledBasisIndices a).card ≤ d * k := by
  unfold scaledBasisIndices
  rw [card_sigma]
  simp only [card_range]
  calc
    ∑ i : Fin d, a i ≤ ∑ _i : Fin d, k := sum_le_sum (fun i _ => ha i)
    _ = d * k := by simp

private theorem scaledBinomialBasis_eq_prod (a : Fin d →₀ ℕ) (x : Fin d → ℝ) (t : ℝ) :
    scaledBinomialBasis a x t =
      ∏ p ∈ scaledBasisIndices a, (x p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * t) := by
  rw [scaledBinomialBasis, scaledBasisIndices, prod_sigma]

private theorem abs_centered_offset_le (n j k : ℕ) (hj : j < n) (hn : n ≤ k) :
    |((n / 2 : ℕ) : ℝ) - j| ≤ k := by
  have hh : (n / 2 : ℕ) ≤ k := (Nat.div_le_self n 2).trans hn
  have hjk : j ≤ k := hj.le.trans hn
  have hh' : ((n / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hh
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hn₀ : (0 : ℝ) ≤ (n / 2 : ℕ) := Nat.cast_nonneg _
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  apply abs_le.mpr
  constructor <;> linarith

private theorem abs_scaled_factor_le (n j k : ℕ) (x t : ℝ)
    (hj : j < n) (hn : n ≤ k) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    |x + (((n / 2 : ℕ) : ℝ) - j) * t| ≤ 1 + k := by
  have hc := abs_centered_offset_le n j k hj hn
  calc
    _ ≤ |x| + |((n / 2 : ℕ) : ℝ) - j| * |t| := by
      simpa only [abs_mul] using abs_add_le x ((((n / 2 : ℕ) : ℝ) - j) * t)
    _ ≤ 1 + (k : ℝ) * 1 := add_le_add hx (mul_le_mul hc ht (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The basis is uniformly bounded on the unit box and unit parameter interval. -/
theorem abs_scaledBinomialBasis_le (k : ℕ) (a : Fin d →₀ ℕ)
    (ha : ∀ i, a i ≤ k) (x : Fin d → ℝ) (t : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (ht : |t| ≤ 1) :
    |scaledBinomialBasis a x t| ≤ (1 + (k : ℝ)) ^ (d * k) := by
  classical
  rw [scaledBinomialBasis_eq_prod]
  have hbound := abs_prod_le_pow_card (scaledBasisIndices a)
    (fun p => x p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * t) (1 + k)
    (by
      intro p hp
      have hp' := mem_sigma.mp hp
      exact abs_scaled_factor_le (a p.1) p.2 k (x p.1) t
        (mem_range.mp hp'.2) (ha p.1) (hx p.1) ht)
  exact hbound.trans (pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]) (scaledBasisIndices_card_le a k ha))

private theorem abs_scaled_factor_sub_le (n j k : ℕ) (x y t u D : ℝ)
    (hj : j < n) (hn : n ≤ k) (hxy : |x - y| ≤ D) (hD : 0 ≤ D) :
    |(x + (((n / 2 : ℕ) : ℝ) - j) * t) -
      (y + (((n / 2 : ℕ) : ℝ) - j) * u)| ≤
        (1 + (k : ℝ)) * (D + |t - u|) := by
  have hc := abs_centered_offset_le n j k hj hn
  have ht : 0 ≤ |t - u| := abs_nonneg _
  have hprod : |((n / 2 : ℕ) : ℝ) - j| * |t - u| ≤ (k : ℝ) * |t - u| :=
    mul_le_mul_of_nonneg_right hc ht
  have he : (x + (((n / 2 : ℕ) : ℝ) - j) * t) -
      (y + (((n / 2 : ℕ) : ℝ) - j) * u) =
      (x - y) + (((n / 2 : ℕ) : ℝ) - j) * (t - u) := by ring
  rw [he]
  calc
    _ ≤ |x - y| + |((n / 2 : ℕ) : ℝ) - j| * |t - u| := by
      simpa only [abs_mul] using abs_add_le (x - y) ((((n / 2 : ℕ) : ℝ) - j) * (t - u))
    _ ≤ D + (k : ℝ) * |t - u| := add_le_add hxy hprod
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hD]

/-- The rescaled basis is uniformly Lipschitz in the point and scale parameter. -/
theorem exists_scaledBinomialBasis_lipschitz (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin d →₀ ℕ), (∀ i, a i ≤ k) →
      ∀ (x y : Fin d → ℝ) (t u : ℝ),
        (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) → |t| ≤ 1 → |u| ≤ 1 →
        |scaledBinomialBasis a x t - scaledBinomialBasis a y u| ≤
          C * (‖x - y‖ + |t - u|) := by
  classical
  let M : ℝ := 1 + k
  refine ⟨((d * k : ℕ) + 1 : ℝ) * M ^ (d * k) * M, by dsimp [M]; positivity, ?_⟩
  intro a ha x y t u hx hy ht hu
  let D : ℝ := ‖x - y‖ + |t - u|
  have hM : 1 ≤ M := by dsimp [M]; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcard := scaledBasisIndices_card_le a k ha
  have hf : ∀ p ∈ scaledBasisIndices a,
      |x p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * t| ≤ M := by
    intro p hp
    have hp' := mem_sigma.mp hp
    exact abs_scaled_factor_le (a p.1) p.2 k (x p.1) t
      (mem_range.mp hp'.2) (ha p.1) (hx p.1) ht
  have hg : ∀ p ∈ scaledBasisIndices a,
      |y p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * u| ≤ M := by
    intro p hp
    have hp' := mem_sigma.mp hp
    exact abs_scaled_factor_le (a p.1) p.2 k (y p.1) u
      (mem_range.mp hp'.2) (ha p.1) (hy p.1) hu
  have hfg : ∀ p ∈ scaledBasisIndices a,
      |(x p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * t) -
        (y p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * u)| ≤ M * D := by
    intro p hp
    have hp' := mem_sigma.mp hp
    have hxy : |x p.1 - y p.1| ≤ ‖x - y‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) p.1
    exact abs_scaled_factor_sub_le (a p.1) p.2 k (x p.1) (y p.1) t u ‖x - y‖
      (mem_range.mp hp'.2) (ha p.1) hxy (norm_nonneg _)
  rw [scaledBinomialBasis_eq_prod, scaledBinomialBasis_eq_prod]
  have h := abs_prod_sub_prod_le (scaledBasisIndices a)
    (fun p => x p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * t)
    (fun p => y p.1 + (((a p.1 / 2 : ℕ) : ℝ) - p.2) * u)
    M (M * D) hM (by positivity) hf hg hfg
  calc
    _ ≤ ((scaledBasisIndices a).card : ℝ) * M ^ (scaledBasisIndices a).card * (M * D) := h
    _ ≤ ((d * k : ℕ) + 1 : ℝ) * M ^ (d * k) * (M * D) := by
      have hc : ((scaledBasisIndices a).card : ℝ) ≤ ((d * k : ℕ) + 1 : ℝ) := by
        exact_mod_cast (Nat.le_succ_of_le hcard)
      have hp := pow_le_pow_right₀ hM hcard
      have hmul : ((scaledBasisIndices a).card : ℝ) * M ^ (scaledBasisIndices a).card ≤
          ((d * k : ℕ) + 1 : ℝ) * M ^ (d * k) :=
        mul_le_mul hc hp (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = _ := by dsimp [D]; ring

end Rigidity.Proofs.Regularity
