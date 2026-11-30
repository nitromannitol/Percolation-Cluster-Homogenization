import PercolationClusterHomogenization.Proofs.Regularity.IteratedLatticeDifferences
import PercolationClusterHomogenization.Proofs.Regularity.CenteredBinomialDifferences
import PercolationClusterHomogenization.Proofs.Regularity.LatticeHarmonicExcessTwo
import Mathlib.Data.Finsupp.Multiset

/-!
# Centered lattice differences

A multi-index determines a multiset of coordinate directions and a centered evaluation point.
The coordinate differences commute, and act on product functions coordinatewise.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb

variable {d : ℕ}

/-- The coordinate directions, with each direction repeated according to its multiplicity. -/
noncomputable def latticeDirections (a : Fin d →₀ ℕ) : Multiset (Fin d) := Finsupp.toMultiset a

/-- An ordering of the coordinate directions of a multi-index. -/
noncomputable def latticeDirectionList (a : Fin d →₀ ℕ) : List (Fin d) :=
  (latticeDirections a).toList

theorem latticeDirections_eq_sum (a : Fin d →₀ ℕ) :
    latticeDirections a = a.sum (fun i n => Multiset.replicate n i) := by
  simp [latticeDirections, Finsupp.toMultiset_apply, Multiset.nsmul_singleton]

theorem latticeDirectionList_length (a : Fin d →₀ ℕ) :
    (latticeDirectionList a).length = a.sum (fun _ n => n) := by
  simp only [latticeDirectionList, latticeDirections, Multiset.length_toList,
    Finsupp.card_toMultiset, Function.id_def]

theorem latticeDirectionList_count (a : Fin d →₀ ℕ) (i : Fin d) :
    (latticeDirectionList a).count i = a i := by
  change List.count i (Finsupp.toMultiset a).toList = a i
  rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

theorem latticeDirectionList_add_single_perm (a : Fin d →₀ ℕ) (i : Fin d) :
    (latticeDirectionList (a + Finsupp.single i 1)).Perm (i :: latticeDirectionList a) := by
  apply Multiset.coe_eq_coe.mp
  simp only [latticeDirectionList, latticeDirections, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul]
  change Finsupp.toMultiset a + {i} = i ::ₘ ((Finsupp.toMultiset a).toList : Multiset (Fin d))
  rw [Multiset.coe_toList]
  simp [add_comm]

theorem iteratedFwd_perm {is js : List (Fin d)} (h : is.Perm js)
    (f : (Fin d → ℤ) → ℝ) : iteratedFwd is f = iteratedFwd js f := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [iteratedFwd, ih]
  | swap i j l => simp only [iteratedFwd]; exact fwd_comm _ _ _
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- The left-centered evaluation point of a multi-index. -/
def latticeDifferenceCenter (a : Fin d →₀ ℕ) (x : Fin d → ℤ) : Fin d → ℤ :=
  fun i => x i - (((a i + 1) / 2 : ℕ) : ℤ)

/-- The centered coordinate difference associated with a multi-index. -/
noncomputable def centeredLatticeDifference (a : Fin d →₀ ℕ)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  iteratedFwd (latticeDirectionList a) f (latticeDifferenceCenter a x)

@[simp] theorem centeredLatticeDifference_zero (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    centeredLatticeDifference 0 f x = f x := by
  have hc : latticeDifferenceCenter 0 x = x := by
    funext i
    simp [latticeDifferenceCenter]
  simp [centeredLatticeDifference, latticeDirectionList, latticeDirections, iteratedFwd, hc]

theorem iteratedFwd_add (is : List (Fin d)) (f g : (Fin d → ℤ) → ℝ) :
    iteratedFwd is (f + g) = iteratedFwd is f + iteratedFwd is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [iteratedFwd, ih]
    funext x
    simp only [fwd, Pi.add_apply]
    ring

theorem iteratedFwd_const_mul (is : List (Fin d)) (c : ℝ) (f : (Fin d → ℤ) → ℝ) :
    iteratedFwd is (fun x => c * f x) = fun x => c * iteratedFwd is f x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [iteratedFwd, ih]
    funext x
    simp only [fwd]
    ring

theorem centeredLatticeDifference_add (a : Fin d →₀ ℕ) (f g : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : centeredLatticeDifference a (f + g) x =
      centeredLatticeDifference a f x + centeredLatticeDifference a g x := by
  simp [centeredLatticeDifference, iteratedFwd_add]

theorem centeredLatticeDifference_const_mul (a : Fin d →₀ ℕ) (c : ℝ)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    centeredLatticeDifference a (fun y => c * f y) x = c * centeredLatticeDifference a f x := by
  simp [centeredLatticeDifference, iteratedFwd_const_mul]

/-- Change of center when one coordinate difference is added. -/
def latticeDifferenceShift (a : Fin d →₀ ℕ) (i : Fin d) : ℤ :=
  (((a i + 2) / 2 : ℕ) : ℤ) - (((a i + 1) / 2 : ℕ) : ℤ)

theorem latticeDifferenceShift_eq_zero_or_one (a : Fin d →₀ ℕ) (i : Fin d) :
    latticeDifferenceShift a i = 0 ∨ latticeDifferenceShift a i = 1 := by
  unfold latticeDifferenceShift
  omega

theorem latticeDifferenceCenter_add_single (a : Fin d →₀ ℕ) (i : Fin d) (x : Fin d → ℤ) :
    latticeDifferenceCenter (a + Finsupp.single i 1) (x + latticeDifferenceShift a i • unit i) =
      latticeDifferenceCenter a x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [latticeDifferenceCenter, latticeDifferenceShift, Finsupp.add_apply,
      Finsupp.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, Pi.single_eq_same,
      mul_one]
    omega
  · simp [latticeDifferenceCenter, unit, h]

theorem latticeDifferenceCenter_add_unit (a : Fin d →₀ ℕ) (i : Fin d) (x : Fin d → ℤ) :
    latticeDifferenceCenter a (x + unit i) = latticeDifferenceCenter a x + unit i := by
  funext j
  simp only [latticeDifferenceCenter, Pi.add_apply]
  omega

/-- The first coordinate increment is the next centered difference with its shifted center. -/
theorem centeredLatticeDifference_fwd (a : Fin d →₀ ℕ) (i : Fin d)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    centeredLatticeDifference a f (x + unit i) - centeredLatticeDifference a f x =
      centeredLatticeDifference (a + Finsupp.single i 1) f
        (x + latticeDifferenceShift a i • unit i) := by
  have hp := iteratedFwd_perm (latticeDirectionList_add_single_perm a i) f
  simp only [iteratedFwd] at hp
  unfold centeredLatticeDifference
  rw [hp, latticeDifferenceCenter_add_single, latticeDifferenceCenter_add_unit]
  rfl

/-- A coordinate forward difference of a product acts on its corresponding factor. -/
theorem fwd_prod (g : Fin d → ℤ → ℝ) (i : Fin d) (x : Fin d → ℤ) :
    fwd i (fun y => ∏ j, g j (y j)) x =
      ∏ j, (Function.update g i (intFwd (g i))) j (x j) := by
  classical
  have hp (y : Fin d → ℤ) : (∏ j, g j (y j)) =
      g i (y i) * ∏ j ∈ univ.erase i, g j (y j) :=
    (mul_prod_erase univ (fun j => g j (y j)) (mem_univ i)).symm
  have hp' : (∏ j, (Function.update g i (intFwd (g i))) j (x j)) =
      intFwd (g i) (x i) * ∏ j ∈ univ.erase i, g j (x j) := by
    rw [← mul_prod_erase univ (fun j => (Function.update g i (intFwd (g i))) j (x j)) (mem_univ i)]
    congr 1
    · simp
    · apply prod_congr rfl
      intro j hj
      simp only [mem_erase, mem_univ, and_true] at hj
      simp [Function.update_of_ne hj]
  rw [fwd, hp, hp, hp']
  have he : (∏ j ∈ univ.erase i, g j ((x + unit i) j)) =
      ∏ j ∈ univ.erase i, g j (x j) := by
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp [unit, hji]
  rw [he]
  simp [intFwd, fwdDiff, unit]
  ring

/-- Iterated coordinate differences of a product factor into one-dimensional differences. -/
theorem iteratedFwd_prod (is : List (Fin d)) (g : Fin d → ℤ → ℝ) (x : Fin d → ℤ) :
    iteratedFwd is (fun y => ∏ j, g j (y j)) x =
      ∏ j, (intFwd^[is.count j] (g j)) (x j) := by
  induction is generalizing x with
  | nil => simp [iteratedFwd]
  | cons i is ih =>
    simp only [iteratedFwd]
    have hfun : iteratedFwd is (fun y => ∏ j, g j (y j)) =
        fun y => ∏ j, (intFwd^[is.count j] (g j)) (y j) := funext ih
    rw [hfun, fwd_prod]
    apply prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp [Function.iterate_succ_apply', Function.update]
    · simp [h, Ne.symm h, Function.update_of_ne]

/-- Centered differences of product functions factor coordinatewise. -/
theorem centeredLatticeDifference_prod (a : Fin d →₀ ℕ) (g : Fin d → ℤ → ℝ)
    (x : Fin d → ℤ) :
    centeredLatticeDifference a (fun y => ∏ i, g i (y i)) x =
      ∏ i, centeredIntDifference (a i) (g i) (x i) := by
  rw [centeredLatticeDifference, iteratedFwd_prod]
  apply prod_congr rfl
  intro i _
  rw [latticeDirectionList_count]
  rfl

/-- Two repeated directions in the list of a multi-index. -/
theorem latticeDirectionList_add_two_perm (a : Fin d →₀ ℕ) (i : Fin d) :
    (latticeDirectionList (a + Finsupp.single i 2)).Perm
      (i :: i :: latticeDirectionList a) := by
  have he : a + Finsupp.single i 2 = (a + Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  rw [he]
  exact (latticeDirectionList_add_single_perm (a + Finsupp.single i 1) i).trans
    ((latticeDirectionList_add_single_perm a i).cons i)

theorem latticeDifferenceCenter_add_two (a : Fin d →₀ ℕ) (i : Fin d) (x : Fin d → ℤ) :
    latticeDifferenceCenter (a + Finsupp.single i 2) x = latticeDifferenceCenter a x - unit i := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [latticeDifferenceCenter, Finsupp.add_apply, Finsupp.single_eq_same,
      Pi.sub_apply, unit, Pi.single_eq_same]
    have hd : (a i + 2 + 1) / 2 = (a i + 1) / 2 + 1 := by omega
    rw [hd]
    simp only [Nat.cast_add, Nat.cast_one]
    omega
  · simp [latticeDifferenceCenter, unit, h]

theorem latticeDifferenceCenter_sub_unit (a : Fin d →₀ ℕ) (i : Fin d) (x : Fin d → ℤ) :
    latticeDifferenceCenter a (x - unit i) = latticeDifferenceCenter a x - unit i := by
  funext j
  simp only [latticeDifferenceCenter, Pi.sub_apply]
  omega

/-- The symmetric second difference is the centered difference of order two higher. -/
theorem centeredLatticeDifference_second (a : Fin d →₀ ℕ) (i : Fin d)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    centeredLatticeDifference (a + Finsupp.single i 2) f x =
      centeredLatticeDifference a f (x + unit i) - 2 * centeredLatticeDifference a f x +
        centeredLatticeDifference a f (x - unit i) := by
  have hp := iteratedFwd_perm (latticeDirectionList_add_two_perm a i) f
  simp only [iteratedFwd] at hp
  unfold centeredLatticeDifference
  rw [hp, latticeDifferenceCenter_add_two, latticeDifferenceCenter_add_unit,
    latticeDifferenceCenter_sub_unit]
  simp only [fwd]
  have h1 : latticeDifferenceCenter a x - unit i + unit i + unit i =
      latticeDifferenceCenter a x + unit i := by abel
  have h2 : latticeDifferenceCenter a x - unit i + unit i = latticeDifferenceCenter a x := by abel
  rw [h1, h2]
  ring

/-- The centered product basis is dual to centered differences at the origin. -/
theorem centeredLatticeDifference_binomial_zero (a b : Fin d →₀ ℕ) :
    centeredLatticeDifference a
      (fun x => ∏ i, (centeredBinomial (b i)).eval (x i : ℝ)) 0 =
      if a = b then 1 else 0 := by
  rw [centeredLatticeDifference_prod a
    (fun i t => (centeredBinomial (b i)).eval (t : ℝ)) 0]
  simp only [Pi.zero_apply, centeredIntDifference_centeredBinomial]
  by_cases h : a = b
  · subst b
    simp
  · rw [if_neg h]
    have hi : ∃ i, a i ≠ b i := by
      by_contra hn
      apply h
      ext i
      by_contra hc
      exact hn ⟨i, hc⟩
    obtain ⟨i, hi⟩ := hi
    apply Finset.prod_eq_zero (mem_univ i)
    simp [hi]

private theorem centeredIntDifference_binomial_eq_zero_of_lt {n m : ℕ} (h : m < n) (x : ℤ) :
    centeredIntDifference n (fun y : ℤ => (centeredBinomial m).eval (y : ℝ)) x = 0 := by
  have hconst : (intFwd^[m] (fun y : ℤ => (centeredBinomial m).eval (y : ℝ))) =
      fun _ => (1 : ℝ) := by
    funext y
    have h := iter_intFwd_centeredBinomial m 0 y
    simpa using h
  have heq : n = (n - m) + m := by omega
  unfold centeredIntDifference
  rw [heq, Function.iterate_add_apply, hconst]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - m ≠ 0)
  rw [hk, Function.iterate_succ_apply]
  have hzero : (intFwd^[k] (fun _ : ℤ => (0 : ℝ))) = fun _ => 0 := by
    apply Function.iterate_fixed
    simp [intFwd]
  rw [show intFwd (fun _ : ℤ => (1 : ℝ)) = (fun _ : ℤ => 0) by simp [intFwd]]
  exact congrFun hzero _

/-- A difference of higher total degree annihilates a centered binomial product. -/
theorem centeredLatticeDifference_binomial_eq_zero_of_degree_lt
    (a b : Fin d →₀ ℕ) (hdeg : b.sum (fun _ n => n) < a.sum (fun _ n => n))
    (x : Fin d → ℤ) :
    centeredLatticeDifference a
      (fun y => ∏ i, (centeredBinomial (b i)).eval (y i : ℝ)) x = 0 := by
  have hi : ∃ i, b i < a i := by
    by_contra hn
    have hle : ∀ i, a i ≤ b i := by
      intro i
      by_contra hc
      exact hn ⟨i, by omega⟩
    have hsum : (∑ i, a i) ≤ ∑ i, b i := sum_le_sum fun i _ => hle i
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    omega
  obtain ⟨i, hi⟩ := hi
  rw [centeredLatticeDifference_prod a
    (fun i t => (centeredBinomial (b i)).eval (t : ℝ)) x]
  apply Finset.prod_eq_zero (mem_univ i)
  exact centeredIntDifference_binomial_eq_zero_of_lt hi (x i)

end Rigidity.Proofs.Regularity
