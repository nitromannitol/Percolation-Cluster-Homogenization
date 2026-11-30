import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finsupp.Order
import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonDifferences

/-!
# Centered Newton interpolation on the lattice

Centered differences determine Newton coefficients and the lattice Laplacian acts on them
by lowering two degrees in each coordinate.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb

variable {d : ℕ}

private def multiDegree (a : Fin d →₀ ℕ) : ℕ :=
  a.sum fun _ n => n

private theorem multiDegree_add (a b : Fin d →₀ ℕ) :
    multiDegree (a + b) = multiDegree a + multiDegree b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem multiDegree_single (i : Fin d) (n : ℕ) :
    multiDegree (Finsupp.single i n) = n := by
  unfold multiDegree
  exact Finsupp.sum_single_index (by rfl)

/-- Multi-indices of degree at most `k`. -/
def latticePolynomialIndices (d k : ℕ) : Finset (Fin d →₀ ℕ) :=
  (range (k + 1)).biUnion (fun j => univ.finsuppAntidiag j)

theorem mem_latticePolynomialIndices {a : Fin d →₀ ℕ} {k : ℕ} :
    a ∈ latticePolynomialIndices d k ↔ a.sum (fun _ n => n) ≤ k := by
  simp only [latticePolynomialIndices, mem_biUnion, mem_range,
    mem_finsuppAntidiag', subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro ha
    exact ⟨_, by omega, rfl⟩

/-- Reindexing the sum of second differences in a single lattice coordinate. -/
theorem sum_latticePolynomialIndices_sub_single (k : ℕ) (i : Fin d) (g : (Fin d →₀ ℕ) → ℝ) :
    ∑ a ∈ (latticePolynomialIndices d (k + 2)).filter (fun a => 2 ≤ a i),
      g (a - Finsupp.single i 2) =
        ∑ b ∈ latticePolynomialIndices d k, g b := by
  let e : Fin d →₀ ℕ := Finsupp.single i 2
  have he : multiDegree e = 2 := multiDegree_single i 2
  have hea (a : Fin d →₀ ℕ) (ha : 2 ≤ a i) : (a - e) + e = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ha)
  refine sum_nbij' (fun a => a - e) (fun b => b + e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨ham, hai⟩ := mem_filter.1 ha
    have hdeg := congrArg multiDegree (hea a hai)
    rw [multiDegree_add, he] at hdeg
    have ham' : multiDegree a ≤ k + 2 := mem_latticePolynomialIndices.1 ham
    exact mem_latticePolynomialIndices.2 (show multiDegree (a - e) ≤ k by omega)
  · intro b hb
    have hdeg : multiDegree (b + e) ≤ k + 2 := by
      rw [multiDegree_add, he]
      exact Nat.add_le_add_right (mem_latticePolynomialIndices.1 hb) 2
    refine mem_filter.2 ⟨mem_latticePolynomialIndices.2 hdeg, ?_⟩
    simp only [e, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · intro a ha
    exact hea a (mem_filter.1 ha).2
  · intro b _
    exact add_tsub_cancel_right b e

/-- A product of centered binomial polynomials. -/
noncomputable def latticeBinomial (a : Fin d →₀ ℕ) (x : Fin d → ℤ) : ℝ :=
  ∏ i, (centeredBinomial (a i)).eval (x i : ℝ)

/-- A finite centered Newton expansion with prescribed coefficients. -/
noncomputable def latticeNewtonSum (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ)
    (x : Fin d → ℤ) : ℝ :=
  ∑ a ∈ latticePolynomialIndices d k, c a * latticeBinomial a x

/-- The centered Newton interpolant of a lattice function at the origin. -/
noncomputable def latticeNewtonInterpolant (k : ℕ) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : ℝ :=
  latticeNewtonSum k (fun a => centeredLatticeDifference a f 0) x

private theorem centeredLatticeDifference_sum (a : Fin d →₀ ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    centeredLatticeDifference a (fun y => ∑ j ∈ s, g j y) x =
      ∑ j ∈ s, centeredLatticeDifference a (g j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using centeredLatticeDifference_const_mul a 0 (fun _ => 0) x
  | @insert j s hj ih =>
    simp only [sum_insert, hj, not_false_eq_true]
    rw [show (fun y => g j y + ∑ i ∈ s, g i y) = g j + (fun y => ∑ i ∈ s, g i y) by rfl,
      centeredLatticeDifference_add, ih]

/-- The centered differences of the interpolant agree with those of the function. -/
theorem centeredLatticeDifference_latticeNewtonInterpolant (k : ℕ)
    (f : (Fin d → ℤ) → ℝ) (b : Fin d →₀ ℕ)
    (hb : b.sum (fun _ n => n) ≤ k) :
    centeredLatticeDifference b (latticeNewtonInterpolant k f) 0 =
      centeredLatticeDifference b f 0 := by
  classical
  unfold latticeNewtonInterpolant latticeNewtonSum
  rw [centeredLatticeDifference_sum]
  simp only [centeredLatticeDifference_const_mul, latticeBinomial,
    centeredLatticeDifference_binomial_zero]
  rw [sum_eq_single b]
  · simp
  · intro a _ hab
    simp [Ne.symm hab]
  · intro h
    exact (h (mem_latticePolynomialIndices.mpr hb)).elim

/-- Differences of order greater than the degree vanish everywhere. -/
theorem centeredLatticeDifference_latticeNewtonSum_eq_zero (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) (b : Fin d →₀ ℕ)
    (hb : k < b.sum (fun _ n => n)) (x : Fin d → ℤ) :
    centeredLatticeDifference b (latticeNewtonSum k c) x = 0 := by
  classical
  unfold latticeNewtonSum
  rw [centeredLatticeDifference_sum]
  apply sum_eq_zero
  intro a ha
  have hdeg : a.sum (fun _ n => n) < b.sum (fun _ n => n) := by
    have := mem_latticePolynomialIndices.mp ha
    omega
  rw [centeredLatticeDifference_const_mul]
  change c a * centeredLatticeDifference b
    (fun y => ∏ i, (centeredBinomial (a i)).eval (y i : ℝ)) x = 0
  rw [centeredLatticeDifference_binomial_eq_zero_of_degree_lt b a hdeg, mul_zero]



/-- Differences of the interpolant above its degree vanish everywhere. -/
theorem centeredLatticeDifference_latticeNewtonInterpolant_eq_zero (k : ℕ)
    (f : (Fin d → ℤ) → ℝ) (b : Fin d →₀ ℕ)
    (hb : k < b.sum (fun _ n => n)) (x : Fin d → ℤ) :
    centeredLatticeDifference b (latticeNewtonInterpolant k f) x = 0 :=
  centeredLatticeDifference_latticeNewtonSum_eq_zero k _ b hb x

/-- An iterated forward difference depends only on the associated rectangular lattice stencil. -/
theorem iteratedFwd_eq_of_eqOn_stencil (directions : List (Fin d))
    (f g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ)
    (h : ∀ a : Fin d → ℕ, (∀ i, a i ≤ directions.count i) →
      f (x + fun i => (a i : ℤ)) = g (x + fun i => (a i : ℤ))) :
    iteratedFwd directions f x = iteratedFwd directions g x := by
  induction directions generalizing x with
  | nil =>
    have hz : (fun i : Fin d => (((0 : Fin d → ℕ) i) : ℤ)) = 0 := by
      funext i
      simp
    have h0 := h 0 (fun _ => Nat.zero_le _)
    rw [hz, add_zero] at h0
    simpa only [iteratedFwd] using h0
  | cons i directions ih =>
    have at_x : iteratedFwd directions f x = iteratedFwd directions g x := by
      refine ih x (fun a ha => h a ?_)
      intro j
      exact (ha j).trans List.count_le_count_cons
    have at_shift : iteratedFwd directions f (x + unit i) =
        iteratedFwd directions g (x + unit i) := by
      refine ih (x + unit i) (fun a ha => ?_)
      let a' : Fin d → ℕ := fun j => if j = i then a j + 1 else a j
      have ha' : ∀ j, a' j ≤ (i :: directions).count j := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [a', List.count_cons] using Nat.succ_le_succ (ha i)
        · simpa [a', hji, Ne.symm hji, List.count_cons] using ha j
      have he : (x + unit i) + (fun j => (a j : ℤ)) = x + fun j => (a' j : ℤ) := by
        funext j
        simp only [Pi.add_apply, unit, Pi.single_apply, a']
        by_cases hji : j = i
        · subst j
          simp only [if_true, Nat.cast_add, Nat.cast_one]
          omega
        · simp [hji]
      rw [he]
      exact h a' ha'
    simp only [iteratedFwd, fwd, at_x, at_shift]

/-- The lattice Laplacian commutes with an iterated forward difference. -/
theorem latticeLaplacian_iteratedFwd (directions : List (Fin d))
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeLaplacian (iteratedFwd directions f) x =
      iteratedFwd directions (latticeLaplacian f) x := by
  induction directions generalizing x with
  | nil => rfl
  | cons i directions ih =>
    simp only [iteratedFwd, latticeLaplacian_fwd, fwd, ih]



/-- The symmetric second difference of a basis element lowers its coordinate degree by two. -/
theorem latticeBinomial_second (a : Fin d →₀ ℕ) (i : Fin d) (x : Fin d → ℤ) :
    latticeBinomial a (x + unit i) - 2 * latticeBinomial a x +
      latticeBinomial a (x - unit i) =
      if 2 ≤ a i then latticeBinomial (a - Finsupp.single i 2) x else 0 := by
  classical
  let g : Fin d → ℤ → ℝ := fun j z => (centeredBinomial (a j)).eval (z : ℝ)
  let R : ℝ := ∏ j ∈ univ.erase i, g j (x j)
  have hprod (y : Fin d → ℤ) : latticeBinomial a y =
      g i (y i) * ∏ j ∈ univ.erase i, g j (y j) :=
    (mul_prod_erase univ (fun j => g j (y j)) (mem_univ i)).symm
  have hshift (z : ℤ) :
      (∏ j ∈ univ.erase i, g j ((x + z • unit i) j)) = R := by
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp [unit, hji]
  have hp : latticeBinomial a (x + unit i) = g i (x i + 1) * R := by
    rw [hprod]
    simpa [unit] using congrArg (fun t : ℝ => g i (x i + 1) * t) (hshift 1)
  have hm : latticeBinomial a (x - unit i) = g i (x i - 1) * R := by
    rw [hprod]
    simpa [unit, sub_eq_add_neg] using congrArg (fun t : ℝ => g i (x i - 1) * t) (hshift (-1))
  have hz : latticeBinomial a x = g i (x i) * R := hprod x
  rw [hp, hz, hm]
  by_cases hi : 2 ≤ a i
  · rw [if_pos hi]
    have hsub : latticeBinomial (a - Finsupp.single i 2) x =
        (centeredBinomial (a i - 2)).eval (x i : ℝ) * R := by
      unfold latticeBinomial
      rw [← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp [Finsupp.tsub_apply]
      · apply prod_congr rfl
        intro j hj
        have hji : j ≠ i := (mem_erase.mp hj).1
        simp [g, Finsupp.tsub_apply, hji]
    rw [hsub]
    have h := centeredBinomial_second_difference (a i - 2) (x i : ℝ)
    have he : a i - 2 + 2 = a i := by omega
    rw [he] at h
    have hh := congrArg (fun t : ℝ => t * R) h
    simp only [g, Int.cast_add, Int.cast_sub, Int.cast_one]
    nlinarith [hh]
  · rw [if_neg hi]
    have hsmall : a i = 0 ∨ a i = 1 := by omega
    rcases hsmall with h | h <;>
      simp [g, h, Int.cast_add, Int.cast_sub, Int.cast_one] <;> ring



/-- A coordinate second difference shifts Newton coefficients by two. -/
theorem latticeNewtonSum_second (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ)
    (i : Fin d) (x : Fin d → ℤ) :
    latticeNewtonSum (k + 2) c (x + unit i) - 2 * latticeNewtonSum (k + 2) c x +
      latticeNewtonSum (k + 2) c (x - unit i) =
      latticeNewtonSum k (fun b => c (b + Finsupp.single i 2)) x := by
  classical
  unfold latticeNewtonSum
  rw [← sum_latticePolynomialIndices_sub_single k i
    (fun b => c (b + Finsupp.single i 2) * latticeBinomial b x)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases hi : 2 ≤ a i
  · simp only [hi, if_true]
    have h := latticeBinomial_second a i x
    simp only [hi, if_true] at h
    have he : a - Finsupp.single i 2 + Finsupp.single i 2 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    rw [he]
    have hh := congrArg (fun t : ℝ => c a * t) h
    nlinarith [hh]
  · simp only [hi, if_false]
    have h := latticeBinomial_second a i x
    simp only [hi, if_false] at h
    have hh := congrArg (fun t : ℝ => c a * t) h
    nlinarith [hh]

/-- The lattice Laplacian acts on Newton coefficients by summing coordinate shifts. -/
theorem latticeLaplacian_latticeNewtonSum (k : ℕ) (c : (Fin d →₀ ℕ) → ℝ)
    (x : Fin d → ℤ) :
    latticeLaplacian (latticeNewtonSum (k + 2) c) x =
      latticeNewtonSum k (fun b => ∑ i, c (b + Finsupp.single i 2)) x := by
  classical
  simp only [latticeLaplacian]
  simp_rw [show ∀ i, latticeNewtonSum (k + 2) c (x + unit i) +
      latticeNewtonSum (k + 2) c (x - unit i) - 2 * latticeNewtonSum (k + 2) c x =
      latticeNewtonSum k (fun b => c (b + Finsupp.single i 2)) x by
    intro i
    have h := latticeNewtonSum_second k c i x
    linarith]
  simp only [latticeNewtonSum, sum_mul]
  exact sum_comm



/-- Centered lattice differences commute with the lattice Laplacian. -/
theorem latticeLaplacian_centeredLatticeDifference (a : Fin d →₀ ℕ)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeLaplacian (centeredLatticeDifference a f) x =
      centeredLatticeDifference a (latticeLaplacian f) x := by
  unfold centeredLatticeDifference
  rw [← latticeLaplacian_iteratedFwd]
  simp only [latticeLaplacian]
  apply sum_congr rfl
  intro i _
  rw [latticeDifferenceCenter_add_unit, latticeDifferenceCenter_sub_unit]

/-- A centered difference samples only the box whose radius is its total order. -/
theorem centeredLatticeDifference_eq_zero_of_eq_zero_on_box
    (a : Fin d →₀ ℕ) (f : (Fin d → ℤ) → ℝ) (k : ℕ)
    (ha : a.sum (fun _ n => n) ≤ k)
    (hf : ∀ y ∈ supBox 0 k, f y = 0) : centeredLatticeDifference a f 0 = 0 := by
  have hzero : centeredLatticeDifference a (fun _ => 0) 0 = 0 := by
    simpa using centeredLatticeDifference_const_mul a 0 (fun _ => 0) 0
  rw [← hzero]
  unfold centeredLatticeDifference
  apply iteratedFwd_eq_of_eqOn_stencil
  intro b hb
  apply hf
  simp only [supBox, Fintype.mem_piFinset, mem_Icc]
  intro i
  have hbi : b i ≤ a i := by simpa [latticeDirectionList_count] using hb i
  have hai : a i ≤ k := by
    have hs : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)
    rw [Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)] at ha
    omega
  simp only [Pi.add_apply, Pi.zero_apply, latticeDifferenceCenter]
  omega

/-- Summing the two-step coefficient shifts gives the centered difference of the Laplacian. -/
theorem sum_centeredLatticeDifference_add_two (a : Fin d →₀ ℕ)
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (∑ i, centeredLatticeDifference (a + Finsupp.single i 2) f x) =
      centeredLatticeDifference a (latticeLaplacian f) x := by
  rw [← latticeLaplacian_centeredLatticeDifference]
  simp only [latticeLaplacian, centeredLatticeDifference_second]
  apply sum_congr rfl
  intro i _
  ring

/-- Newton expansions of degree at most one are lattice harmonic. -/
theorem latticeLaplacian_latticeNewtonSum_eq_zero_of_le_one (k : ℕ)
    (c : (Fin d →₀ ℕ) → ℝ) (hk : k ≤ 1) (x : Fin d → ℤ) :
    latticeLaplacian (latticeNewtonSum k c) x = 0 := by
  have he := sum_centeredLatticeDifference_add_two (0 : Fin d →₀ ℕ)
    (latticeNewtonSum k c) x
  simp only [zero_add, centeredLatticeDifference_zero] at he
  rw [← he]
  apply sum_eq_zero
  intro i _
  apply centeredLatticeDifference_latticeNewtonSum_eq_zero
  have h : multiDegree (Finsupp.single i 2) = 2 := multiDegree_single i 2
  change k < multiDegree (Finsupp.single i 2)
  omega

/-- Harmonicity on a box implies harmonicity of the centered Newton interpolant everywhere. -/
theorem latticeLaplacian_latticeNewtonInterpolant_eq_zero (k : ℕ)
    (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ y ∈ supBox 0 k, latticeLaplacian f y = 0) (x : Fin d → ℤ) :
    latticeLaplacian (latticeNewtonInterpolant k f) x = 0 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact latticeLaplacian_latticeNewtonSum_eq_zero_of_le_one k _ (by omega) x
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
    have hk' : k = n + 2 := by omega
    rw [hk'] at hf ⊢
    change latticeLaplacian (latticeNewtonSum (n + 2)
      (fun a => centeredLatticeDifference a f 0)) x = 0
    rw [latticeLaplacian_latticeNewtonSum]
    unfold latticeNewtonSum
    apply sum_eq_zero
    intro b hb
    change (∑ i, centeredLatticeDifference (b + Finsupp.single i 2) f 0) *
      latticeBinomial b x = 0
    rw [sum_centeredLatticeDifference_add_two]
    have hdeg := mem_latticePolynomialIndices.mp hb
    rw [centeredLatticeDifference_eq_zero_of_eq_zero_on_box b (latticeLaplacian f) (n + 2)
      (by omega) hf, zero_mul]


end Rigidity.Proofs.Regularity
