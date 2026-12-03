import PercolationClusterHomogenization.Proofs.Continuum.AppendixAChildAverages

/-!
# Partition of a physical cube into triadic children

The half-open children partition the half-open parent, which agrees almost
everywhere with the open physical cube.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- A half-open interval at the parent scale. -/
def appendixAHalfOpenCube (d m : ℕ) : Set (Point d) :=
  {x | ∀ i, -((3 : ℝ) ^ m / 2) ≤ x i ∧ x i < (3 : ℝ) ^ m / 2}

/-- Three adjacent half-open intervals partition the interval of triple length. -/
theorem appendixA_interval_partition (a x : ℝ) (ha : 0 < a) :
    (- (3 * a / 2) ≤ x ∧ x < 3 * a / 2) ↔
      ∃ j : Fin 3, ((j : ℝ) - 1) * a - a / 2 ≤ x ∧
        x < ((j : ℝ) - 1) * a + a / 2 := by
  constructor
  · rintro ⟨hl, hu⟩
    by_cases h₁ : x < -a / 2
    · refine ⟨0, ?_⟩
      norm_num
      constructor <;> linarith
    · by_cases h₂ : x < a / 2
      · refine ⟨1, ?_⟩
        norm_num
        constructor <;> linarith
      · refine ⟨2, ?_⟩
        norm_num
        constructor <;> linarith
  · rintro ⟨j, hl, hu⟩
    fin_cases j <;> norm_num at hl hu <;> constructor <;> linarith

/-- Distinct adjacent intervals have empty intersection. -/
theorem appendixA_interval_disjoint (a : ℝ) (ha : 0 < a) {j k : Fin 3} (h : j ≠ k) :
    Disjoint (Set.Ico (((j : ℝ) - 1) * a - a / 2) (((j : ℝ) - 1) * a + a / 2))
      (Set.Ico (((k : ℝ) - 1) * a - a / 2) (((k : ℝ) - 1) * a + a / 2)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  fin_cases j <;> fin_cases k <;> norm_num at h <;> norm_num at hx hy <;> linarith

/-- Distinct physical children are disjoint. -/
theorem pairwise_disjoint_appendixAChild (d m : ℕ) :
    Pairwise (fun j k : Fin d → Fin 3 => Disjoint (appendixAChild d m j) (appendixAChild d m k)) := by
  intro j k hjk
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := by
    by_contra h
    apply hjk
    funext i
    exact Classical.not_not.mp (fun hi => h ⟨i, hi⟩)
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp (appendixA_interval_disjoint ((3 : ℝ) ^ m) (by positivity) hi)
    (hx i) (hy i)

/-- The union of the children is exactly the half-open parent, also in dimension zero. -/
theorem iUnion_appendixAChild (d m : ℕ) :
    (⋃ j : Fin d → Fin 3, appendixAChild d m j) = appendixAHalfOpenCube d (m + 1) := by
  ext x
  simp only [Set.mem_iUnion, appendixAChild, appendixAHalfOpenCube, Set.mem_setOf_eq]
  simp only [pow_succ]
  constructor
  · rintro ⟨j, hj⟩ i
    have h := (appendixA_interval_partition ((3 : ℝ) ^ m) (x i) (by positivity)).2 ⟨j i, hj i⟩
    constructor <;> linarith
  · intro hx
    have h : ∀ i, ∃ j : Fin 3, ((j : ℝ) - 1) * (3 : ℝ) ^ m - (3 : ℝ) ^ m / 2 ≤ x i ∧
        x i < ((j : ℝ) - 1) * (3 : ℝ) ^ m + (3 : ℝ) ^ m / 2 := by
      intro i
      apply (appendixA_interval_partition ((3 : ℝ) ^ m) (x i) (by positivity)).1
      have := hx i
      constructor <;> linarith
    exact Classical.axiomOfChoice h

/-- The open and half-open physical cubes agree almost everywhere. -/
theorem appendixACube_ae_eq_halfOpen (d m : ℕ) :
    appendixACube d m =ᵐ[volume] appendixAHalfOpenCube d m := by
  have hopen : appendixACube d m = Set.pi Set.univ (fun _ : Fin d =>
      Set.Ioo (-((3 : ℝ) ^ m / 2)) ((3 : ℝ) ^ m / 2)) := by
    ext x
    simp only [appendixACube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ioo, abs_lt]
  have hhalf : appendixAHalfOpenCube d m = Set.pi Set.univ (fun _ : Fin d =>
      Set.Ico (-((3 : ℝ) ^ m / 2)) ((3 : ℝ) ^ m / 2)) := by
    ext x
    simp [appendixAHalfOpenCube]
  rw [hopen, hhalf]
  exact Measure.pi_Ioo_ae_eq_pi_Icc.trans Measure.pi_Ico_ae_eq_pi_Icc.symm

/-- The children cover the open parent up to a null set. -/
theorem appendixACube_ae_eq_iUnion_children (d m : ℕ) :
    appendixACube d (m + 1) =ᵐ[volume] ⋃ j, appendixAChild d m j := by
  rw [iUnion_appendixAChild]
  exact appendixACube_ae_eq_halfOpen d (m + 1)

/-- Integrability on every child implies integrability on the open parent. -/
theorem integrableOn_appendixACube_of_children {d m : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f : Point d → E)
    (hint : ∀ j, IntegrableOn f (appendixAChild d m j)) :
    IntegrableOn f (appendixACube d (m + 1)) := by
  rw [integrableOn_congr_set_ae (appendixACube_ae_eq_iUnion_children d m)]
  exact integrableOn_finite_iUnion.mpr hint

/-- The outer-scale average is bounded by the root mean square of the actual child averages. -/
theorem appendixA_outer_scale_le_child_rms_of_integrable {d m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Point d → E)
    (hint : ∀ j, IntegrableOn f (appendixAChild d m j)) :
    (3 : ℝ) ^ (m + 1) * ‖appendixAAverage (m + 1) (appendixACube d (m + 1)) f‖ ≤
      3 * ((3 : ℝ) ^ m * Real.sqrt (((3 : ℝ) ^ d)⁻¹ *
        ∑ j, ‖appendixAAverage m (appendixAChild d m j) f‖ ^ 2)) :=
  appendixA_outer_scale_le_child_rms f (pairwise_disjoint_appendixAChild d m)
    (appendixACube_ae_eq_iUnion_children d m) hint

end
end PercolationClusterHomogenization.Continuum
