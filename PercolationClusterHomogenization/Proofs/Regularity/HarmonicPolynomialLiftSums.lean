import PercolationClusterHomogenization.Proofs.Regularity.HomogeneousHarmonicPolynomials

/-!
# Combining homogeneous lifts into polynomial lifts
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial

variable {d : ℕ}

/-- The continuum harmonic polynomials of total degree at most k. -/
noncomputable def harmonicPolynomials (d k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  restrictTotalDegree (Fin d) ℝ k ⊓ LinearMap.ker (polynomialLaplacianLinear d)

@[simp] theorem mem_harmonicPolynomials (k : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    p ∈ harmonicPolynomials d k ↔ p.totalDegree ≤ k ∧ polynomialLaplacian p = 0 := by
  simp [harmonicPolynomials, mem_restrictTotalDegree]

instance (k : ℕ) : Module.Finite ℝ (harmonicPolynomials d k) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)

/-- Taking the homogeneous part of a harmonic polynomial is a linear map within the
corresponding harmonic subspaces. -/
noncomputable def harmonicHomogeneousComponent (d k j : ℕ) :
    harmonicPolynomials d k →ₗ[ℝ] homogeneousHarmonicPolynomials d j :=
  ((homogeneousComponent j).comp (harmonicPolynomials d k).subtype).codRestrict _
    (fun p => homogeneousComponent_mem_homogeneousHarmonicPolynomials p.val
      ((mem_harmonicPolynomials k _).1 p.property).2 j)

@[simp] theorem harmonicHomogeneousComponent_val {k j : ℕ} (p : harmonicPolynomials d k) :
    (harmonicHomogeneousComponent d k j p).val = homogeneousComponent j p.val := rfl

private theorem sum_homogeneousComponent_of_totalDegree_le (p : MvPolynomial (Fin d) ℝ)
    {k : ℕ} (hp : p.totalDegree ≤ k) :
    ∑ j ∈ range (k + 1), homogeneousComponent j p = p := by
  calc
    _ = ∑ j ∈ range (p.totalDegree + 1), homogeneousComponent j p :=
      (sum_subset (range_subset_range.2 (Nat.succ_le_succ hp)) (fun j _ hj' =>
        homogeneousComponent_eq_zero j p (by
          have hn := Nat.not_lt.1 (fun h => hj' (mem_range.2 h))
          omega))).symm
    _ = _ := sum_homogeneousComponent p

/-- Removing the top homogeneous part of a harmonic polynomial lowers its degree by one. -/
theorem sub_homogeneousComponent_mem_harmonicPolynomials {k : ℕ}
    (p : harmonicPolynomials d (k + 1)) :
    p.val - homogeneousComponent (k + 1) p.val ∈ harmonicPolynomials d k := by
  have hp := (mem_harmonicPolynomials (k + 1) _).1 p.property
  have hSum := sum_homogeneousComponent_of_totalDegree_le p.val hp.1
  rw [sum_range_succ] at hSum
  rw [show p.val - homogeneousComponent (k + 1) p.val = _ from (sub_eq_iff_eq_add).2 hSum.symm]
  apply Submodule.sum_mem
  intro j hj
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
  have hjp := homogeneousComponent_isHomogeneous j p.val
  refine (mem_harmonicPolynomials k _).2
    ⟨?_, polynomialLaplacian_homogeneousComponent_eq_zero p.val hp.2 j⟩
  by_cases h : homogeneousComponent j p.val = 0
  · simp [h]
  · exact (hjp.totalDegree h).le.trans hjk

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The linear lift of a polynomial is the sum of the lifts of its homogeneous parts. -/
noncomputable def harmonicPolynomialLift (d k : ℕ)
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F) :
    harmonicPolynomials d k →ₗ[ℝ] F :=
  ∑ j ∈ range (k + 1), (lift j).comp (harmonicHomogeneousComponent d k j)

/-- In the next degree, the difference between a lift and the lift of the truncated
polynomial is precisely the lift of the top homogeneous part. -/
theorem harmonicPolynomialLift_sub_drop_top {k : ℕ}
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F)
    (p : harmonicPolynomials d (k + 1)) :
    harmonicPolynomialLift d (k + 1) lift p -
        harmonicPolynomialLift d k lift
          ⟨p.val - homogeneousComponent (k + 1) p.val,
            sub_homogeneousComponent_mem_harmonicPolynomials p⟩ =
      lift (k + 1) (harmonicHomogeneousComponent d (k + 1) (k + 1) p) := by
  simp only [harmonicPolynomialLift, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [sum_range_succ]
  have he :
      (∑ j ∈ range (k + 1), lift j (harmonicHomogeneousComponent d (k + 1) j p)) =
      ∑ j ∈ range (k + 1), lift j (harmonicHomogeneousComponent d k j
        ⟨p.val - homogeneousComponent (k + 1) p.val,
          sub_homogeneousComponent_mem_harmonicPolynomials p⟩) := by
    refine sum_congr rfl fun j hj => ?_
    congr 1
    apply Subtype.ext
    have hj' : j ≠ k + 1 := ne_of_lt (mem_range.1 hj)
    simp only [harmonicHomogeneousComponent_val, map_sub]
    rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (k + 1) p.val),
      if_neg hj', sub_zero]
  rw [← he, add_sub_cancel_left]

/-- The polynomial evaluation of a bounded-degree harmonic polynomial can also be computed
as the sum of the evaluations of its homogeneous parts. -/
theorem map_eq_sum_harmonicHomogeneousComponent (P : MvPolynomial (Fin d) ℝ →ₗ[ℝ] F)
    (k : ℕ) (p : harmonicPolynomials d k) :
    P p.val = ∑ j ∈ range (k + 1), P (harmonicHomogeneousComponent d k j p).val := by
  simpa only [harmonicHomogeneousComponent_val, map_sum] using congrArg P
    (sum_homogeneousComponent_of_totalDegree_le p.val ((mem_harmonicPolynomials k _).1 p.property).1).symm

end Rigidity.Proofs.Regularity
