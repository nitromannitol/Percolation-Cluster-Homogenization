import PercolationClusterHomogenization.Proofs.Regularity.ComponentGlobalHarmonic
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicPolynomialLiftSums
import PercolationClusterHomogenization.Proofs.Regularity.PolynomialLinearCoefficients

/-!
# The constant lift and extension by one homogeneous degree
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation MvPolynomial

variable {d : ℕ} {ω : Configuration d}

/-- The constant polynomials lift by evaluation, with zero approximation error. -/
noncomputable def constantHarmonicPolynomialLift (C : OpenComponent ω) :
    homogeneousHarmonicPolynomials d 0 →ₗ[ℝ] componentGlobalHarmonic C :=
  ((restrictContinuumPolynomialLinear C).comp (homogeneousHarmonicPolynomials d 0).subtype).codRestrict _
    (fun p => by
      have hp := ((mem_homogeneousHarmonicPolynomials 0 p.val).1 p.property).1
      have hc := homogeneousComponent_eq_self hp
      rw [homogeneousComponent_zero] at hc
      have he (x : C) : restrictContinuumPolynomial C p.val x = coeff 0 p.val := by
        unfold restrictContinuumPolynomial
        calc
          _ = eval (fun i => (x.val i : ℝ)) (MvPolynomial.C (coeff 0 p.val)) := congrArg _ hc.symm
          _ = _ := eval_C _
      intro x
      change componentLaplacian C (restrictContinuumPolynomial C p.val) x = 0
      simp [componentLaplacian, he])

@[simp] theorem constantHarmonicPolynomialLift_apply (C : OpenComponent ω)
    (p : homogeneousHarmonicPolynomials d 0) :
    (constantHarmonicPolynomialLift C p).val = restrictContinuumPolynomial C p.val := rfl

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Replace one homogeneous lift while retaining the lifts in the other degrees. -/
noncomputable def replaceHomogeneousPolynomialLift
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F)
    (k : ℕ) (L : homogeneousHarmonicPolynomials d k →ₗ[ℝ] F) (j : ℕ) :
    homogeneousHarmonicPolynomials d j →ₗ[ℝ] F :=
  if h : j = k then h.symm ▸ L else lift j

@[simp] theorem replaceHomogeneousPolynomialLift_same
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F)
    (k : ℕ) (L : homogeneousHarmonicPolynomials d k →ₗ[ℝ] F) :
    replaceHomogeneousPolynomialLift lift k L k = L := by
  simp [replaceHomogeneousPolynomialLift]

theorem replaceHomogeneousPolynomialLift_of_ne
    (lift : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F)
    {k j : ℕ} (L : homogeneousHarmonicPolynomials d k →ₗ[ℝ] F) (h : j ≠ k) :
    replaceHomogeneousPolynomialLift lift k L j = lift j := by
  simp [replaceHomogeneousPolynomialLift, h]

/-- The lift of a degree-k polynomial uses only the homogeneous maps up to degree k. -/
theorem harmonicPolynomialLift_congr {k : ℕ}
    {lift lift' : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] F}
    (h : ∀ j ≤ k, lift j = lift' j) :
    harmonicPolynomialLift d k lift = harmonicPolynomialLift d k lift' := by
  unfold harmonicPolynomialLift
  exact sum_congr rfl fun j hj => by rw [h j (Nat.le_of_lt_succ (mem_range.1 hj))]

end Rigidity.Proofs.Regularity
