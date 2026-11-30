import PercolationClusterHomogenization.Proofs.Regularity.NewtonContinuumCoefficients
import PercolationClusterHomogenization.Proofs.Regularity.ClusterLatticeNewtonHarmonicPoly

/-!
# Continuum harmonic polynomial restrictions to the cluster

The continuum polynomials use the coordinate Laplacian. Their restrictions and the
lattice Newton polynomial restrictions can be paired in both directions.
-/

namespace Rigidity.Proofs.Regularity

open Finset MvPolynomial LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

@[simp] theorem polynomialLaplacian_add (p q : MvPolynomial (Fin d) ℝ) :
    polynomialLaplacian (p + q) = polynomialLaplacian p + polynomialLaplacian q := by
  simp [polynomialLaplacian, sum_add_distrib]

@[simp] theorem polynomialLaplacian_neg (p : MvPolynomial (Fin d) ℝ) :
    polynomialLaplacian (-p) = -polynomialLaplacian p := by
  simp [polynomialLaplacian]

@[simp] theorem polynomialLaplacian_C (a : ℝ) :
    polynomialLaplacian (C a : MvPolynomial (Fin d) ℝ) = 0 := by
  simp [polynomialLaplacian]

/-- Restrictions to the cluster of harmonic coordinate polynomials of degree at most `k`. -/
noncomputable def clusterContinuumHarmonicPoly (C : OpenComponent ω) (k : ℕ) :
    AddSubgroup (C → ℝ) where
  carrier := {w | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ k ∧ polynomialLaplacian p = 0 ∧
    ∀ x, w x = eval (fun i => (x.val i : ℝ)) p}
  zero_mem' := ⟨MvPolynomial.C 0, by simp, by simp [polynomialLaplacian], by simp⟩
  add_mem' := by
    rintro u v ⟨p, hp, hΔp, hu⟩ ⟨q, hq, hΔq, hv⟩
    refine ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), by simp [hΔp, hΔq], ?_⟩
    intro x
    simp [Pi.add_apply, hu x, hv x]
  neg_mem' := by
    rintro u ⟨p, hp, hΔp, hu⟩
    have hs : (-p).support ⊆ p.support := by
      intro a ha
      simpa only [mem_support_iff, coeff_neg, neg_ne_zero] using ha
    refine ⟨-p, (totalDegree_le_of_support_subset hs).trans hp, by simp [hΔp], ?_⟩
    intro x
    simp [Pi.neg_apply, hu x]

theorem clusterConstants_le_clusterContinuumHarmonicPoly (C : OpenComponent ω) (k : ℕ) :
    clusterConstants C ≤ clusterContinuumHarmonicPoly C k := by
  rintro w ⟨a, ha⟩
  exact ⟨MvPolynomial.C a, by simp, by simp, fun x => by rw [ha x, eval_C]⟩

/-- A Newton coefficient supported at degree zero gives the constant function in any degree. -/
theorem latticeNewtonSum_const_coeff (k : ℕ) (a : ℝ) :
    latticeNewtonSum (d := d) k (fun b => if b = 0 then a else 0) = fun _ => a := by
  classical
  funext x
  rw [latticeNewtonSum, sum_eq_single 0]
  · simp [latticeBinomial]
  · intro b _ hb
    rw [if_neg hb, zero_mul]
  · simp [mem_latticePolynomialIndices]

theorem clusterConstants_le_clusterLatticeNewtonHarmonicPoly [NeZero d]
    (C : OpenComponent ω) (k : ℕ) : clusterConstants C ≤ clusterLatticeNewtonHarmonicPoly C k := by
  rintro w ⟨a, ha⟩
  classical
  refine (mem_clusterLatticeNewtonHarmonicPoly_iff C k w).2
    ⟨fun b => if b = 0 then a else 0, fun x => ?_, fun x => ?_⟩
  · rw [latticeNewtonSum_const_coeff, ha x]
  · rw [latticeNewtonSum_const_coeff]
    simp [latticeLaplacian]
    ring

end Rigidity.Proofs.Regularity
