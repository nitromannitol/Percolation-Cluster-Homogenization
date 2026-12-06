import PercolationClusterHomogenization.Proofs.Conductance.TauIncrements

/-!
# Telescoping sums of the means of `μ` and `ν`, with conductances

The differences `E[μ(□_m)] - E[μ(□_n)]` and `E[ν(□_n)] - E[ν(□_m)]` as sums of the increments of
`TauIncrements` (Section 5 of Armstrong and Dario, AD18.tex); split off from `TauIncrements` for
length.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

theorem envCubeMuMean_sub_eq_sum [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n m : ℕ} (hnm : n ≤ m) (q : Fin d → ℝ) :
    envCubeMuMean h n q - envCubeMuMean h m q =
      ∑ k ∈ Finset.Ico n m, envCubeMuIncrement h k q := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ← ih]
    unfold envCubeMuIncrement
    ring

theorem envCubeNuMean_sub_eq_sum [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {n m : ℕ} (hnm : n ≤ m) (ξ : Fin d → ℝ) :
    envCubeNuMean h n ξ - envCubeNuMean h m ξ =
      ∑ k ∈ Finset.Ico n m, envCubeNuIncrement h k ξ := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ← ih]
    unfold envCubeNuIncrement
    ring

end Rigidity.Conductance
