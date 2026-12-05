import PercolationClusterHomogenization.Proofs.Conductance.Integrability

/-!
# The means `E[ν(□_n, p)]` and `E[−μ(□_n, q)]`

The expectations of `ν` and `−μ` on the triadic cube `□_n = ⟨n, 0⟩` under the environment law
(AD18.tex:2674–2696), with the bounds `0 ≤ E[ν] ≤ d (Σ |p_i|)²` and `0 ≤ E[−μ]`. The latter uses
only that the partition event holds almost surely (`envMu_nonpos`), not integrability of `μ`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- AD18.tex:2674–2687: `E[ν(□_n, p)]`. -/
noncomputable def envNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (p : Fin d → ℝ) : ℝ :=
  ∫ a, envNu a (⟨n, 0⟩ : TriadicCube d).toIntegerCube.vertices p
    ∂(environmentLaw d lam P₀ h.carried)

/-- AD18.tex:2696: `E[−μ(□_n, q)]` (the sign makes it nonnegative). -/
noncomputable def envNegMuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q : Fin d → ℝ) : ℝ :=
  ∫ a, -envMu a (⟨n, 0⟩ : TriadicCube d).toIntegerCube.vertices q
    ∂(environmentLaw d lam P₀ h.carried)

/-- `E[ν(□_n, p)] ≥ 0`. -/
theorem envNuMean_nonneg [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (p : Fin d → ℝ) : 0 ≤ envNuMean h n p :=
  integral_nonneg fun a => envNu_nonneg a _ p

/-- `E[ν(□_n, p)] ≤ d (Σ |p_i|)²`. -/
theorem envNuMean_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (p : Fin d → ℝ) :
    envNuMean h n p ≤ d * (∑ i, |p i|) ^ 2 := by
  have hint := integral_mono_of_nonneg (μ := environmentLaw d lam P₀ h.carried)
    (Filter.Eventually.of_forall fun a => envNu_nonneg a
      (⟨n, 0⟩ : TriadicCube d).toIntegerCube.vertices p)
    (integrable_const (d * (∑ i, |p i|) ^ 2 : ℝ))
    (Filter.Eventually.of_forall fun a => envNu_le a
      (⟨n, 0⟩ : TriadicCube d).toIntegerCube.vertices p)
  rw [integral_const, probReal_univ, one_smul] at hint
  exact hint

/-- `E[−μ(□_n, q)] ≥ 0`. -/
theorem envNegMuMean_nonneg [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (n : ℕ) (q : Fin d → ℝ) : 0 ≤ envNegMuMean h n q := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_partitionEvent_environmentLaw h] with a ha
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  exact neg_nonneg.2 (envMu_nonpos hd ha _ q)

end Rigidity.Conductance
