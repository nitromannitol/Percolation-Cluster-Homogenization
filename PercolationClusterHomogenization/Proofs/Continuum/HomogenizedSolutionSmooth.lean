import PercolationClusterHomogenization.Proofs.Continuum.DirichletExistence
import PercolationClusterHomogenization.Proofs.Continuum.WeylLemma
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev

/-!
# The homogenized Dirichlet solution is smooth inside the cube

For supercritical unit-bond percolation in dimension at least two, every datum on a triadic
open cube has a homogenized Dirichlet solution, and that solution agrees almost everywhere
with a function that is smooth on the open cube and harmonic there.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory LatticeProb.Percolation

noncomputable section

variable {d : ℕ}

/-- The open triadic cube has finite volume. -/
theorem volume_triadicOpenCube_ne_top (m : ℕ) (corner : Point d) :
    volume (triadicOpenCube m corner) ≠ ⊤ := by
  haveI := isFiniteMeasure_triadicOpenCube m corner
  have h := measure_lt_top (volume.restrict (triadicOpenCube m corner)) Set.univ
  rw [Measure.restrict_apply_univ] at h
  exact h.ne

/-- **The homogenized Dirichlet solution and its smooth representative.** -/
theorem exists_sameTrace_isHomogenizedHarmonic_smooth [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) (m : ℕ)
    (corner : Point d) (f : WeakW1 (triadicOpenCube m corner) 2) :
    ∃ v : WeakW1 (triadicOpenCube m corner) 2, SameTrace v f ∧ IsHomogenizedHarmonic prob v ∧
      ∃ h : Point d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) h (triadicOpenCube m corner) ∧
        (∀ x ∈ triadicOpenCube m corner, ∑ i, partialDeriv i (partialDeriv i h) x = 0) ∧
        v.value =ᵐ[volume.restrict (triadicOpenCube m corner)] h := by
  obtain ⟨v, hvt, hv⟩ := exists_sameTrace_isHomogenizedHarmonic hd hpc m corner f
  obtain ⟨a, ha, hs⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v hv
  exact ⟨v, hvt, hv, exists_contDiffOn_ae_eq_of_isScalarHarmonic
    (isOpen_triadicOpenCube m corner) (volume_triadicOpenCube_ne_top m corner) ha.ne' hs⟩

end
end PercolationClusterHomogenization.Continuum
