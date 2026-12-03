import PercolationClusterHomogenization.Proofs.Continuum.EuclideanBallScaledCutoff
import PercolationClusterHomogenization.Proofs.Continuum.ForcedCaccioppoli

/-!
# Localized energy with Euclidean ball cutoffs

Smooth cutoffs on Euclidean balls can be used in the zero-trace forced energy estimate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal ContDiff

/-- A ball cutoff satisfying the localized energy estimate for a forced equation. -/
theorem exists_euclideanBall_cutoff_energy (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Point d) (r : ℝ), 0 < r →
      ∀ {U : Set (Point d)} (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)),
      HasZeroTrace u → IsScalarForced 1 u F hF →
      ∃ η : Point d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ euclideanBall z (r / 2), η x = 1) ∧
        tsupport η ⊆ euclideanBall z r ∧
        (∀ i x, |partialDeriv i η x| ≤ C / r) ∧
        Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2) (volume.restrict U) ∧
        Integrable (fun x => u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
          (volume.restrict U) ∧
        Integrable (fun x => η x ^ 2 * ∑ i, (F i x) ^ 2) (volume.restrict U) ∧
        (∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2) ≤
          10 * (∫ x in U, u.value x ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) +
          4 * (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) := by
  obtain ⟨C, hC, hcut⟩ := exists_euclideanBall_cutoff d
  refine ⟨C, hC, ?_⟩
  intro z r hr U u F hF htrace hu
  obtain ⟨η, hη, hηc, hηrange, hηone, hηsupport, hηderiv⟩ := hcut z r hr
  exact ⟨η, hη, hηc, hηrange, hηone, hηsupport, hηderiv,
    isScalarForced_compact_cutoff_energy u F hF htrace hu η hη hηc⟩

end PercolationClusterHomogenization.Continuum
