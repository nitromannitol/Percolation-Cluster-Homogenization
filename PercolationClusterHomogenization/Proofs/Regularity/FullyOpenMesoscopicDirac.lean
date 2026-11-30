import PercolationClusterHomogenization.Proofs.Regularity.FullyOpenLatticeTransfer
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumPolynomial
import PercolationClusterHomogenization.Proofs.Regularity.OrderOneOrigin
import PercolationClusterHomogenization.Proofs.Density.ScaleInputsFaithful
import LatticeProb.Prob.Percolation.LatticeBondProbability

/-!
# Mesoscopic polynomial decay under the fully open bond law

A deterministic lattice estimate transfers to one almost-sure event under the bond law at
parameter one. The deterministic radius is a measurable scale with stretched-exponential bounds.
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ} [NeZero d]

/-- A deterministic all-degree continuum excess estimate on the full lattice gives the
corresponding almost-sure estimate under the fully open bond law. -/
theorem mesoscopicContinuumPolynomialDecay_one_of_lattice (X : ℝ) (hX : 1 ≤ X)
    (K : ℕ → ℝ) (hK : ∀ k, 0 < K k)
    (hDet : ∀ (k : ℕ) (R : ℝ), 2 * X ≤ R →
      ∀ u : latticeComponent d → ℝ, IsHarmonicInBall (latticeComponent d) R u →
        let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly (latticeComponent d) k,
          clusterBallVolumeL2 (latticeComponent d) r (u - w)
        ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          D r ≤ K k * (r / R) ^ (k + 1) * D R +
            K k * r ^ (-(1 : ℝ)) * (r / R) * clusterBallVolumeL2 (latticeComponent d) R u) :
    ∃ s Θ : ℝ, 0 < s ∧ 0 < Θ ∧
      Measurable (fun _ : Configuration d => X) ∧
      (∀ _ : Configuration d, 1 ≤ X) ∧ IsOsBond d 1 (fun _ => X) s Θ ∧
      (∀ k, 0 < K k) ∧
      ∀ᵐ ω ∂latticeBondLaw d 1, ∀ h : HasUniqueInfiniteOpenComponent ω,
        let C := uniqueInfiniteComponent h
        ∀ (k : ℕ) (R : ℝ), 2 * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
          let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
          ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
            D r ≤ K k * (r / R) ^ (k + 1) * D R +
              K k * r ^ (-(1 : ℝ)) * (r / R) * clusterBallVolumeL2 C R u := by
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  refine ⟨1, X * 3, one_pos, by positivity, measurable_const, fun _ => hX, ?_, hK, ?_⟩
  · simpa using (isOsBond_const (d := d) (p := 1) hX0 one_pos)
  · rw [latticeBondLaw_one, ae_dirac_eq]
    change ∀ h : HasUniqueInfiniteOpenComponent (allOpen d), _
    intro h
    rw [uniqueInfiniteComponent_allOpen_eq_latticeComponent h]
    exact hDet

end Rigidity.Proofs.Regularity
