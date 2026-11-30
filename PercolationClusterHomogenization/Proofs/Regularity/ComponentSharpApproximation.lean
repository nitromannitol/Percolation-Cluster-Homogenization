import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallVolumeSeminorm
import PercolationClusterHomogenization.Proofs.Regularity.LocalApproximationLowerDegree
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville

/-!
# Sharp local approximation on an open component
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- Radius comparison in the counting-normalized norm follows from positive density
on the smaller ball and the lattice point count on the larger ball. -/
theorem radiusMonotone_componentBallSeminorm_of_card_pow (C : OpenComponent ω)
    {X R κ : ℝ} (hX : 1 ≤ X) (hκ : 0 < κ)
    (hCard : ∀ r, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall C 0 r).card) :
    RadiusMonotone (componentBallSeminorm C 0) X R (√(1 / κ) * 5 ^ d) ((d : ℝ) / 2) := by
  intro u r s hr hrs hR
  have hr₀ := (zero_lt_one.trans_le hX).trans_le hr
  have hs₁ := (hX.trans hr).trans hrs
  have hs₀ := zero_le_one.trans hs₁
  have h := (radiusMonotone_clusterBallVolumeSeminorm C (zero_lt_one.trans_le hX)
    (R := R)) u r s hr hrs hR
  simp only [clusterBallVolumeSeminorm_apply C hr₀.le, clusterBallVolumeSeminorm_apply C hs₀, one_mul] at h
  simp only [componentBallSeminorm_apply]
  calc
    _ ≤ √(1 / κ) * clusterBallVolumeL2 C r u :=
      componentBallL2_le_of_card_pow C hr₀ hκ (hCard r hr) u
    _ ≤ √(1 / κ) * ((s / r) ^ ((d : ℝ) / 2) * clusterBallVolumeL2 C s u) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ ≤ √(1 / κ) * ((s / r) ^ ((d : ℝ) / 2) * ((5 : ℝ) ^ d * componentBallL2 C 0 s u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (clusterBallVolumeL2_le_five_pow C hs₁ u)
        (by positivity)) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The preliminary local estimate in degree k+1 and removal of the highest lift give
the sharp estimate in degree k with a single approximant across all smaller balls. -/
theorem exists_componentSharpApproximation (k : ℕ) {β K L κ : ℝ}
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (P Q : AddSubgroup (C → ℝ)) {X : ℝ}, 1 ≤ X →
      (∀ r, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall C 0 r).card) →
      (∀ v ∈ Q, ∀ s, X ≤ s → ∃ w ∈ P, ∀ r, X ≤ r → r ≤ s →
        componentBallL2 C 0 r (v - w) ≤ L * (r / s) ^ (k + 1) * componentBallL2 C 0 s v) →
      (∀ R : ℝ, 2 * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
        ∃ v ∈ Q, ∀ r, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (u - v) ≤
            K * (r / R) ^ (((k + 1 : ℕ) : ℝ) + β) * componentBallL2 C 0 R u) →
      ∀ R, 2 * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
        ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (u - w) ≤ B * (r / R) ^ (k + 1) * componentBallL2 C 0 R u := by
  let CV := √(1 / κ) * (5 : ℝ) ^ d
  let γ : ℝ := (d : ℝ) / 2
  let B := K + L * 2 ^ (k + 1) * (CV * 2 ^ γ + K)
  have hB : 0 ≤ B := by dsimp [B, CV]; positivity
  refine ⟨B, hB, ?_⟩
  intro ω C P Q X hX hCard hTop hPre R hR u hu
  have hTop' : ∀ v ∈ Q, ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 →
      componentBallSeminorm C 0 r (v - w) ≤
        L * (r / (R / 2)) ^ (k + 1) * componentBallSeminorm C 0 (R / 2) v := by
    intro v hv
    simpa only [componentBallSeminorm_apply] using hTop v hv (R / 2) (by linarith)
  have hPre' : ∃ v ∈ Q, ∀ r, X ≤ r → r ≤ R / 2 →
      componentBallSeminorm C 0 r (u - v) ≤
        K * (r / R) ^ (((k + 1 : ℕ) : ℝ) + β) * componentBallSeminorm C 0 R u := by
    simpa only [componentBallSeminorm_apply] using hPre R hR u hu
  have h := exists_mem_forall_le_of_higher_degree_approximation (componentBallSeminorm C 0)
    P Q (k + 1) (zero_lt_one.trans_le hX) hR hβ hK hL
    (radiusMonotone_componentBallSeminorm_of_card_pow C (R := R) hX hκ hCard) hTop' u hPre'
  simpa only [componentBallSeminorm_apply] using h

end Rigidity.Proofs.Regularity
