import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallVolumeSeminorm
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumPolynomial
import PercolationClusterHomogenization.Proofs.Regularity.LocalApproximationFromLifts
import PercolationClusterHomogenization.Proofs.Regularity.ComponentGlobalHarmonic

/-!
# Preliminary local approximation on a percolation component
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ}

/-- Relative harmonic lifts and mesoscopic decay imply a single approximant on the whole
interval of radii, in the counting-normalized cluster norm. -/
theorem exists_componentLocalApproximation_of_lifts (k : ℕ) {CG K L α δ β κ : ℝ}
    (hCG : 0 ≤ CG) (hK : 0 < K) (hL : 0 ≤ L) (hα : 0 < α) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω : Configuration d} (Cl : OpenComponent ω)
      (Q : AddSubgroup (Cl → ℝ)) (X : ℝ), 1 ≤ X →
      (∀ r : ℝ, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall Cl 0 r).card) →
      (∀ w ∈ Q, ∀ x : Cl, componentLaplacian Cl w x = 0) →
      (∀ w ∈ Q, ∀ r s : ℝ, X ≤ r → r ≤ s →
        clusterBallVolumeL2 Cl s w ≤ CG * (s / r) ^ k * clusterBallVolumeL2 Cl r w) →
      (∀ R : ℝ, 2 * X ≤ R → ∀ u : Cl → ℝ, IsHarmonicInBall Cl R u →
        let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly Cl k, clusterBallVolumeL2 Cl r (u - w)
        ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          D r ≤ K * (r / R) ^ (k + 1) * D R + K * r ^ (-α) * (r / R) * clusterBallVolumeL2 Cl R u) →
      (∀ r : ℝ, X ≤ r → ∀ p ∈ clusterContinuumHarmonicPoly Cl k,
        ∃ w ∈ Q, clusterBallVolumeL2 Cl r (p - w) ≤ L * r ^ (-δ) * clusterBallVolumeL2 Cl r p) →
      ∀ R : ℝ, 2 * X ≤ R → ∀ u : Cl → ℝ, IsHarmonicInBall Cl R u →
        ∃ w ∈ Q, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          componentBallL2 Cl 0 r (u - w) ≤
            C * (r / R) ^ ((k : ℝ) + β) * componentBallL2 Cl 0 R u := by
  have hd : 0 ≤ (d : ℝ) / 2 := by positivity
  obtain ⟨B, hB, hLocal⟩ := exists_local_approximation_of_relative_lifts (γ := (d : ℝ) / 2) k
    (CV := 1) one_pos hCG hd hK hL hα hδ hβ hβ₁
  let D := √(1 / κ)
  have hD : 0 < D := Real.sqrt_pos.2 (one_div_pos.2 hκ)
  refine ⟨D * B * 5 ^ d, by positivity, ?_⟩
  intro ω Cl Q X hX hCard hGlob hGrow hMeso hLift R hR u hu
  let N := clusterBallVolumeSeminorm Cl
  let P := clusterContinuumHarmonicPoly Cl k
  let A (t : ℝ) := {u : Cl → ℝ | IsHarmonicInBall Cl t u}
  have hX₀ := zero_lt_one.trans_le hX
  have hR₁ : 1 ≤ R := by linarith
  have hmono : RadiusMonotone N X R 1 ((d : ℝ) / 2) := radiusMonotone_clusterBallVolumeSeminorm Cl hX₀
  have hgrowth : PolynomialGrowth N Q k X R CG := by
    intro w hw r s hr hrs _
    have hr₀ := hX₀.trans_le hr
    have hs₀ := hr₀.trans_le hrs
    simpa only [N, clusterBallVolumeSeminorm_apply Cl hr₀.le, clusterBallVolumeSeminorm_apply Cl hs₀.le]
      using hGrow w hw r s hr hrs
  have hsub (t : ℝ) (u : Cl → ℝ) (hu : u ∈ A t) (w : Cl → ℝ) (hw : w ∈ Q) :
      u - w ∈ A t := by
    intro x hx hnb
    exact (componentLaplacian_sub Cl u w x).trans (by rw [hu x hx hnb, hGlob w hw x, sub_self])
  have hdecay (t : ℝ) (_ : t ≤ R) (u : Cl → ℝ) (hu : u ∈ A t) (r : ℝ) (hr : X ≤ r)
      (hrt : r ≤ t / 2) :
      ballExcess N P r u ≤ K * (r / t) ^ (k + 1) * ballExcess N P t u +
        K * r ^ (-α) * (r / t) * N t u := by
    have hr₀ := hX₀.trans_le hr
    have ht₀ : 0 ≤ t := by linarith
    have h := hMeso t (by linarith) u hu r hr hrt
    simpa only [N, P, ballExcess, clusterBallVolumeSeminorm_apply Cl hr₀.le,
      clusterBallVolumeSeminorm_apply Cl ht₀] using h
  have hlift (r : ℝ) (hr : X ≤ r) (p : Cl → ℝ) (hp : p ∈ P) :
      ∃ w ∈ Q, N r (p - w) ≤ L * r ^ (-δ) * N r p := by
    have hr₀ := hX₀.trans_le hr
    simpa only [N, clusterBallVolumeSeminorm_apply Cl hr₀.le] using hLift r hr p hp
  obtain ⟨w, hw, hErr⟩ := hLocal N P Q A X R hX hR hmono hgrowth hsub hdecay hlift u
    (fun _ ht x hx hnb => hu x (componentEuclideanBall_mono Cl 0 ht hx)
      (fun y hy => componentEuclideanBall_mono Cl 0 ht (hnb y hy)))
  refine ⟨w, hw, fun r hr hrR => ?_⟩
  have hVol : clusterBallVolumeL2 Cl r (u - w) ≤ B * (r / R) ^ ((k : ℝ) + β) *
      clusterBallVolumeL2 Cl R u := by
    simpa only [N, clusterBallVolumeSeminorm_apply Cl (hX₀.trans_le hr).le,
      clusterBallVolumeSeminorm_apply Cl (zero_le_one.trans hR₁)] using hErr r hr hrR
  have hTop := clusterBallVolumeL2_le_five_pow Cl hR₁ u
  have hrR₀ : 0 ≤ r / R := div_nonneg (hX₀.trans_le hr).le (zero_le_one.trans hR₁)
  calc
    _ ≤ D * clusterBallVolumeL2 Cl r (u - w) :=
      componentBallL2_le_of_card_pow Cl (hX₀.trans_le hr) hκ (hCard r hr) _
    _ ≤ D * (B * (r / R) ^ ((k : ℝ) + β) * ((5 : ℝ) ^ d * componentBallL2 Cl 0 R u)) :=
      mul_le_mul_of_nonneg_left (hVol.trans (mul_le_mul_of_nonneg_left hTop (by positivity))) hD.le
    _ = _ := by ring

end Rigidity.Proofs.Regularity
