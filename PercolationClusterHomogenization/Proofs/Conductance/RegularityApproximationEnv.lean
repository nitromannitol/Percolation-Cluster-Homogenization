import PercolationClusterHomogenization.Proofs.Conductance.RegularityHarmonicEnv
import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallVolumeSeminorm
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumPolynomial
import PercolationClusterHomogenization.Proofs.Regularity.LocalApproximationFromLifts
import PercolationClusterHomogenization.Proofs.Regularity.LocalApproximationLowerDegree
import PercolationClusterHomogenization.Proofs.Regularity.GlobalApproximationClosure
import PercolationClusterHomogenization.Proofs.Regularity.ComponentSharpApproximation

/-!
# Local approximation and classification on the open component with conductances

The weighted versions of `ComponentLocalApproximation`, `ComponentSharpApproximation` and of the
classification of `GlobalApproximationClosure`: the unit statements with `envComponentLaplacian a C`
and `IsEnvHarmonicInBall a C` in place of `componentLaplacian C` and `IsHarmonicInBall C`. The norm
estimates are those of the unit proofs.
-/

namespace Rigidity.Conductance

open Finset Filter LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Proofs.Regularity
open scoped Topology

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Relative harmonic lifts and mesoscopic decay imply a single approximant on the whole
interval of radii, in the counting-normalized cluster norm. -/
theorem exists_envComponentLocalApproximation_of_lifts (k : ℕ) {CG K L α δ β κ : ℝ}
    (hCG : 0 ≤ CG) (hK : 0 < K) (hL : 0 ≤ L) (hα : 0 < α) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Environment d lam) (Cl : OpenComponent (openEdges a))
      (Q : AddSubgroup (Cl → ℝ)) (X : ℝ), 1 ≤ X →
      (∀ r : ℝ, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall Cl 0 r).card) →
      (∀ w ∈ Q, ∀ x : Cl, envComponentLaplacian a Cl w x = 0) →
      (∀ w ∈ Q, ∀ r s : ℝ, X ≤ r → r ≤ s →
        clusterBallVolumeL2 Cl s w ≤ CG * (s / r) ^ k * clusterBallVolumeL2 Cl r w) →
      (∀ R : ℝ, 2 * X ≤ R → ∀ u : Cl → ℝ, IsEnvHarmonicInBall a Cl R u →
        let D (r : ℝ) := ⨅ w : clusterContinuumHarmonicPoly Cl k, clusterBallVolumeL2 Cl r (u - w)
        ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          D r ≤ K * (r / R) ^ (k + 1) * D R + K * r ^ (-α) * (r / R) * clusterBallVolumeL2 Cl R u) →
      (∀ r : ℝ, X ≤ r → ∀ p ∈ clusterContinuumHarmonicPoly Cl k,
        ∃ w ∈ Q, clusterBallVolumeL2 Cl r (p - w) ≤ L * r ^ (-δ) * clusterBallVolumeL2 Cl r p) →
      ∀ R : ℝ, 2 * X ≤ R → ∀ u : Cl → ℝ, IsEnvHarmonicInBall a Cl R u →
        ∃ w ∈ Q, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
          componentBallL2 Cl 0 r (u - w) ≤
            C * (r / R) ^ ((k : ℝ) + β) * componentBallL2 Cl 0 R u := by
  have hd : 0 ≤ (d : ℝ) / 2 := by positivity
  obtain ⟨B, hB, hLocal⟩ := exists_local_approximation_of_relative_lifts (γ := (d : ℝ) / 2) k
    (CV := 1) one_pos hCG hd hK hL hα hδ hβ hβ₁
  let D := √(1 / κ)
  have hD : 0 < D := Real.sqrt_pos.2 (one_div_pos.2 hκ)
  refine ⟨D * B * 5 ^ d, by positivity, ?_⟩
  intro a Cl Q X hX hCard hGlob hGrow hMeso hLift R hR u hu
  let N := clusterBallVolumeSeminorm Cl
  let P := clusterContinuumHarmonicPoly Cl k
  let A (t : ℝ) := {u : Cl → ℝ | IsEnvHarmonicInBall a Cl t u}
  have hX₀ := zero_lt_one.trans_le hX
  have hR₁ : 1 ≤ R := by linarith
  have hmono : RadiusMonotone N X R 1 ((d : ℝ) / 2) := radiusMonotone_clusterBallVolumeSeminorm Cl
      hX₀
  have hgrowth : PolynomialGrowth N Q k X R CG := by
    intro w hw r s hr hrs _
    have hr₀ := hX₀.trans_le hr
    have hs₀ := hr₀.trans_le hrs
    simpa only [N, clusterBallVolumeSeminorm_apply Cl hr₀.le,
    clusterBallVolumeSeminorm_apply Cl hs₀.le]
      using hGrow w hw r s hr hrs
  have hsub (t : ℝ) (u : Cl → ℝ) (hu : u ∈ A t) (w : Cl → ℝ) (hw : w ∈ Q) :
      u - w ∈ A t := by
    intro x hx hnb
    exact (envComponentLaplacian_sub a Cl u w x).trans (by rw [hu x hx hnb, hGlob w hw x, sub_self])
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
    (fun _ ht x hx hnb => hu x (Rigidity.Proofs.Regularity.componentEuclideanBall_mono Cl 0 ht hx)
      (fun y hy => Rigidity.Proofs.Regularity.componentEuclideanBall_mono Cl 0 ht (hnb y hy)))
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

/-- The preliminary local estimate in degree k+1 and removal of the highest lift give
the sharp estimate in degree k with a single approximant across all smaller balls. -/
theorem exists_envComponentSharpApproximation (k : ℕ) {β K L κ : ℝ}
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
      (P Q : AddSubgroup (C → ℝ)) {X : ℝ}, 1 ≤ X →
      (∀ r, X ≤ r → κ * r ^ d ≤ (componentEuclideanBall C 0 r).card) →
      (∀ v ∈ Q, ∀ s, X ≤ s → ∃ w ∈ P, ∀ r, X ≤ r → r ≤ s →
        componentBallL2 C 0 r (v - w) ≤ L * (r / s) ^ (k + 1) * componentBallL2 C 0 s v) →
      (∀ R : ℝ, 2 * X ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
        ∃ v ∈ Q, ∀ r, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (u - v) ≤
            K * (r / R) ^ (((k + 1 : ℕ) : ℝ) + β) * componentBallL2 C 0 R u) →
      ∀ R, 2 * X ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
        ∃ w ∈ P, ∀ r, X ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (u - w) ≤ B * (r / R) ^ (k + 1) * componentBallL2 C 0 R u := by
  let CV := √(1 / κ) * (5 : ℝ) ^ d
  let γ : ℝ := (d : ℝ) / 2
  let B := K + L * 2 ^ (k + 1) * (CV * 2 ^ γ + K)
  have hB : 0 ≤ B := by dsimp [B, CV]; positivity
  refine ⟨B, hB, ?_⟩
  intro a C P Q X hX hCard hTop hPre R hR u hu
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

/-- A finite-dimensional space with the sharp local approximation and the matching growth
on larger balls is the space of globally harmonic functions with source growth. -/
theorem eq_envHarmonicGrowthSpace_of_localApproximation (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ)
    (Q : Submodule ℝ (C → ℝ)) [FiniteDimensional ℝ Q]
    {X K CG : ℝ}
    (hHarm : ∀ w ∈ Q, ∀ x : C, envComponentLaplacian a C w x = 0)
    (hGrowth : ∀ w ∈ Q, ∀ R : ℝ, X ≤ R →
      componentBallL2 C 0 R w ≤ CG * (R / X) ^ k * componentBallL2 C 0 X w)
    (hApprox : ∀ R : ℝ, 2 * X ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
      ∃ w ∈ Q, ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
        componentBallL2 C 0 r (u - w) ≤ K * (r / R) ^ (k + 1) * componentBallL2 C 0 R u) :
    Q = envHarmonicGrowthSpace a C k := by
  ext w
  constructor
  · intro hw
    refine ⟨hHarm w hw, componentL2Subpolynomial_of_eventually_le_pow C k w
      (K := CG * componentBallL2 C 0 X w / X ^ k) ?_⟩
    filter_upwards [eventually_ge_atTop X] with R hR
    refine (hGrowth w hw R hR).trans_eq ?_
    rw [div_pow]
    ring
  · intro hw
    exact mem_submodule_of_componentBallL2_approximation C k Q w hw.2 fun R hR =>
      hApprox R hR w (fun x _ _ => hw.1 x)

end Rigidity.Conductance
