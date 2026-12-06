import PercolationClusterHomogenization.Proofs.Conductance.RegularityApproximationEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityCorrectedLiftsEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityLiftsEnv
import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialLifts
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputsAt
import PercolationClusterHomogenization.Proofs.Regularity.SingleApproximantScale

/-!
# Higher-order regularity from lifts on the open component with conductances

The weighted versions of `ComponentLiftApproximation` and `ComponentPolynomialRegularity`: if every
homogeneous harmonic polynomial of degree at most `k + 1` has a global lift with controlled error,
then the three clauses of `EnvComponentPolynomialRegularityAt` hold above a deterministic multiple
of the scale. The estimates on the norms are those of the unit proofs.
-/

namespace Rigidity.Conductance

open Finset Filter LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Proofs.Regularity
open scoped Topology

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Relative errors for the homogeneous lifts through degree `k`. -/
def EnvHomogeneousPolynomialLiftErrors (a : Environment d lam) (C : OpenComponent (openEdges a))
    (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
    (k : ℕ) (X δ : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ j ≤ k, ∀ q : homogeneousHarmonicPolynomials d j, ∀ r : ℝ, X ≤ r →
    componentBallL2 C 0 r ((H j q).val - restrictContinuumPolynomial C q.val) ≤
      K j * r ^ (-δ) * ‖continuumScaledCoefficients j q.val r‖

/-- Beyond a deterministic multiple of the common scale, the lifted space has two-sided
polynomial norm comparison, degree-`k` growth, and the preliminary local approximation. -/
theorem exists_envComponentPolynomialLift_preliminary [NeZero d] (k : ℕ)
    {κ κ₀ α δ β K : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hα : 0 < α) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : 0 < K)
    (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ B U V G P : ℝ, 1 ≤ B ∧ 0 < U ∧ 0 < V ∧ 0 < G ∧ 0 < P ∧
      ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
        (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
        (X : ℝ), 1 ≤ X →
        PolynomialSamplingDensity C X κ κ₀ →
        EnvMesoscopicContinuumPolynomialDecayAt a C k X K α →
        EnvHomogeneousPolynomialLiftErrors a C H k X δ L →
        let X' := B * X
        let T := envComponentPolynomialLift a C k H
        let Q := T.range
        let N := componentBallL2 C 0
        let A := fun r (p : harmonicPolynomials d k) =>
          continuumBallSeminorm 0 r (continuumPolynomial p.val)
        (∀ r p, X' ≤ r → N r (T p) ≤ U * A r p ∧ A r p ≤ V * N r (T p)) ∧
        (∀ w ∈ Q, ∀ r s, X' ≤ r → r ≤ s → N s w ≤ G * (s / r) ^ k * N r w) ∧
        (∀ R : ℝ, 2 * X' ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
          ∃ w ∈ Q, ∀ r, X' ≤ r → r ≤ R / 2 →
            N r (u - w) ≤ P * (r / R) ^ ((k : ℝ) + β) * N R u) := by
  obtain ⟨L₀, hL₀, hError⟩ := exists_envComponentPolynomialLift_error_le (d := d) k L hL
  obtain ⟨U₀, hU₀, hUpper⟩ := exists_clusterBallVolumeL2_restrictContinuumPolynomial_le (d := d) k
  obtain ⟨B₁, V₀, hB₁, hV₀, hLower⟩ :=
    exists_continuumBallSeminorm_polynomial_le_clusterBallVolumeL2 d k hκ hκ₀
  let Vd : ℝ := (5 : ℝ) ^ d
  let L₁ := Vd * L₀
  have hVd : 0 < Vd := by dsimp [Vd]; positivity
  have hL₁ : 0 ≤ L₁ := mul_nonneg hVd.le hL₀
  obtain ⟨B₂, U, V, G, hB₂, hU, hV, hG, hCompare⟩ :=
    exists_envComponentPolynomialLift_norm_growth (d := d) k hL₁ hδ hU₀.le hV₀
  let D := √(1 / κ₀)
  have hD : 0 < D := Real.sqrt_pos.2 (one_div_pos.2 hκ₀)
  obtain ⟨P, hP, hApprox⟩ := exists_envComponentLocalApproximation_of_lifts (d := d) k
    hG.le hK (mul_nonneg hL₁ hV₀.le) hα hδ hβ hβ₁ hκ₀
  let B := B₂ * B₁
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hB₂ hB₁
  refine ⟨B, D * U, V * Vd, D * G * Vd, P, hB, by positivity, by positivity, by positivity, hP, ?_⟩
  intro a C H X hX hDensity hMeso hLift X' T Q N A
  let X₁ := B₁ * X
  have hXX₁ : X ≤ X₁ := le_mul_of_one_le_left (zero_le_one.trans hX) hB₁
  have hX₁ : 1 ≤ X₁ := hX.trans hXX₁
  have he : X' = B₂ * X₁ := by dsimp [X', B, X₁]; ring
  have hX₁X' : X₁ ≤ X' := by rw [he]; exact le_mul_of_one_le_left (zero_le_one.trans hX₁) hB₂
  have hXX' := hXX₁.trans hX₁X'
  have hX' := hX.trans hXX'
  let Nvol := clusterBallVolumeL2 C
  have hVol (r : ℝ) (hr : X ≤ r) (w : C → ℝ) : Nvol r w ≤ Vd * N r w :=
    clusterBallVolumeL2_le_five_pow C (hX.trans hr) w
  have hCount (r : ℝ) (hr : X ≤ r) (w : C → ℝ) : N r w ≤ D * Nvol r w :=
    componentBallL2_le_of_card_pow C (one_pos.trans_le (hX.trans hr)) hκ₀ (hDensity.1 r hr) w
  have hUp (r : ℝ) (p : harmonicPolynomials d k) (hr : X₁ ≤ r) :
      Nvol r (restrictContinuumPolynomial C p.val) ≤ U₀ * A r p :=
    hUpper C p.val ((mem_harmonicPolynomials k _).1 p.property).1 r (hX₁.trans hr)
  have hLow (r : ℝ) (p : harmonicPolynomials d k) (hr : X₁ ≤ r) :
      A r p ≤ V₀ * Nvol r (restrictContinuumPolynomial C p.val) := by
    apply hLower C (M := X) (by rwa [max_eq_left hX]) (hDensity.1 r (hXX₁.trans hr))
      hDensity.2 p.val ((mem_harmonicPolynomials k _).1 p.property).1
  have hErr (r : ℝ) (p : harmonicPolynomials d k) (hr : X₁ ≤ r) :
      Nvol r (T p - restrictContinuumPolynomial C p.val) ≤ L₁ * r ^ (-δ) * A r p := by
    have hrX := hXX₁.trans hr
    exact (hVol r hrX _).trans ((mul_le_mul_of_nonneg_left
      (hError a C H (one_pos.trans_le (hX.trans hrX)) (fun j hj q => hLift j hj q r hrX) p)
      hVd.le).trans_eq (by dsimp [L₁]; ring))
  obtain ⟨hComp, hGrow⟩ := hCompare a C H X₁ hX₁ hUp hLow hErr
  have hGlob (w : C → ℝ) (hw : w ∈ Q) : ∀ x, envComponentLaplacian a C w x = 0 := by
    obtain ⟨p, rfl⟩ := hw
    exact envComponentPolynomialLift_mem_globalHarmonic a C k H p
  have hQgrow (w : C → ℝ) (hw : w ∈ Q) (r s : ℝ) (hr : X' ≤ r) (hrs : r ≤ s) :
      Nvol s w ≤ G * (s / r) ^ k * Nvol r w := by
    obtain ⟨p, rfl⟩ := hw
    exact hGrow r s p (he ▸ hr) hrs
  refine ⟨?_, ?_, hApprox a C Q.toAddSubgroup X' hX' (fun r hr => hDensity.1 r (hXX'.trans hr))
    hGlob hQgrow ?_ ?_⟩
  · intro r p hr
    obtain ⟨hpU, hpV⟩ := hComp r p (he ▸ hr)
    exact ⟨(hCount r (hXX'.trans hr) _).trans
      ((mul_le_mul_of_nonneg_left hpU hD.le).trans_eq (by ring)),
      hpV.trans ((mul_le_mul_of_nonneg_left (hVol r (hXX'.trans hr) _) hV.le).trans_eq (by ring))⟩
  · intro w hw r s hr hrs
    have hr₀ := one_pos.trans_le (hX'.trans hr)
    have hs₀ := hr₀.trans_le hrs
    have hratio : 0 ≤ (s / r) ^ k := pow_nonneg (div_nonneg hs₀.le hr₀.le) _
    calc
      _ ≤ D * Nvol s w := hCount s ((hXX'.trans hr).trans hrs) w
      _ ≤ D * (G * (s / r) ^ k * Nvol r w) :=
        mul_le_mul_of_nonneg_left (hQgrow w hw r s hr hrs) hD.le
      _ ≤ D * (G * (s / r) ^ k * (Vd * N r w)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hVol r (hXX'.trans hr) w) (mul_nonneg hG.le hratio)) hD.le
      _ = _ := by ring
  · intro R hR u hu
    dsimp only
    intro r hr hrr
    exact hMeso R (by linarith) u hu r (hXX'.trans hr) hrr
  · rintro r hr w ⟨p, hp, hLap, hRestrict⟩
    let q : harmonicPolynomials d k := ⟨p, (mem_harmonicPolynomials k _).2 ⟨hp, hLap⟩⟩
    have hw : w = restrictContinuumPolynomial C q.val := funext hRestrict
    refine ⟨T q, ⟨q, rfl⟩, ?_⟩
    subst w
    have hr₁ := hX₁X'.trans hr
    have hr₀ := zero_le_one.trans (hX₁.trans hr₁)
    have he : Nvol r (restrictContinuumPolynomial C q.val - T q) =
        Nvol r (T q - restrictContinuumPolynomial C q.val) := by
      change clusterBallVolumeL2 C r (restrictContinuumPolynomial C q.val - T q) =
        clusterBallVolumeL2 C r (T q - restrictContinuumPolynomial C q.val)
      rw [← clusterBallVolumeSeminorm_apply C hr₀, ← clusterBallVolumeSeminorm_apply C hr₀,
        ← neg_sub (T q) (restrictContinuumPolynomial C q.val), map_neg_eq_map]
    change Nvol r (restrictContinuumPolynomial C q.val - T q) ≤
      L₁ * V₀ * r ^ (-δ) * Nvol r (restrictContinuumPolynomial C q.val)
    rw [he]
    exact (hErr r q hr₁).trans
      ((mul_le_mul_of_nonneg_left (hLow r q hr₁) (by positivity)).trans_eq (by ring))

/-- Lifts in two successive degrees identify the order-`k` growth space and yield the sharp
local rate by removing the higher homogeneous term. -/
theorem exists_envComponentPolynomialRegularityAt_of_lifts [NeZero d] (k : ℕ)
    {κ κ₀ α δ β K₀ K₁ : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hα : 0 < α) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Environment d lam) (C : OpenComponent (openEdges a))
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] envComponentGlobalHarmonic a C)
      (X : ℝ), 1 ≤ X → PolynomialSamplingDensity C X κ κ₀ →
      EnvMesoscopicContinuumPolynomialDecayAt a C k X K₀ α →
      EnvMesoscopicContinuumPolynomialDecayAt a C (k + 1) X K₁ α →
      EnvHomogeneousPolynomialLiftErrors a C H (k + 1) X δ L →
      EnvComponentPolynomialRegularityAt a C k X δ K := by
  obtain ⟨B₀, _, _, G, _, hB₀, _, _, _, _, hP₀⟩ :=
    exists_envComponentPolynomialLift_preliminary (d := d) k hκ hκ₀ hα hδ hβ hβ₁ hK₀ L hL
  obtain ⟨B₁, U, V, _, D, hB₁, hU, hV, _, hD, hP₁⟩ :=
    exists_envComponentPolynomialLift_preliminary (d := d) (k + 1) hκ hκ₀ hα hδ hβ hβ₁ hK₁ L hL
  obtain ⟨Ltop, hLtop, hDrop⟩ := exists_envComponentPolynomialLift_drop_top_le (d := d) k hU hV
  obtain ⟨E, _, hSharp⟩ := exists_envComponentSharpApproximation (d := d) k hβ.le hD.le hLtop.le hκ₀
  obtain ⟨F, _, hE⟩ := exists_envComponentPolynomialLift_error_le (d := d) k L hL
  let B := max B₀ B₁
  have hB : 1 ≤ B := hB₀.trans (le_max_left _ _)
  let CV := √(1 / κ₀) * (5 : ℝ) ^ d
  have hCV : 0 < CV := by dsimp [CV]; positivity
  let γ := (d : ℝ) / 2
  let Ksharp := CV * max E 1 * (2 * B) ^ (γ + (k + 1 : ℕ))
  let K := max 1 (max F Ksharp)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro a C H X hX hDensity hk hnext hErr
  let X' := B * X
  have hXX' : X ≤ X' := le_mul_of_one_le_left (zero_le_one.trans hX) hB
  have hX' := hX.trans hXX'
  have hXpos := one_pos.trans_le hX
  have hBX₀ : B₀ * X ≤ X' := mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le
  have hBX₁ : B₁ * X ≤ X' := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le
  let T := envComponentPolynomialLift a C k H
  let Q := T.range
  let T₁ := envComponentPolynomialLift a C (k + 1) H
  let Q₁ := T₁.range
  let N := componentBallL2 C 0
  have hErr₀ : EnvHomogeneousPolynomialLiftErrors a C H k X δ L :=
    fun j hj p r hr => hErr j (hj.trans (Nat.le_succ k)) p r hr
  obtain ⟨_, hGrow, _⟩ := hP₀ a C H X hX hDensity hk hErr₀
  obtain ⟨hComp, _, hPre⟩ := hP₁ a C H X hX hDensity hnext hErr
  have hTop := hDrop a C H X' (one_pos.trans_le hX') (fun r p hr => hComp r p (hBX₁.trans hr))
  have hLocal := hSharp a C Q.toAddSubgroup Q₁.toAddSubgroup hX'
    (fun r hr => hDensity.1 r (hXX'.trans hr)) hTop
    (fun R hR u hu => by
      obtain ⟨w, hw, he⟩ := hPre R (by linarith) u hu
      exact ⟨w, hw, fun r hr => he r (hBX₁.trans hr)⟩)
  have hGlob (w : C → ℝ) (hw : w ∈ Q) : ∀ x, envComponentLaplacian a C w x = 0 := by
    obtain ⟨p, rfl⟩ := hw
    exact envComponentPolynomialLift_mem_globalHarmonic a C k H p
  letI : FiniteDimensional ℝ Q := LinearMap.finiteDimensional_range T
  have hQ : Q = envHarmonicGrowthSpace a C k := eq_envHarmonicGrowthSpace_of_localApproximation a
      C k Q
    hGlob (fun w hw r hr => hGrow w hw X' r hBX₀ hr) hLocal
  have hGlobal (p : harmonicPolynomials d k) (r : ℝ) (hr : X ≤ r) :
      N r (T p - restrictContinuumPolynomial C p.val) ≤
        K * r ^ (-δ) * continuumBallSeminorm 0 r (continuumPolynomial p.val) :=
    (hE a C H (hXpos.trans_le hr) (fun j hj q => hErr₀ j hj q r hr) p).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (Real.rpow_nonneg (hXpos.trans_le hr).le _))
        (apply_nonneg _ _))
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ Q := hQ.symm ▸ hu
    obtain ⟨p, rfl⟩ := hu'
    exact ⟨p, fun r hr => hGlobal p r hr⟩
  · intro p
    exact ⟨T p, hQ ▸ (show T p ∈ Q from ⟨p, rfl⟩), fun r hr => hGlobal p r hr⟩
  · intro R hR u hu
    have hMono : RadiusMonotone (componentBallSeminorm C 0) X R CV γ :=
      radiusMonotone_componentBallSeminorm_of_card_pow C hX hκ₀ hDensity.1
    obtain ⟨w, hw, he⟩ := exists_mem_forall_le_of_enlarged_scale (componentBallSeminorm C 0)
      Q.toAddSubgroup hXpos hR hB hCV.le (by dsimp [γ]; positivity)
      (ν := ((k + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hMono u (fun h => by
        simpa only [componentBallSeminorm_apply, Real.rpow_natCast] using hLocal R h u hu)
    refine ⟨w, hQ ▸ (show w ∈ Q from hw), fun r hr hrR => ?_⟩
    have h := he r hr hrR
    simp only [componentBallSeminorm_apply, Real.rpow_natCast] at h
    have hR₀ : 0 < R := by linarith
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (pow_nonneg (div_nonneg (hXpos.trans_le hr).le hR₀.le) _))
      (componentBallL2_nonneg C 0 R u))

end Rigidity.Conductance
