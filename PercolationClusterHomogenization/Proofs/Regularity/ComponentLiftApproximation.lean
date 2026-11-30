import PercolationClusterHomogenization.Proofs.Regularity.ComponentLocalApproximation
import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialLifts
import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputsAt

/-!
# Local approximation by corrected polynomial lifts
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- Relative errors for the homogeneous lifts through degree `k`. -/
def HomogeneousPolynomialLiftErrors (C : OpenComponent ω)
    (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
    (k : ℕ) (X δ : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ j ≤ k, ∀ q : homogeneousHarmonicPolynomials d j, ∀ r : ℝ, X ≤ r →
    componentBallL2 C 0 r ((H j q).val - restrictContinuumPolynomial C q.val) ≤
      K j * r ^ (-δ) * ‖continuumScaledCoefficients j q.val r‖

/-- Beyond a deterministic multiple of the common scale, the lifted space has two-sided
polynomial norm comparison, degree-`k` growth, and the preliminary local approximation. -/
theorem exists_componentPolynomialLift_preliminary [NeZero d] (k : ℕ)
    {κ κ₀ α δ β K : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hα : 0 < α) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : 0 < K)
    (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ B U V G P : ℝ, 1 ≤ B ∧ 0 < U ∧ 0 < V ∧ 0 < G ∧ 0 < P ∧
      ∀ {ω : Configuration d} (C : OpenComponent ω)
        (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
        (X : ℝ), 1 ≤ X →
        PolynomialSamplingDensity C X κ κ₀ →
        MesoscopicContinuumPolynomialDecayAt C k X K α →
        HomogeneousPolynomialLiftErrors C H k X δ L →
        let X' := B * X
        let T := componentPolynomialLift C k H
        let Q := T.range
        let N := componentBallL2 C 0
        let A := fun r (p : harmonicPolynomials d k) =>
          continuumBallSeminorm 0 r (continuumPolynomial p.val)
        (∀ r p, X' ≤ r → N r (T p) ≤ U * A r p ∧ A r p ≤ V * N r (T p)) ∧
        (∀ w ∈ Q, ∀ r s, X' ≤ r → r ≤ s → N s w ≤ G * (s / r) ^ k * N r w) ∧
        (∀ R : ℝ, 2 * X' ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
          ∃ w ∈ Q, ∀ r, X' ≤ r → r ≤ R / 2 →
            N r (u - w) ≤ P * (r / R) ^ ((k : ℝ) + β) * N R u) := by
  obtain ⟨L₀, hL₀, hError⟩ := exists_componentPolynomialLift_error_le (d := d) k L hL
  obtain ⟨U₀, hU₀, hUpper⟩ := exists_clusterBallVolumeL2_restrictContinuumPolynomial_le (d := d) k
  obtain ⟨B₁, V₀, hB₁, hV₀, hLower⟩ :=
    exists_continuumBallSeminorm_polynomial_le_clusterBallVolumeL2 d k hκ hκ₀
  let Vd : ℝ := (5 : ℝ) ^ d
  let L₁ := Vd * L₀
  have hVd : 0 < Vd := by dsimp [Vd]; positivity
  have hL₁ : 0 ≤ L₁ := mul_nonneg hVd.le hL₀
  obtain ⟨B₂, U, V, G, hB₂, hU, hV, hG, hCompare⟩ :=
    exists_componentPolynomialLift_norm_growth (d := d) k hL₁ hδ hU₀.le hV₀
  let D := √(1 / κ₀)
  have hD : 0 < D := Real.sqrt_pos.2 (one_div_pos.2 hκ₀)
  obtain ⟨P, hP, hApprox⟩ := exists_componentLocalApproximation_of_lifts (d := d) k
    hG.le hK (mul_nonneg hL₁ hV₀.le) hα hδ hβ hβ₁ hκ₀
  let B := B₂ * B₁
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hB₂ hB₁
  refine ⟨B, D * U, V * Vd, D * G * Vd, P, hB, by positivity, by positivity, by positivity, hP, ?_⟩
  intro ω C H X hX hDensity hMeso hLift X' T Q N A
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
      (hError C H (one_pos.trans_le (hX.trans hrX)) (fun j hj q => hLift j hj q r hrX) p)
      hVd.le).trans_eq (by dsimp [L₁]; ring))
  obtain ⟨hComp, hGrow⟩ := hCompare C H X₁ hX₁ hUp hLow hErr
  have hGlob (w : C → ℝ) (hw : w ∈ Q) : ∀ x, componentLaplacian C w x = 0 := by
    obtain ⟨p, rfl⟩ := hw
    exact componentPolynomialLift_mem_globalHarmonic C k H p
  have hQgrow (w : C → ℝ) (hw : w ∈ Q) (r s : ℝ) (hr : X' ≤ r) (hrs : r ≤ s) :
      Nvol s w ≤ G * (s / r) ^ k * Nvol r w := by
    obtain ⟨p, rfl⟩ := hw
    exact hGrow r s p (he ▸ hr) hrs
  refine ⟨?_, ?_, hApprox C Q.toAddSubgroup X' hX' (fun r hr => hDensity.1 r (hXX'.trans hr))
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

end Rigidity.Proofs.Regularity
