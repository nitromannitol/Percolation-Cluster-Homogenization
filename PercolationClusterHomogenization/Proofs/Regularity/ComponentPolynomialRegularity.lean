import PercolationClusterHomogenization.Proofs.Regularity.ComponentLiftApproximation
import PercolationClusterHomogenization.Proofs.Regularity.ComponentLiftTopDegree
import PercolationClusterHomogenization.Proofs.Regularity.ComponentSharpApproximation
import PercolationClusterHomogenization.Proofs.Regularity.GlobalApproximationClosure
import PercolationClusterHomogenization.Proofs.Regularity.SingleApproximantScale

/-!
# Higher-order regularity from harmonic polynomial lifts
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- The two global comparisons and the local approximation of Armstrong–Dario, Theorem 2,
on one component, at one degree and above a common radius. -/
def ComponentPolynomialRegularityAt (C : OpenComponent ω) (k : ℕ) (X δ K : ℝ) : Prop :=
  let N := componentBallL2 C 0
  let A := fun r (p : harmonicPolynomials d k) =>
    continuumBallSeminorm 0 r (continuumPolynomial p.val)
  let E := fun (r : ℝ) (u : C → ℝ) (p : harmonicPolynomials d k) =>
    N r (u - restrictContinuumPolynomial C p.val) ≤ K * r ^ (-δ) * A r p
  (∀ u ∈ harmonicGrowthSpace C k, ∃ p, ∀ r, X ≤ r → E r u p) ∧
  (∀ p, ∃ u ∈ harmonicGrowthSpace C k, ∀ r, X ≤ r → E r u p) ∧
  ∀ R : ℝ, 2 * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
    ∃ w ∈ harmonicGrowthSpace C k, ∀ r, X ≤ r → r ≤ R / 2 →
      N r (u - w) ≤ K * (r / R) ^ (k + 1) * N R u

/-- Lifts in two successive degrees identify the order-`k` growth space and yield the sharp
local rate by removing the higher homogeneous term. -/
theorem exists_componentPolynomialRegularityAt_of_lifts [NeZero d] (k : ℕ)
    {κ κ₀ α δ β K₀ K₁ : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hα : 0 < α) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hK₀ : 0 < K₀) (hK₁ : 0 < K₁)
    (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
      (X : ℝ), 1 ≤ X → PolynomialSamplingDensity C X κ κ₀ →
      MesoscopicContinuumPolynomialDecayAt C k X K₀ α →
      MesoscopicContinuumPolynomialDecayAt C (k + 1) X K₁ α →
      HomogeneousPolynomialLiftErrors C H (k + 1) X δ L →
      ComponentPolynomialRegularityAt C k X δ K := by
  obtain ⟨B₀, _, _, G, _, hB₀, _, _, _, _, hP₀⟩ :=
    exists_componentPolynomialLift_preliminary (d := d) k hκ hκ₀ hα hδ hβ hβ₁ hK₀ L hL
  obtain ⟨B₁, U, V, _, D, hB₁, hU, hV, _, hD, hP₁⟩ :=
    exists_componentPolynomialLift_preliminary (d := d) (k + 1) hκ hκ₀ hα hδ hβ hβ₁ hK₁ L hL
  obtain ⟨Ltop, hLtop, hDrop⟩ := exists_componentPolynomialLift_drop_top_le (d := d) k hU hV
  obtain ⟨E, _, hSharp⟩ := exists_componentSharpApproximation (d := d) k hβ.le hD.le hLtop.le hκ₀
  obtain ⟨F, _, hE⟩ := exists_componentPolynomialLift_error_le (d := d) k L hL
  let B := max B₀ B₁
  have hB : 1 ≤ B := hB₀.trans (le_max_left _ _)
  let CV := √(1 / κ₀) * (5 : ℝ) ^ d
  have hCV : 0 < CV := by dsimp [CV]; positivity
  let γ := (d : ℝ) / 2
  let Ksharp := CV * max E 1 * (2 * B) ^ (γ + (k + 1 : ℕ))
  let K := max 1 (max F Ksharp)
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro ω C H X hX hDensity hk hnext hErr
  let X' := B * X
  have hXX' : X ≤ X' := le_mul_of_one_le_left (zero_le_one.trans hX) hB
  have hX' := hX.trans hXX'
  have hXpos := one_pos.trans_le hX
  have hBX₀ : B₀ * X ≤ X' := mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le
  have hBX₁ : B₁ * X ≤ X' := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le
  let T := componentPolynomialLift C k H
  let Q := T.range
  let T₁ := componentPolynomialLift C (k + 1) H
  let Q₁ := T₁.range
  let N := componentBallL2 C 0
  have hErr₀ : HomogeneousPolynomialLiftErrors C H k X δ L :=
    fun j hj p r hr => hErr j (hj.trans (Nat.le_succ k)) p r hr
  obtain ⟨_, hGrow, _⟩ := hP₀ C H X hX hDensity hk hErr₀
  obtain ⟨hComp, _, hPre⟩ := hP₁ C H X hX hDensity hnext hErr
  have hTop := hDrop C H X' (one_pos.trans_le hX') (fun r p hr => hComp r p (hBX₁.trans hr))
  have hLocal := hSharp C Q.toAddSubgroup Q₁.toAddSubgroup hX'
    (fun r hr => hDensity.1 r (hXX'.trans hr)) hTop
    (fun R hR u hu => by
      obtain ⟨w, hw, he⟩ := hPre R (by linarith) u hu
      exact ⟨w, hw, fun r hr => he r (hBX₁.trans hr)⟩)
  have hGlob (w : C → ℝ) (hw : w ∈ Q) : ∀ x, componentLaplacian C w x = 0 := by
    obtain ⟨p, rfl⟩ := hw
    exact componentPolynomialLift_mem_globalHarmonic C k H p
  letI : FiniteDimensional ℝ Q := LinearMap.finiteDimensional_range T
  have hQ : Q = harmonicGrowthSpace C k := eq_harmonicGrowthSpace_of_localApproximation C k Q
    hGlob (fun w hw r hr => hGrow w hw X' r hBX₀ hr) hLocal
  have hGlobal (p : harmonicPolynomials d k) (r : ℝ) (hr : X ≤ r) :
      N r (T p - restrictContinuumPolynomial C p.val) ≤
        K * r ^ (-δ) * continuumBallSeminorm 0 r (continuumPolynomial p.val) :=
    (hE C H (hXpos.trans_le hr) (fun j hj q => hErr₀ j hj q r hr) p).trans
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

end Rigidity.Proofs.Regularity
