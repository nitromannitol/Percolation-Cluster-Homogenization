import PercolationClusterHomogenization.Proofs.Regularity.HarmonicLiftOneStep
import PercolationClusterHomogenization.Proofs.Regularity.GeometricExcessDecay
import PercolationClusterHomogenization.Proofs.Regularity.SinglePolynomial
import PercolationClusterHomogenization.Proofs.Regularity.SingleApproximantScale

/-!
# Local approximation by lifted polynomials

Mesoscopic excess decay and quantitative polynomial lifts give a local estimate below the
next integer order. Growth of the lifted polynomials gives a single approximant on all balls.
-/

namespace Rigidity.Proofs.Regularity

universe u

/-- The preliminary local regularity estimate from mesoscopic decay and relative lifts.
The estimate is uniform in the two radii and the space of functions. -/
theorem exists_local_approximation_of_relative_lifts (k : ℕ)
    {CV CG γ K L α δ β : ℝ}
    (hCV : 0 < CV) (hCG : 0 ≤ CG) (hγ : 0 ≤ γ)
    (hK : 0 < K) (hL : 0 ≤ L) (hα : 0 < α) (hδ : 0 < δ) (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [AddCommGroup F] (N : ℝ → AddGroupSeminorm F)
      (P Q : AddSubgroup F) (A : ℝ → Set F) (X R : ℝ), 1 ≤ X → 2 * X ≤ R →
      RadiusMonotone N X R CV γ →
      PolynomialGrowth N Q k X R CG →
      (∀ t, ∀ u ∈ A t, ∀ w ∈ Q, u - w ∈ A t) →
      (∀ t, t ≤ R → ∀ u ∈ A t, ∀ r, X ≤ r → r ≤ t / 2 →
        ballExcess N P r u ≤ K * (r / t) ^ (k + 1) * ballExcess N P t u +
          K * r ^ (-α) * (r / t) * N t u) →
      (∀ r, X ≤ r → ∀ p ∈ P, ∃ w ∈ Q, N r (p - w) ≤ L * r ^ (-δ) * N r p) →
      ∀ u : F, (∀ t, t ≤ R → u ∈ A t) →
        ∃ w ∈ Q, ∀ r, X ≤ r → r ≤ R / 2 →
          N r (u - w) ≤ C * (r / R) ^ ((k : ℝ) + β) * N R u := by
  obtain ⟨θ, hθ, hθ₂, B, hB, hstep⟩ := exists_ballExcess_one_step_of_lifts.{u} k
    hCV.le hK hL hα hδ hβ hβ₁
  let ν := (k : ℝ) + β
  have hν : (k : ℝ) < ν := by dsimp [ν]; linarith
  have hν₀ : 0 ≤ ν := (Nat.cast_nonneg k).trans hν.le
  have hθ₁ : θ < 1 := hθ₂.trans_lt (by norm_num)
  let E := CV * (1 / θ) ^ (γ + ν)
  have hE : 0 < E := by dsimp [E]; positivity
  let M := max (singlePolynomialRpowConst CV CG γ k ν * E) 1
  have hM : 1 ≤ M := le_max_right _ _
  let C := CV * max M 1 * (2 * B) ^ (γ + ν)
  have hC : 0 < C := by dsimp [C]; have := zero_lt_one.trans_le hB; positivity
  refine ⟨C, hC, ?_⟩
  intro F _ N P Q A X R hX hXR hmono hgrowth hsub hdecay hlift u hu
  have hStep := hstep N P Q A X R hX hmono hdecay hlift
  have hX₀ := zero_lt_one.trans_le hX
  have hBX : X ≤ B * X := le_mul_of_one_le_left hX₀.le hB
  apply exists_mem_forall_le_of_enlarged_scale N Q hX₀ hXR hB hCV.le hγ hν₀ hmono u
  intro hBR
  have hB₀ : 0 < B * X := hX₀.trans_le hBX
  have hBX₂ : B * X ≤ R / 2 := by linarith
  have hR : 0 < R := by linarith
  have hsmall : RadiusMonotone N (B * X) R CV γ :=
    fun v s r hs hsr hr => hmono v s r (hBX.trans hs) hsr hr
  have hnorm (r : ℝ) (hr : B * X ≤ r) (hrR : r ≤ R / 2) :
      ballExcess N Q r u ≤ E * (r / R) ^ ν * N R u :=
    ballExcess_le_of_one_step N Q A hB₀ (hBX₂.trans (by linarith)) hθ hθ₁ hν₀ hCV.le hγ
      hsmall hsub hStep u hu hr (hrR.trans (by linarith))
  by_cases hU : N R u = 0
  · refine ⟨0, Q.zero_mem, fun r hr hrR => ?_⟩
    have h := hmono u r R (hBX.trans hr) (hrR.trans (by linarith)) le_rfl
    simpa only [sub_zero, hU, mul_zero] using h
  · have hU₀ : 0 < N R u := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hU)
    obtain ⟨w, hw, h⟩ := exists_mem_forall_le_of_ballExcess_rpow_le N Q hν hB₀ hBX₂ hR
      (mul_pos hE hU₀) hCV.le hCG hγ
      (fun v s r hs hsr hr => hsmall v s r hs hsr (hr.trans (by linarith)))
      (fun w hw s r hs hsr hr => hgrowth w hw s r (hBX.trans hs) hsr (hr.trans (by linarith)))
      u (fun r hr hrR => (hnorm r hr hrR).trans_eq (by ring))
    refine ⟨w, hw, fun r hr hrR => (h r hr hrR).trans ?_⟩
    calc
      _ = (singlePolynomialRpowConst CV CG γ k ν * E) * (r / R) ^ ν * N R u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (div_nonneg (hB₀.le.trans hr) hR.le) _)) hU₀.le


end Rigidity.Proofs.Regularity
