import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialLifts
import PercolationClusterHomogenization.Proofs.Regularity.LiftTopDegree

/-!
# Truncating a corrected cluster polynomial
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation MvPolynomial

variable {d : ℕ} {ω : Configuration d}

private theorem homogeneousLift_eq_componentPolynomialLift (C : OpenComponent ω) (j : ℕ)
    (H : ∀ i, homogeneousHarmonicPolynomials d i →ₗ[ℝ] componentGlobalHarmonic C)
    (q : homogeneousHarmonicPolynomials d j)
    (p : harmonicPolynomials d j) (hp : p.val = q.val) :
    (H j q).val = componentPolynomialLift C j H p := by
  have hq := ((mem_homogeneousHarmonicPolynomials j q.val).1 q.property).1
  simp only [componentPolynomialLift, harmonicPolynomialLift, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]
  rw [sum_eq_single j]
  · have he : harmonicHomogeneousComponent d j j p = q := by
      apply Subtype.ext
      simp only [harmonicHomogeneousComponent_val, hp, homogeneousComponent_eq_self hq]
    rw [he]
  · intro i _ hij
    have he : harmonicHomogeneousComponent d j i p = 0 := by
      apply Subtype.ext
      simp only [harmonicHomogeneousComponent_val, hp, Submodule.coe_zero,
        homogeneousComponent_of_mem hq, if_neg hij]
    simp [he]
  · simp

/-- Truncating the highest homogeneous term yields one lower-degree element whose error
on every smaller ball has the order of the omitted term. -/
theorem exists_componentPolynomialLift_drop_top_le [NeZero d] (k : ℕ) {U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
      (X : ℝ), 0 < X →
      let T := componentPolynomialLift C (k + 1) H
      let T₀ := componentPolynomialLift C k H
      let N := componentBallL2 C 0
      let A := fun r (p : harmonicPolynomials d (k + 1)) =>
        continuumBallSeminorm 0 r (continuumPolynomial p.val)
      (∀ r p, X ≤ r → N r (T p) ≤ U * A r p ∧ A r p ≤ V * N r (T p)) →
      ∀ v ∈ T.range, ∀ s, X ≤ s → ∃ w ∈ T₀.range, ∀ r, X ≤ r → r ≤ s →
        N r (v - w) ≤ L * (r / s) ^ (k + 1) * N s v := by
  let j := k + 1
  let n : ℝ := Fintype.card (Fin d → Fin (j + 1))
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨K, hK, hCoef⟩ := exists_continuumScaledCoefficients_le (d := d) j
  refine ⟨(U * n) * (K * V), by positivity, ?_⟩
  intro ω C H X hX T T₀ N A hBound v hv s hs
  obtain ⟨p, rfl⟩ := hv
  let q₀ : harmonicPolynomials d k :=
    ⟨p.val - homogeneousComponent (k + 1) p.val, sub_homogeneousComponent_mem_harmonicPolynomials p⟩
  refine ⟨T₀ q₀, ⟨q₀, rfl⟩, fun r hr _ => ?_⟩
  let J (i : ℕ) := (componentGlobalHarmonic C).subtype.comp (H i)
  have hr₀ := hX.trans_le hr
  have hs₀ := hX.trans_le hs
  have hTop (q : homogeneousHarmonicPolynomials d j) :
      N r (J j q) ≤ (U * n) * ‖continuumScaledCoefficients j q.val r‖ := by
    have hq := (mem_homogeneousHarmonicPolynomials j _).1 q.property
    have hDeg : q.val.totalDegree ≤ j := by
      by_cases hz : q.val = 0
      · simp [hz]
      · exact (hq.1.totalDegree hz).le
    let p' : harmonicPolynomials d j := ⟨q.val, (mem_harmonicPolynomials j _).2 ⟨hDeg, hq.2⟩⟩
    change N r (H j q).val ≤ _
    rw [homogeneousLift_eq_componentPolynomialLift C j H q p' rfl]
    exact ((hBound r p' hr).1.trans (mul_le_mul_of_nonneg_left
      (continuumBallSeminorm_polynomial_le j q.val hDeg hr₀) hU.le)).trans_eq (by ring)
  have hLow (p' : harmonicPolynomials d j) :
      ‖continuumScaledCoefficients j p'.val s‖ ≤ (K * V) * N s (T p') := by
    have hp := ((mem_harmonicPolynomials j _).1 p'.property).1
    exact ((hCoef p'.val hp s hs₀).trans
      (mul_le_mul_of_nonneg_left (hBound s p' hs).2 hK.le)).trans_eq (by ring)
  exact harmonicPolynomialLift_drop_top_le (componentBallSeminorm C 0) J k hr₀.le hs₀
    (mul_nonneg hU.le hn.le) hTop hLow p

end Rigidity.Proofs.Regularity
