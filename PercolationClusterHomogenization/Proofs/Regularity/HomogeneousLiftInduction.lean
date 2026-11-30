import PercolationClusterHomogenization.Proofs.Regularity.ComponentLiftApproximation
import PercolationClusterHomogenization.Proofs.Regularity.ComponentSharpApproximation
import PercolationClusterHomogenization.Proofs.Regularity.CorrectedPolynomialLifts
import PercolationClusterHomogenization.Proofs.Regularity.LinearHomogeneousClusterLift
import PercolationClusterHomogenization.Proofs.Regularity.SingleApproximantScale

/-!
# Construction of harmonic lifts by induction on the degree
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ}

/-- The degree-`k` preliminary approximation permits a global lift of every homogeneous
harmonic polynomial of degree `k + 1`. Its linear coefficient bound holds above the
original minimal scale. -/
theorem exists_nextHomogeneousPolynomialLift [NeZero d] (k : ℕ)
    {κ κ₀ α δ β K A : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hα : 0 < α)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hβ : 1 - δ < β) (hβ₁ : β < 1)
    (hK : 0 < K) (hA : 0 < A) (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∃ L' : ℝ, 0 ≤ L' ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C)
      (X : ℝ), 1 ≤ X → PolynomialSamplingDensity C X κ κ₀ →
      MesoscopicContinuumPolynomialDecayAt C k X K α →
      HomogeneousPolynomialLiftErrors C H k X δ L →
      LocalHomogeneousPolynomialLiftsAt C (k + 1) X A δ →
      ∃ H' : homogeneousHarmonicPolynomials d (k + 1) →ₗ[ℝ] componentGlobalHarmonic C,
        ∀ (q : homogeneousHarmonicPolynomials d (k + 1)) (r : ℝ), X ≤ r →
          componentBallL2 C 0 r ((H' q).val - restrictContinuumPolynomial C q.val) ≤
            L' * r ^ (-δ) * ‖continuumScaledCoefficients (k + 1) q.val r‖ := by
  have hβ₀ : 0 < β := by linarith
  obtain ⟨B, _, _, G, P, hB, _, _, hG, hP, hPre⟩ :=
    exists_componentPolynomialLift_preliminary (d := d) k hκ hκ₀ hα hδ hβ₀ hβ₁ hK L hL
  let CV := √(1 / κ₀) * (5 : ℝ) ^ d
  have hCV : 0 < CV := by dsimp [CV]; positivity
  let γ := (d : ℝ) / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  let η := (k : ℝ) + 1 - δ
  have hη : 0 ≤ η := by dsimp [η]; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨Q, hQ, hGlue⟩ :=
    exists_correctedPolynomialLift_all_radii k hδ hδ₁ hβ hβ₁ hCV.le hγ hP.le hG.le
  let M := max 1 (CV * B ^ (γ + η))
  let A' := M * (Q * A)
  have hA' : 0 ≤ A' := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (mul_nonneg hQ.le hA.le)
  obtain ⟨L', hL', hLinear⟩ := exists_linearHomogeneousClusterLift (d := d) (k + 1) hA'
  refine ⟨L', hL', ?_⟩
  intro ω C H X hX hDensity hMeso hLift hLocal
  let X' := B * X
  have hXX' : X ≤ X' := le_mul_of_one_le_left (zero_le_one.trans hX) hB
  have hXpos := one_pos.trans_le hX
  let T := componentPolynomialLift C k H
  let S := T.range.toAddSubgroup
  have hHarm (u : C → ℝ) (hu : u ∈ S) : ∀ x, componentLaplacian C u x = 0 := by
    obtain ⟨p, rfl⟩ := hu
    exact componentPolynomialLift_mem_globalHarmonic C k H p
  have hVol (r s : ℝ) (hr : X ≤ r) (hrs : r ≤ s) (u : C → ℝ) :
      componentBallL2 C 0 r u ≤ CV * (s / r) ^ γ * componentBallL2 C 0 s u :=
    radiusMonotone_componentBallSeminorm_of_card_pow C hX hκ₀ hDensity.1 u r s hr hrs le_rfl
  obtain ⟨_, hGrowth, hApprox⟩ := hPre C H X hX hDensity hMeso hLift
  apply hLinear C X δ hXpos
  intro p
  let f := restrictContinuumPolynomial C p.val
  let a := A * (1 + ‖continuumScaledCoefficients (k + 1) p.val 1‖)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp := (mem_homogeneousHarmonicPolynomials (k + 1) _).1 p.property
  obtain ⟨u, hu, hErr⟩ := hGlue ω C S X' (hX.trans hXX') hHarm
    (fun r s hr hrs => hVol r s (hXX'.trans hr) hrs)
    (fun R hR u hu => hApprox R hR u (fun x hx hn => hu x hx hn)) hGrowth a ha f (fun r hr => by
      obtain ⟨v, hv, he⟩ := hLocal p.val hp.1 hp.2 r (hXX'.trans hr)
      exact ⟨v, fun x hx hn => hv x hx hn, by simpa only [a, Nat.cast_add, Nat.cast_one] using he⟩)
  refine ⟨u, hu, fun r hr => ?_⟩
  have h := seminorm_le_pow_of_enlarged_scale (componentBallSeminorm C 0) (u - f)
    hXpos hB hCV.le hγ (mul_nonneg hQ.le ha) hη
    (fun t T ht htT => hVol t T ht htT _) hErr r hr
  change componentBallL2 C 0 r (u - f) ≤ M * (Q * a) * r ^ η at h
  refine h.trans_eq ?_
  dsimp only [a, A', η, f]
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-- A uniform family of homogeneous lifts through any fixed degree exists on every component
with the three common regularity inputs. The deterministic constants can be chosen in advance. -/
theorem exists_homogeneousPolynomialLiftErrors [NeZero d]
    {κ κ₀ α δ β : ℝ} (hκ : 0 < κ) (hκ₀ : 0 < κ₀) (hα : 0 < α)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hβ : 1 - δ < β) (hβ₁ : β < 1)
    (K A : ℕ → ℝ) (hK : ∀ j, 0 < K j) (hA : ∀ j, 0 < A j) (k : ℕ) :
    ∃ L : ℕ → ℝ, (∀ j, 0 ≤ L j) ∧ ∀ {ω : Configuration d} (C : OpenComponent ω)
      (X : ℝ), 1 ≤ X → PolynomialSamplingDensity C X κ κ₀ →
      (∀ j, MesoscopicContinuumPolynomialDecayAt C j X (K j) α) →
      (∀ j, LocalHomogeneousPolynomialLiftsAt C j X (A j) δ) →
      ∃ H : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C,
        HomogeneousPolynomialLiftErrors C H k X δ L := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro ω C X hX _ _ _
    let H₀ : ∀ j, homogeneousHarmonicPolynomials d j →ₗ[ℝ] componentGlobalHarmonic C := fun _ => 0
    let H := replaceHomogeneousPolynomialLift H₀ 0 (constantHarmonicPolynomialLift C)
    refine ⟨H, ?_⟩
    intro j hj p r hr
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp only [H, replaceHomogeneousPolynomialLift_same, constantHarmonicPolynomialLift_apply,
      sub_self, zero_mul]
    exact (map_zero (componentBallSeminorm C 0 r)).le
  | succ k hk =>
    obtain ⟨L, hL, hPrev⟩ := hk
    obtain ⟨B, hB, hNext⟩ := exists_nextHomogeneousPolynomialLift
      (d := d) k hκ hκ₀ hα hδ hδ₁ hβ hβ₁ (hK k) (hA (k + 1)) L hL
    let L' (j : ℕ) := if j = k + 1 then B else L j
    have hL' (j : ℕ) : 0 ≤ L' j := by
      dsimp only [L']
      split
      · exact hB
      · exact hL j
    refine ⟨L', hL', ?_⟩
    intro ω C X hX hDensity hMeso hLocal
    obtain ⟨H, hH⟩ := hPrev C X hX hDensity hMeso hLocal
    obtain ⟨J, hJ⟩ := hNext C H X hX hDensity (hMeso k) hH (hLocal (k + 1))
    refine ⟨replaceHomogeneousPolynomialLift H (k + 1) J, ?_⟩
    intro j hj p r hr
    by_cases hj' : j = k + 1
    · subst j
      simpa only [replaceHomogeneousPolynomialLift_same, L', if_pos rfl] using hJ p r hr
    · have hjk : j ≤ k := by omega
      simpa only [replaceHomogeneousPolynomialLift_of_ne H J hj', L', if_neg hj'] using hH j hjk p r hr

end Rigidity.Proofs.Regularity
