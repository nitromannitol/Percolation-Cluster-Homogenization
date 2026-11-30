import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonBallExcess
import PercolationClusterHomogenization.Proofs.Regularity.ExcessDecayComparison
import PercolationClusterHomogenization.Proofs.Regularity.KIterationGeneral

/-!
# Lattice harmonic approximation in all polynomial degrees
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

/-- Armstrong–Dario, Lemma 7.2 on lattice balls, with harmonic regularity in all degrees. -/
theorem armstrongDario_lemma_7_2_latticeNewtonHarmonic
    (d : ℕ) [NeZero d] (k : ℕ) {A α : ℝ} (hA : 2 ≤ A) (hα : 0 < α) :
    ∃ X₀ C : ℝ, 1 ≤ X₀ ∧ 0 < C ∧
      ∀ (R X E : ℝ) (u : latticeComponent d → ℝ), X₀ ≤ X → X ≤ R / A → 0 ≤ E →
        HarmonicApproximation (componentBallSeminorm (latticeComponent d) 0)
          (latticeHarmonicClass 0) (clusterConstants (latticeComponent d)) A α X R E u →
        ∀ r : ℝ, max X C ≤ r → r ≤ R / 2 →
          ballExcess (componentBallSeminorm (latticeComponent d) 0)
              (latticeNewtonHarmonicPoly d k) r u ≤
            C * (r / R) ^ (k + 1) * ballExcess (componentBallSeminorm (latticeComponent d) 0)
              (latticeNewtonHarmonicPoly d k) R u +
            C * r ^ (1 - α) *
              (ballExcess (componentBallSeminorm (latticeComponent d) 0)
                (clusterConstants (latticeComponent d)) R u / R + E / r) := by
  obtain ⟨Z₀, C₀, hZ₀, hC₀, hreg₀⟩ := exists_harmonicRegularity_latticeNewtonHarmonicPoly (d := d) 0
  obtain ⟨Z₁, C₁, _, hC₁, hreg₁⟩ := exists_harmonicRegularity_latticeNewtonHarmonicPoly (d := d) 1
  obtain ⟨Zk, Ck, _, hCk, hregk⟩ := exists_harmonicRegularity_latticeNewtonHarmonicPoly (d := d) k
  obtain ⟨Zk', Ck', _, hCk', hregk'⟩ :=
    exists_harmonicRegularity_latticeNewtonHarmonicPoly (d := d) (k + 1)
  let Z := max Z₀ (max Z₁ (max Zk (max Zk' (6 * Real.sqrt d))))
  have hZ : 1 ≤ Z := hZ₀.trans (le_max_left _ _)
  let N := componentBallSeminorm (latticeComponent d) 0
  let P := latticeNewtonHarmonicPoly d
  let K : ℝ := (5 * (6 * Real.sqrt d)) ^ d / 1
  let CV := Real.sqrt K
  let γ := (d : ℝ) / 2
  let CP₀ : ℝ := max C₀ (CV * (2 : ℝ) ^ γ * 2 ^ (0 + 1 : ℕ))
  let CPk : ℝ := max Ck (CV * (2 : ℝ) ^ γ * 2 ^ (k + 1))
  let CP := max CP₀ CPk
  let CH := max C₁ Ck'
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hCV : 0 ≤ CV := Real.sqrt_nonneg _
  have hCP : 0 ≤ CP := hC₀.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCH : 0 ≤ CH := hC₁.le.trans (le_max_left _ _)
  obtain ⟨C, hC, hiterate⟩ := armstrongDario_lemma_7_2.{0} k hA hα hγ hCV hCP hCH
  refine ⟨Z, C, hZ, hC, fun R X E u hXZ hXR hE happ r hr hrR => ?_⟩
  have hX1 : 1 ≤ X := hZ.trans hXZ
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hX' : max Z₁ (max Zk (max Zk' (6 * Real.sqrt d))) ≤ X := (le_max_right _ _).trans hXZ
  have hX'' : max Zk (max Zk' (6 * Real.sqrt d)) ≤ X := (le_max_right _ _).trans hX'
  have hX''' : max Zk' (6 * Real.sqrt d) ≤ X := (le_max_right _ _).trans hX''
  have hvol : ClusterBallVolumeComparison (latticeComponent d) 0 X R K := by
    apply (clusterBallVolumeComparison_of_clusterCubeDensity (latticeComponent d) 0 R hd0
      one_pos (clusterCubeDensity_latticeComponent 0 (24 * Real.sqrt d) 1)).of_le
    simpa only [max_self, mul_one] using (le_max_right _ _).trans hX'''
  have hmono : RadiusMonotone N X R CV γ :=
    radiusMonotone_componentBallSeminorm _ _ hX0 (by dsimp [K]; positivity) hvol
  have hmem (j : ℕ) (w : latticeComponent d → ℝ) (hw : w ∈ P j) (s : ℝ) (_ : s ≤ R) :
      w ∈ latticeHarmonicClass 0 s :=
    mem_latticeHarmonicClass_of_mem_latticeNewtonHarmonicPoly hw 0 s
  have h₀ := (hreg₀ R).of_le N ((le_max_left _ _).trans hXZ)
  have hk := (hregk R).of_le N ((le_max_left _ _).trans hX'')
  have hp₀ : PolynomialComparison N (P 0) (P 1) 1 X R CP :=
    (h₀.polynomialComparison hX0 hCV hγ hmono (hmem 1)).mono_const N hX0.le (le_max_left _ _)
  have hpk : PolynomialComparison N (P k) (P (k + 1)) (k + 1) X R CP :=
    (hk.polynomialComparison hX0 hCV hγ hmono (hmem (k + 1))).mono_const N hX0.le (le_max_right _ _)
  have h₁ : HarmonicRegularity N (latticeHarmonicClass 0) (P 1) 1 X R CH :=
    ((hreg₁ R).of_le N ((le_max_left _ _).trans hX')).mono_const (le_max_left _ _) hX0
  have hk' : HarmonicRegularity N (latticeHarmonicClass 0) (P (k + 1)) (k + 1) X R CH :=
    ((hregk' R).of_le N ((le_max_left _ _).trans hX''')).mono_const (le_max_right _ _) hX0
  have hP₀ : P 0 = clusterConstants (latticeComponent d) := latticeNewtonHarmonicPoly_degree_zero d
  have ha : HarmonicApproximation N (latticeHarmonicClass 0) (P 0) A α X R E u := by
    rwa [hP₀]
  have h := hiterate N (P 0) (P 1) (P k) (P (k + 1)) (latticeHarmonicClass 0) R X E u
    (latticeNewtonHarmonicPoly_mono d (by norm_num)) (latticeNewtonHarmonicPoly_mono d (by omega))
    hX1 hXR hE hmono hp₀ hpk h₁ hk' (fun s _ _ => ⟨0, zero_mem_latticeHarmonicClass 0 s⟩)
    ha r hr hrR
  simpa only [hP₀] using h

end Rigidity.Proofs.Regularity
