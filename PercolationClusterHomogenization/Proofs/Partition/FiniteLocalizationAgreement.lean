import PercolationClusterHomogenization.Proofs.Partition.LocalCappedPointwise
import PercolationClusterHomogenization.Proofs.Partition.PartitionLargeCellFinset

/-!
# Localization agreement on finite sets

Global cells meeting a finite domain are small and agree with local capped
cells on an interior subset outside an exponentially unlikely event.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The global cells meeting `U` are below the cap and agree with the cells
localized to `U` on `V`. -/
def localizationAgreementOn (U V : Finset (Vertex d)) (n : ℕ) : Set (Configuration d) :=
  {ω | PartitionEvent ω ∧
    (∀ x ∈ U, (partitionCube ω x).scale < n) ∧
    (∀ x ∈ V, localCappedPartitionCube ω ↑U n x = partitionCube ω x)}

/-- The finite localization agreement event has an exponentially small
complement under a cardinality bound and an interior margin. -/
theorem exists_measure_localizationAgreementOn_compl_le_exp [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n m : ℕ) (U V : Finset (Vertex d)),
      n < m → K * m ≤ (3 : ℝ) ^ n → V ⊆ U → U.card ≤ 3 ^ (d * m) →
      (∀ x ∈ V, ∀ y ∉ (↑U : Set (Vertex d)), ∃ i, (3 : ℤ) ^ n ≤ |x i - y i|) →
      latticeBondLaw d p (localizationAgreementOn U V n)ᶜ ≤
        ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) := by
  classical
  obtain ⟨K₁, c₁, hK₁, hc₁, hlarge⟩ :=
    exists_measure_large_partitionCube_finset_le_exp hd hpc
  obtain ⟨K₂, c₂, hK₂, hc₂, hdisagree⟩ :=
    exists_measure_partitionCube_ne_localCappedPartitionCube_finset_le_exp hd hpc
  let k : ℝ := min c₁ c₂
  have hk : 0 < k := lt_min hc₁ hc₂
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let K : ℝ := K₁ + K₂ + 1 + 2 * Real.log 2 / k
  have hterm : 0 ≤ 2 * Real.log 2 / k := by positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKK₁ : K₁ ≤ K := by dsimp [K]; linarith
  have hKK₂ : K₂ ≤ K := by dsimp [K]; linarith
  have hKlog : 2 * Real.log 2 / k ≤ K := by dsimp [K]; linarith
  refine ⟨K, k / 2, hK, by positivity, ?_⟩
  intro n m U V hnm hKm hVU hcard hdist
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hKle : K ≤ K * (m : ℝ) := by
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hm)]
  have hthreshold₁ : K₁ * m ≤ (3 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right hKK₁ (Nat.cast_nonneg _)).trans hKm
  have hthreshold₂ : K₂ * m ≤ (3 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right hKK₂ (Nat.cast_nonneg _)).trans hKm
  have hbudget : Real.log 2 ≤ k / 2 * (3 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_left (hKlog.trans (hKle.trans hKm)) hk.le
    have he : k * (2 * Real.log 2 / k) = 2 * Real.log 2 := by field_simp
    rw [he] at h
    linarith
  let μ := latticeBondLaw d p
  let E₀ : Set (Configuration d) := {ω | ¬ PartitionEvent ω}
  let E₁ : Set (Configuration d) := {ω | PartitionEvent ω ∧ ∃ x ∈ U,
    n ≤ (partitionCube ω x).scale}
  let E₂ : Set (Configuration d) := {ω | PartitionEvent ω ∧ ∃ x ∈ V,
    partitionCube ω x ≠ localCappedPartitionCube ω ↑U n x}
  have hnull : μ E₀ = 0 := ae_iff.1 (ae_partitionEvent hd hpc)
  have hsub : (localizationAgreementOn U V n)ᶜ ⊆ E₀ ∪ (E₁ ∪ E₂) := by
    intro ω hω
    by_cases hP : PartitionEvent ω
    · by_cases hsmall : ∀ x ∈ U, (partitionCube ω x).scale < n
      · right; right
        have hnot : ¬ ∀ x ∈ V, localCappedPartitionCube ω ↑U n x = partitionCube ω x := by
          intro hagree
          exact hω ⟨hP, hsmall, hagree⟩
        push Not at hnot
        obtain ⟨x, hx, hne⟩ := hnot
        exact ⟨hP, x, hx, Ne.symm hne⟩
      · right; left
        push Not at hsmall
        obtain ⟨x, hx, hlarge⟩ := hsmall
        exact ⟨hP, x, hx, hlarge⟩
    · left; exact hP
  have hpow : 0 ≤ (3 : ℝ) ^ n := by positivity
  have hexp₁ : Real.exp (-c₁ * (3 : ℝ) ^ n) ≤ Real.exp (-k * (3 : ℝ) ^ n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left c₁ c₂)) hpow]
  have hexp₂ : Real.exp (-c₂ * (3 : ℝ) ^ n) ≤ Real.exp (-k * (3 : ℝ) ^ n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right c₁ c₂)) hpow]
  have habsorb : 2 * Real.exp (-k * (3 : ℝ) ^ n) ≤
      Real.exp (-(k / 2) * (3 : ℝ) ^ n) := by
    calc 2 * Real.exp (-k * (3 : ℝ) ^ n) =
        Real.exp (Real.log 2 + -k * (3 : ℝ) ^ n) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hbudget])
  calc μ (localizationAgreementOn U V n)ᶜ ≤ μ E₀ + (μ E₁ + μ E₂) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ENNReal.ofReal (Real.exp (-c₁ * (3 : ℝ) ^ n)) +
        ENNReal.ofReal (Real.exp (-c₂ * (3 : ℝ) ^ n)) := by
      rw [hnull, zero_add]
      exact add_le_add (hlarge n m U hnm hthreshold₁ hcard)
        (hdisagree n m ↑U V hnm hthreshold₂ ((Finset.card_le_card hVU).trans hcard) hdist)
    _ ≤ ENNReal.ofReal (Real.exp (-k * (3 : ℝ) ^ n)) +
        ENNReal.ofReal (Real.exp (-k * (3 : ℝ) ^ n)) :=
      add_le_add (ENNReal.ofReal_le_ofReal hexp₁) (ENNReal.ofReal_le_ofReal hexp₂)
    _ = ENNReal.ofReal (2 * Real.exp (-k * (3 : ℝ) ^ n)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal habsorb

end Rigidity.Percolation
