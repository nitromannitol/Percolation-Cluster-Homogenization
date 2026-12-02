import PercolationClusterHomogenization.Proofs.Partition.LocalCappedPartition
import PercolationClusterHomogenization.Proofs.Partition.PartitionLargeCell

/-!
# Localization agreement event

The global partition has small cells and agrees with the locally capped
partition on the interior except on an exponentially unlikely event.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The global cells meeting the cube are below the cap, and the local and global
partition cubes agree on the cap-scale interior. -/
def localizationAgreementEvent (A : TriadicCube d) (n : ℕ) : Set (Configuration d) :=
  {ω | PartitionEvent ω ∧
    (∀ x ∈ A.vertices, (partitionCube ω x).scale < n) ∧
    (∀ x ∈ A.boundaryInterior n,
      localCappedPartitionCube ω A.vertices n x = partitionCube ω x)}

/-- The localization agreement event fails with exponentially small probability. -/
theorem exists_measure_localizationAgreementEvent_compl_le [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hpc : criticalProbability d < (p : ℝ)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (A : TriadicCube d) (n : ℕ),
      n < A.scale → K * A.scale ≤ (3 : ℝ) ^ n →
      latticeBondLaw d p (localizationAgreementEvent A n)ᶜ ≤
        ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ n)) := by
  classical
  obtain ⟨K₁, c₁, hK₁, hc₁, hlarge⟩ := exists_measure_large_partitionCube_le_exp hd hpc
  obtain ⟨K₂, C, c₂, hK₂, hC, hc₂, hdisagree⟩ :=
    exists_measure_partitionCube_ne_localCappedPartitionCube_le_exp hd hpc
  let k : ℝ := min c₁ c₂
  let L : ℝ := 1 + C
  have hk : 0 < k := lt_min hc₁ hc₂
  have hL : 0 < L := by dsimp [L]; positivity
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by dsimp [L]; linarith)
  let K : ℝ := K₁ + K₂ + 1 + 2 * Real.log L / k
  have hterm : 0 ≤ 2 * Real.log L / k := by positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKK₁ : K₁ ≤ K := by dsimp [K]; linarith
  have hKK₂ : K₂ ≤ K := by dsimp [K]; linarith
  have hKlog : 2 * Real.log L / k ≤ K := by dsimp [K]; linarith
  refine ⟨K, k / 2, hK, by positivity, ?_⟩
  intro A n hn hKm
  have hm : (1 : ℝ) ≤ A.scale := by exact_mod_cast (show 1 ≤ A.scale by omega)
  have hKle : K ≤ K * (A.scale : ℝ) := by
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hm)]
  have hthreshold₁ : K₁ * A.scale ≤ (3 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right hKK₁ (Nat.cast_nonneg _)).trans hKm
  have hthreshold₂ : K₂ * A.scale ≤ (3 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right hKK₂ (Nat.cast_nonneg _)).trans hKm
  have hbudget : Real.log L ≤ k / 2 * (3 : ℝ) ^ n := by
    have h := mul_le_mul_of_nonneg_left (hKlog.trans (hKle.trans hKm)) hk.le
    have he : k * (2 * Real.log L / k) = 2 * Real.log L := by field_simp
    rw [he] at h
    linarith
  let μ := latticeBondLaw d p
  let E₀ : Set (Configuration d) := {ω | ¬ PartitionEvent ω}
  let E₁ : Set (Configuration d) := {ω | PartitionEvent ω ∧ ∃ x ∈ A.vertices,
    n ≤ (partitionCube ω x).scale}
  let E₂ : Set (Configuration d) := {ω | PartitionEvent ω ∧ ∃ x ∈ A.boundaryInterior n,
    partitionCube ω x ≠ localCappedPartitionCube ω A.vertices n x}
  have hnull : μ E₀ = 0 := ae_iff.1 (ae_partitionEvent hd hpc)
  have hsub : (localizationAgreementEvent A n)ᶜ ⊆ E₀ ∪ (E₁ ∪ E₂) := by
    intro ω hω
    by_cases hP : PartitionEvent ω
    · by_cases hsmall : ∀ x ∈ A.vertices, (partitionCube ω x).scale < n
      · right; right
        have hnot : ¬ ∀ x ∈ A.boundaryInterior n,
            localCappedPartitionCube ω A.vertices n x = partitionCube ω x := by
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
  have habsorb : L * Real.exp (-k * (3 : ℝ) ^ n) ≤
      Real.exp (-(k / 2) * (3 : ℝ) ^ n) := by
    calc L * Real.exp (-k * (3 : ℝ) ^ n) =
        Real.exp (Real.log L + -k * (3 : ℝ) ^ n) := by rw [Real.exp_add, Real.exp_log hL]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hbudget])
  calc μ (localizationAgreementEvent A n)ᶜ ≤ μ E₀ + (μ E₁ + μ E₂) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ENNReal.ofReal (Real.exp (-c₁ * (3 : ℝ) ^ n)) +
        ENNReal.ofReal (C * Real.exp (-c₂ * (3 : ℝ) ^ n)) := by
      rw [hnull, zero_add]
      exact add_le_add (hlarge A n hn hthreshold₁) (hdisagree A n hn hthreshold₂)
    _ ≤ ENNReal.ofReal (Real.exp (-k * (3 : ℝ) ^ n)) +
        ENNReal.ofReal (C * Real.exp (-k * (3 : ℝ) ^ n)) :=
      add_le_add (ENNReal.ofReal_le_ofReal hexp₁)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp₂ hC.le))
    _ = ENNReal.ofReal (L * Real.exp (-k * (3 : ℝ) ^ n)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [L]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal habsorb

end Rigidity.Percolation
