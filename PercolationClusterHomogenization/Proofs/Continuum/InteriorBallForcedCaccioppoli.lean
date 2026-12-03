import PercolationClusterHomogenization.Proofs.Continuum.EuclideanBallScaledCutoff
import PercolationClusterHomogenization.Proofs.Continuum.InteriorForcedCutoffEnergy

/-!
# Interior forced Caccioppoli estimate

A smooth ball cutoff bounds the interior gradient energy by shifted value and forcing energies.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The forced Caccioppoli inequality on concentric Euclidean balls. -/
theorem exists_euclideanBall_shifted_forced_caccioppoli (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Point d) (r : ℝ), 0 < r →
      ∀ {U : Set (Point d)} (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
        (hF : ∀ i, MemLp (F i) 2 (volume.restrict U)),
      ∀ (c : ℝ), MemLp (fun x => u.value x - c) 2 (volume.restrict U) →
      euclideanBall z r ⊆ U → HasZeroTrace u → IsScalarForced 1 u F hF →
      Integrable (fun x => ∑ i, (u.grad i x) ^ 2) (volume.restrict (euclideanBall z (r / 2))) ∧
      Integrable (fun x => (u.value x - c) ^ 2) (volume.restrict (euclideanBall z r)) ∧
      Integrable (fun x => ∑ i, (F i x) ^ 2) (volume.restrict (euclideanBall z r)) ∧
      (∫ x in euclideanBall z (r / 2), ∑ i, (u.grad i x) ^ 2) ≤
        C / r ^ 2 * (∫ x in euclideanBall z r, (u.value x - c) ^ 2) +
        4 * (∫ x in euclideanBall z r, ∑ i, (F i x) ^ 2) := by
  obtain ⟨K, hK, hcut⟩ := exists_euclideanBall_cutoff d
  refine ⟨10 * (d : ℝ) * K ^ 2, by positivity, ?_⟩
  intro z r hr U u F hF c hshift hsubset htrace hu
  obtain ⟨η, hη, hηc, hηrange, hηone, hηsupport, hηderiv⟩ := hcut z r hr
  let φ : TestFunction U := ⟨η, hη, hηc, hηsupport.trans hsubset⟩
  obtain ⟨hA, hB, hD, henergy⟩ :=
    isScalarForced_shifted_cutoff_energy u F hF htrace hu φ c hshift
  change Integrable (fun x => η x ^ 2 * ∑ i, (u.grad i x) ^ 2) (volume.restrict U) at hA
  change Integrable (fun x => (u.value x - c) ^ 2 * ∑ i, (partialDeriv i η x) ^ 2)
    (volume.restrict U) at hB
  change Integrable (fun x => η x ^ 2 * ∑ i, (F i x) ^ 2) (volume.restrict U) at hD
  change (∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2) ≤
    10 * (∫ x in U, (u.value x - c) ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) +
    4 * (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) at henergy
  let B := euclideanBall z r
  let b := euclideanBall z (r / 2)
  change B ⊆ U at hsubset
  have hBm : MeasurableSet B := by
    exact (Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)).measurableSet
  have hbm : MeasurableSet b := by
    exact (Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)).measurableSet
  have hv : Integrable (fun x => (u.value x - c) ^ 2) (volume.restrict U) := by
    have h := hshift.integrable_mul hshift
    change Integrable (fun x => (u.value x - c) * (u.value x - c)) (volume.restrict U) at h
    simpa only [pow_two] using h
  have hg : Integrable (fun x => ∑ i, (u.grad i x) ^ 2) (volume.restrict U) := by
    apply integrable_finsetSum
    intro i _
    have h := (u.grad_memLp i).integrable_mul (u.grad_memLp i)
    change Integrable (fun x => u.grad i x * u.grad i x) (volume.restrict U) at h
    simpa only [pow_two] using h
  have hf : Integrable (fun x => ∑ i, (F i x) ^ 2) (volume.restrict U) := by
    apply integrable_finsetSum
    intro i _
    have h := (hF i).integrable_mul (hF i)
    change Integrable (fun x => F i x * F i x) (volume.restrict U) at h
    simpa only [pow_two] using h
  have hrest {f : Point d → ℝ} (hf : Integrable f (volume.restrict U)) (s : Set (Point d)) :
      Integrable f (volume.restrict (U ∩ s)) :=
    hf.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hbsub : b ⊆ U := by
    apply Set.Subset.trans _ hsubset
    exact Set.preimage_mono (Metric.ball_subset_ball (by linarith))
  change Integrable (fun x => ∑ i, (u.grad i x) ^ 2) (volume.restrict b) ∧
    Integrable (fun x => (u.value x - c) ^ 2) (volume.restrict B) ∧
    Integrable (fun x => ∑ i, (F i x) ^ 2) (volume.restrict B) ∧
    (∫ x in b, ∑ i, (u.grad i x) ^ 2) ≤
      (10 * (d : ℝ) * K ^ 2) / r ^ 2 * (∫ x in B, (u.value x - c) ^ 2) +
      4 * (∫ x in B, ∑ i, (F i x) ^ 2)
  rw [← Set.inter_eq_right.mpr hbsub, ← Set.inter_eq_right.mpr hsubset]
  refine ⟨hrest hg b, hrest hv B, hrest hf B, ?_⟩
  have hηzero (x : Point d) (hx : x ∉ B) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (hηsupport ht))
  have hderivzero (i : Fin d) (x : Point d) (hx : x ∉ B) : partialDeriv i η x = 0 := by
    unfold partialDeriv
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hηsupport ht))]
    rfl
  have hleft : (∫ x in U ∩ b, ∑ i, (u.grad i x) ^ 2) ≤
      ∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2 := by
    rw [← setIntegral_indicator hbm]
    apply integral_mono_ae (hg.indicator hbm) hA
    filter_upwards [] with x
    by_cases hx : x ∈ b
    · simp only [indicator_of_mem hx, hηone x hx, one_pow, one_mul, le_refl]
    · simp only [indicator_of_notMem hx]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hright₁ : (∫ x in U, (u.value x - c) ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) ≤
      ((d : ℝ) * (K / r) ^ 2) * (∫ x in U ∩ B, (u.value x - c) ^ 2) := by
    rw [← setIntegral_indicator hBm, ← integral_const_mul]
    apply integral_mono_ae hB ((hv.indicator hBm).const_mul _)
    filter_upwards [] with x
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx]
      rw [mul_comm ((d : ℝ) * (K / r) ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc
        ∑ i, (partialDeriv i η x) ^ 2 ≤ ∑ _i : Fin d, (K / r) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [sq_abs] using
            (sq_le_sq₀ (abs_nonneg _) (div_nonneg hK hr.le)).2 (hηderiv i x)
        _ = (d : ℝ) * (K / r) ^ 2 := by simp
    · simp only [indicator_of_notMem hx, mul_zero]
      simp [hderivzero _ _ hx]
  have hright₂ : (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) ≤
      ∫ x in U ∩ B, ∑ i, (F i x) ^ 2 := by
    rw [← setIntegral_indicator hBm]
    apply integral_mono_ae hD (hf.indicator hBm)
    filter_upwards [] with x
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx]
      have hsq : η x ^ 2 ≤ 1 := by nlinarith [(hηrange x).1, (hηrange x).2]
      have hsum : 0 ≤ ∑ i, (F i x) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (F i x))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hsum
    · simp [hx, hηzero x hx]
  calc
    _ ≤ (∫ x in U, η x ^ 2 * ∑ i, (u.grad i x) ^ 2) := hleft
    _ ≤ 10 * (∫ x in U, (u.value x - c) ^ 2 * ∑ i, (partialDeriv i η x) ^ 2) +
      4 * (∫ x in U, η x ^ 2 * ∑ i, (F i x) ^ 2) := henergy
    _ ≤ 10 * (((d : ℝ) * (K / r) ^ 2) * (∫ x in U ∩ B, (u.value x - c) ^ 2)) +
      4 * (∫ x in U ∩ B, ∑ i, (F i x) ^ 2) := by gcongr
    _ = _ := by field_simp

end PercolationClusterHomogenization.Continuum
