import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuCollarTail
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedBadEvent
import PercolationClusterHomogenization.Proofs.Cluster.OsTailLocalization
import PercolationClusterHomogenization.Proofs.Partition.LocalizationAgreementEvent
import PercolationClusterHomogenization.Proofs.Partition.PartitionSizeAverage

/-!
# Stochastic localization of the minimizer energy on triadic cubes

The collar bound on agreement and the partition moment on exceptional
configurations give a stretched-exponential bound for the energy of
the difference of the optimizers on their common cluster.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory Rigidity.Proofs.Cluster
open scoped ENNReal Classical

variable {d : ℕ}

theorem osBound_const_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s θ a : ℝ} {X : Ω → ℝ} (ha : 0 ≤ a) (hX : OsBound μ s θ X) :
    OsBound μ s (a * θ) (fun ω => a * X ω) :=
  Rigidity.Proofs.Cluster.osBound_const_mul_of_nonneg ha hX

/-- Corrected strength of (4.44) on triadic cubes. The trimmed optimizer
uses `finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n)`,
with harmonicity at the lattice interior of `U`. The energy discrepancy
has the source exponent and decay rates, uniformly over the cube and
trimming scale under its scaling condition. -/
theorem exists_osBound_cubeMuLocalEnergyDiscrepancy [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hp : criticalProbability d < (p : ℝ)) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (U : TriadicCube d) (n : ℕ),
      n < U.scale → K * U.scale ≤ (3 : ℝ) ^ n → ∀ q : Fin d → ℝ,
        OsBound (latticeBondLaw d p) (1 / (2 * (d : ℝ) - 1))
          (C * (∑ i, q i ^ 2) *
            (√(((1 : ℝ) / 3) ^ (U.scale - n)) + ((1 : ℝ) / 3) ^ n))
          (fun ω => cubeMuLocalEnergyDiscrepancy ω U n q) := by
  let s := 1 / (2 * (d : ℝ) - 1)
  let k := 2 * (d - 1)
  let r := 1 / (k : ℝ)
  let A := (2 * (d : ℝ)) * coarseGradConstant d ^ 2 * √(4 * (d : ℝ))
  let B := (8 * (d : ℝ)) * coarseGradConstant d ^ 2
  let L := (2 : ℝ) ^ ((r + 1) / (r * 1))
  have hd₀ : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < k := by dsimp only [k]; omega
  have hs : 0 < s := by dsimp only [s]; apply one_div_pos.mpr; linarith
  have hr : 0 < r := by dsimp only [r]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hkR : (k : ℝ) = 2 * (d : ℝ) - 2 := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  have hexp : r * 1 / (r + 1) = s := by
    have hk₀ : (k : ℝ) ≠ 0 := by positivity
    have hsum : 1 / (k : ℝ) + 1 = ((k : ℝ) + 1) / (k : ℝ) := by
      simp only [add_div, div_self hk₀, add_comm]
    have hk₁ : (k : ℝ) + 1 = 2 * (d : ℝ) - 1 := by rw [hkR]; ring
    dsimp only [r, s]
    rw [mul_one, hsum, div_div_div_cancel_right₀ hk₀, hk₁]
  obtain ⟨K, c, hK, hc, hbad⟩ := exists_measure_localizationAgreementEvent_compl_le hd hp
  obtain ⟨C₁, hC₁, hcollar⟩ := exists_osBound_sqrt_partitionSizeSum_div hd hp
  obtain ⟨C₂, hC₂, hmajorant⟩ := exists_osBound_partitionSizeSum_average hd hp hk
  let A' := A * C₁
  let B' := B * L * C₂ / c
  let F : ℝ := 2 ^ (1 / s)
  let C := (d : ℝ) * F * (A' + B' + 1)
  have hA' : 0 ≤ A' := mul_nonneg hA hC₁.le
  have hB' : 0 ≤ B' := div_nonneg (mul_nonneg (mul_nonneg hB hL.le) hC₂.le) hc.le
  have hF : 0 ≤ F := Real.rpow_nonneg (by norm_num) _
  have hC : 0 < C := by
    have hdPos : 0 < (d : ℝ) := by exact_mod_cast hd₀
    dsimp only [C, F]
    positivity
  refine ⟨K, C, hK, hC, ?_⟩
  intro U n hn hscale q
  let μ := latticeBondLaw d p
  let E := (localizationAgreementEvent U n)ᶜ
  let τ := 1 / (c * (3 : ℝ) ^ n)
  let a := √(((1 : ℝ) / 3) ^ (U.scale - n))
  let b := ((1 : ℝ) / 3) ^ n
  let H := ∑ i, |q i|
  let I := E.indicator (fun _ => (1 : ℝ))
  let M (ω : Configuration d) := partitionSizeSum ω U.toIntegerCube.vertices k / U.latticeVolume
  let N (ω : Configuration d) :=
    √(partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hM (ω : Configuration d) : 0 ≤ M ω :=
    div_nonneg (partitionSizeSum_nonneg _ _) U.latticeVolume_pos.le
  have hI (ω : Configuration d) : 0 ≤ I ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hIndicator : OsBound μ 1 τ I := by
    apply osBound_indicator μ hτ
    dsimp only [μ, E, τ]
    rw [one_div_one_div]
    simpa only [neg_mul] using hbad U n hn hscale
  have hTailM : OsBound μ r C₂ M := hmajorant U
  have hProduct : OsBound μ s (L * (C₂ * τ)) (fun ω => M ω * I ω) := by
    have h := Rigidity.Proofs.Cluster.OsBound.mul hr one_pos hC₂.le hM hI hTailM hIndicator
    rw [hexp] at h
    exact h
  have hTailN : OsBound μ s C₁ N := hcollar U
  have hGood := osBound_const_mul_of_nonneg (mul_nonneg hA ha) hTailN
  have hBad := osBound_const_mul_of_nonneg hB hProduct
  have hSum := osBound_const_mul_of_nonneg (sq_nonneg H) (Rigidity.Proofs.Cluster.OsBound.add hs hGood hBad)
  have hτb : τ = b / c := by
    dsimp only [τ, b]
    rw [div_pow, one_pow, div_div, mul_comm]
  have hq : H ^ 2 ≤ (d : ℝ) * ∑ i, q i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ))
      (fun i => |q i|)
    simpa only [H, one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  refine OsBound.mono_ae ?_ ?_ hSum
  · change H ^ 2 * (F * (A * a * C₁ + B * (L * (C₂ * τ)))) ≤ C * (∑ i, q i ^ 2) * (a + b)
    rw [hτb]
    have hscale' : A' * a + B' * b ≤ (A' + B' + 1) * (a + b) := by
      nlinarith only [mul_nonneg hA' hb, mul_nonneg hB' ha, ha, hb]
    calc
      _ = H ^ 2 * (F * (A' * a + B' * b)) := by dsimp only [A', B']; ring
      _ ≤ H ^ 2 * (F * ((A' + B' + 1) * (a + b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale' hF) (sq_nonneg _)
      _ ≤ ((d : ℝ) * ∑ i, q i ^ 2) * (F * ((A' + B' + 1) * (a + b))) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by dsimp only [C]; ring
  · filter_upwards [ae_partitionEvent hd hp] with ω hP
    change cubeMuLocalEnergyDiscrepancy ω U n q ≤ H ^ 2 * (A * a * N ω + B * (M ω * I ω))
    by_cases hω : ω ∈ localizationAgreementEvent U n
    · have he := cubeMuLocalEnergyDiscrepancy_le_of_agreement hd₀ hP hn hω.2.1 hω.2.2 q
      have hi : I ω = 0 := Set.indicator_of_notMem (by simpa only [E, Set.mem_compl_iff, not_not] using hω) _
      rw [hi, mul_zero, mul_zero, add_zero]
      calc
        _ ≤ _ := he
        _ = _ := by
          dsimp only [H, A, a, N]
          ring
    · have he := cubeMuLocalEnergyDiscrepancy_le_partitionSizeSum hd₀ hn hP q
      have hi : I ω = 1 := Set.indicator_of_mem (show ω ∈ E from hω) _
      rw [hi, mul_one]
      calc
        _ ≤ _ := he
        _ = H ^ 2 * (B * M ω) := by
          dsimp only [H, B, M, k]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hA ha) (Real.sqrt_nonneg _))) (sq_nonneg _)

end Rigidity.Percolation
