import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedGradientDiscrepancy
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuTrimmedTail

/-!
# Stochastic localization of the coarsened gradient on triadic cubes

The energy comparison controls the coarsened gradient discrepancy on
the agreement event. The separate gradient bounds and the rare-event
indicator control the complement of this event.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory
open scoped ENNReal Classical

variable {d : ℕ}

private theorem sqrt_add_le_sum_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Corrected strength of Lemma 4.11 on triadic cubes. The trimmed
optimizer uses `finiteClusterHarmonic ω U (localCrossingClusterVertices ω U n)`,
with tests at the lattice interior of the cube. The decay is the source
rate and the positive stochastic exponent depends only on dimension. -/
theorem exists_osBound_cubeMuLocalGradientDiscrepancy [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hp : criticalProbability d < (p : ℝ)) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (U : TriadicCube d) (n : ℕ),
      n < U.scale → K * U.scale ≤ (3 : ℝ) ^ n → ∀ q : Fin d → ℝ,
        OsBound (latticeBondLaw d p) (1 / (2 * (d : ℝ) - 1))
          (C * √(∑ i, q i ^ 2) *
            (√(√(((1 : ℝ) / 3) ^ (U.scale - n))) + √(√(((1 : ℝ) / 3) ^ n))))
          (fun ω => cubeMuLocalGradientDiscrepancy ω U n q) := by
  let k := 2 * (d - 1)
  let s := 1 / (2 * (d : ℝ) - 1)
  let r := 1 / (k : ℝ)
  let A := (3 : ℝ) ^ d * coarseGradConstant d
  let B₀ := 4 * (3 : ℝ) ^ d * √(d : ℝ) * √(2 * (d : ℝ)) * coarseGradConstant d ^ 2
  let B := B₀ * √(d : ℝ)
  let L₁ := (2 : ℝ) ^ ((2 * s + 2 * s) / (2 * s * (2 * s)))
  let L₂ := (2 : ℝ) ^ ((r + 1) / (r * 1))
  let F : ℝ := 2 ^ (1 / s)
  have hd₀ : 0 < d := by omega
  have hk : 0 < k := by dsimp only [k]; omega
  have hkR : (k : ℝ) + 1 = 2 * (d : ℝ) - 1 := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  have hr : 0 < r := by dsimp only [r]; positivity
  have hs : 0 < s := by dsimp only [s]; rw [← hkR]; positivity
  have hsr : s ≤ r := by
    dsimp only [s, r]
    rw [← hkR]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hGoodExp : 2 * s * (2 * s) / (2 * s + 2 * s) = s := by
    rw [show 2 * s + 2 * s = 4 * s by ring]
    field_simp [hs.ne']
    ring
  have hBadExp : r * 1 / (r + 1) = s := by
    have hk₀ : (k : ℝ) ≠ 0 := by positivity
    have hsum : 1 / (k : ℝ) + 1 = ((k : ℝ) + 1) / (k : ℝ) := by
      simp only [add_div, div_self hk₀, add_comm]
    dsimp only [r, s]
    rw [mul_one, hsum, div_div_div_cancel_right₀ hk₀, hkR]
  have hA : 0 ≤ A := mul_nonneg (by positivity) (coarseGradConstant_nonneg d)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB : 0 ≤ B := mul_nonneg hB₀ (Real.sqrt_nonneg _)
  obtain ⟨K₁, C_E, hK₁, hC_E, henergy⟩ := exists_osBound_cubeMuLocalEnergyDiscrepancy hd hp
  obtain ⟨K₂, c, _hK₂, hc, hfail⟩ := exists_measure_localizationAgreementEvent_compl_le hd hp
  obtain ⟨C_M, hC_M, hmajorant⟩ := exists_osBound_partitionSizeSum_average hd hp hk
  let K := max K₁ K₂
  let A' := A * L₁ * √C_M * √C_E
  let B' := B * L₂ * C_M / c
  let C := F * (A' + B' + 1)
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨K, C, hK₁.trans_le (le_max_left _ _), hC, ?_⟩
  intro U n hn hKn q
  let μ := latticeBondLaw d p
  let E := (localizationAgreementEvent U n)ᶜ
  let I : Configuration d → ℝ := E.indicator fun _ => 1
  let M (ω : Configuration d) := partitionSizeSum ω U.toIntegerCube.vertices k / U.latticeVolume
  let W (ω : Configuration d) := cubeMuLocalEnergyDiscrepancy ω U n q
  let a := √(((1 : ℝ) / 3) ^ (U.scale - n))
  let b := ((1 : ℝ) / 3) ^ n
  let τ := 1 / (c * (3 : ℝ) ^ n)
  let Q₂ := ∑ i, q i ^ 2
  let Q := √Q₂
  let H := ∑ i, |q i|
  have hQ₂ : 0 ≤ Q₂ := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hHle : H ≤ √(d : ℝ) * Q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun i => |q i|)
    have hsq : H ^ 2 ≤ (d : ℝ) * Q₂ := by
      simpa only [H, Q₂, one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] using h
    rw [← Real.sqrt_mul (show 0 ≤ (d : ℝ) by positivity)]
    exact Real.le_sqrt_of_sq_le hsq
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hble : b ≤ √b := Real.le_sqrt_self_iff.mpr hb₁
  have hbquarter : √b ≤ √(√b) := Real.sqrt_le_sqrt hble
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτb : τ = b / c := by dsimp only [τ, b]; rw [div_pow, one_pow, div_div, mul_comm]
  have hM (ω : Configuration d) : 0 ≤ M ω :=
    div_nonneg (partitionSizeSum_nonneg _ _) U.latticeVolume_pos.le
  have hI (ω : Configuration d) : 0 ≤ I ω := Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hKn₁ : K₁ * U.scale ≤ (3 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hKn
  have hKn₂ : K₂ * U.scale ≤ (3 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hKn
  have hIndicator : OsBound μ 1 τ I := by
    apply Rigidity.Proofs.Cluster.osBound_indicator μ hτ
    dsimp only [μ, E, τ]
    rw [one_div_one_div]
    simpa only [neg_mul] using hfail U n hn hKn₂
  have hTailM : OsBound μ r C_M M := hmajorant U
  have hTailMhalf : OsBound μ (2 * s) (√C_M) (fun ω => √(M ω)) :=
    LatticeProb.OsBound.of_exponent_le (by linarith [hsr])
      (Rigidity.Proofs.Cluster.osBound_sqrt_of_nonneg_scale hC_M.le hTailM)
  have hE : OsBound μ s (C_E * Q₂ * (a + b)) W := henergy U n hn hKn₁ q
  have hTailWhalf := Rigidity.Proofs.Cluster.osBound_sqrt_of_nonneg_scale
    (show 0 ≤ C_E * Q₂ * (a + b) by positivity) hE
  have hGoodProd : OsBound μ s (L₁ * (√C_M * √(C_E * Q₂ * (a + b))))
      (fun ω => √(M ω) * √(W ω)) := by
    have h := Rigidity.Proofs.Cluster.OsBound.mul (by positivity) (by positivity) (Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) hTailMhalf hTailWhalf
    rw [hGoodExp] at h
    exact h
  have hBadProd : OsBound μ s (L₂ * (C_M * τ)) (fun ω => M ω * I ω) := by
    have h := Rigidity.Proofs.Cluster.OsBound.mul hr one_pos hC_M.le hM hI hTailM hIndicator
    rw [hBadExp] at h
    exact h
  have hBoth := Rigidity.Proofs.Cluster.OsBound.add hs
    (osBound_const_mul_of_nonneg hA hGoodProd)
    (osBound_const_mul_of_nonneg (mul_nonneg hB hQ) hBadProd)
  have hSqrtScale : √(C_E * Q₂ * (a + b)) = √C_E * Q * √(a + b) := by
    rw [Real.sqrt_mul (mul_nonneg hC_E.le hQ₂), Real.sqrt_mul hC_E.le]
  refine Rigidity.Proofs.Cluster.OsBound.mono_ae ?_ ?_ hBoth
  · change F * (A * (L₁ * (√C_M * √(C_E * Q₂ * (a + b)))) +
      B * Q * (L₂ * (C_M * τ))) ≤ C * Q * (√a + √(√b))
    rw [hSqrtScale, hτb]
    have hrad := (sqrt_add_le_sum_sqrt ha hb).trans (add_le_add le_rfl hbquarter)
    have hscaled : A' * √(a + b) + B' * b ≤ (A' + B' + 1) * (√a + √(√b)) := by
      refine (add_le_add (mul_le_mul_of_nonneg_left hrad hA')
        (mul_le_mul_of_nonneg_left (hble.trans hbquarter) hB')).trans ?_
      nlinarith [mul_nonneg hB' (Real.sqrt_nonneg a), Real.sqrt_nonneg a, Real.sqrt_nonneg (√b)]
    calc
      _ = F * Q * (A' * √(a + b) + B' * b) := by dsimp only [A', B']; ring
      _ ≤ F * Q * ((A' + B' + 1) * (√a + √(√b))) :=
        mul_le_mul_of_nonneg_left hscaled (mul_nonneg hF.le hQ)
      _ = _ := by dsimp only [C]; ring
  · filter_upwards [ae_partitionEvent hd hp] with ω hP
    change cubeMuLocalGradientDiscrepancy ω U n q ≤
      A * (√(M ω) * √(W ω)) + B * Q * (M ω * I ω)
    by_cases hω : ω ∈ localizationAgreementEvent U n
    · have hi : I ω = 0 :=
        Set.indicator_of_notMem (by simpa only [E, Set.mem_compl_iff, not_not] using hω) _
      rw [hi, mul_zero, mul_zero, add_zero]
      calc
        _ ≤ _ := cubeMuLocalGradientDiscrepancy_le_of_agreement hd₀ hP hn hω.2.1 hω.2.2 q
        _ = _ := by dsimp only [A, M, W, k]; ring
    · have hi : I ω = 1 := Set.indicator_of_mem (show ω ∈ E from hω) _
      rw [hi, mul_one]
      calc
        _ ≤ B₀ * H * M ω := cubeMuLocalGradientDiscrepancy_le_partitionSizeSum hd₀ hP hn q
        _ ≤ B₀ * (√(d : ℝ) * Q) * M ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHle hB₀) (hM ω)
        _ = B * Q * M ω := by dsimp only [B]; ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Rigidity.Percolation
