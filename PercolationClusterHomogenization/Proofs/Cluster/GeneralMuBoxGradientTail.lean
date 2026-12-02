import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxEnergyTail

/-!
# Stochastic gradient localization on translated cubes

The common-cluster energy controls the gradient discrepancy on
agreement. The sum of the two coarsened-gradient magnitudes controls
it on exceptional configurations.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory Rigidity.Proofs.Cluster
open scoped ENNReal Classical

variable {d : ℕ}

private theorem sqrt_mul_sqrt_sqrt_le {x y : ℝ} (hxy : x ≤ y) (hy : 1 ≤ y) :
    √x * √(√y) ≤ y := by
  have hy₀ := zero_le_one.trans hy
  have hr : √y ≤ y := Real.sqrt_le_self_iff.mpr (Or.inr hy)
  exact (mul_le_mul (Real.sqrt_le_sqrt hxy) (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (by rw [← sq, Real.sq_sqrt hy₀])

/-- Corrected strength of Lemma 4.11 on the translated-cube family.
The local optimizer uses `boxLocalHarmonic`, imposing harmonicity
at the lattice interior of the original box. The condition `n < m`
ensures a nonempty trim. The tail exponent depends only on dimension. -/
theorem exists_osBound_translatedCubeMuGradientDiscrepancy [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hp : criticalProbability d < (p : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), ∀ z : Vertex d, ∀ (hn : n < m)
      (hz : ∀ i, (3 : ℤ) ^ n ∣ z i), C * m ≤ (3 : ℝ) ^ n → ∀ q : Fin d → ℝ,
        OsBound (latticeBondLaw d p) (1 / (4 * (d : ℝ) - 3))
          (C * √(∑ i, q i ^ 2) *
            (√(√(((1 : ℝ) / 3) ^ (m - n))) + √(√(((1 : ℝ) / 3) ^ n))))
          (fun ω => translatedCubeMuGradientDiscrepancy ω z (by omega : 0 < d) hn hz q) := by
  let μ := latticeBondLaw d p
  let k := 2 * (d - 1)
  let j := k + d
  let l := 4 * d - 3
  let s := 1 / (4 * (d : ℝ) - 3)
  let r := 1 / (j : ℝ)
  let A₀ := (2 * (d : ℝ)) * coarseGradConstant d ^ 2 * √(4 * (d : ℝ))
  let A := (3 : ℝ) ^ d * coarseGradConstant d * √A₀
  let B := 2 * (3 : ℝ) ^ d * √(2 * (d : ℝ)) * coarseGradConstant d ^ 2
  have hd₀ : 0 < d := by omega
  have hj : 0 < j := by dsimp only [j, k]; omega
  have hl : 0 < l := by dsimp only [l]; omega
  have hkl : k ≤ l := by dsimp only [k, l]; omega
  have hjl : j + 1 ≤ l := by dsimp only [j, k, l]; omega
  have hlR : (l : ℝ) = 4 * (d : ℝ) - 3 := by
    dsimp only [l]
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * d)]
    push_cast
    ring
  have hsl : s = 1 / (l : ℝ) := by rw [hlR]
  have hs : 0 < s := by rw [hsl]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hsr : s ≤ r * 1 / (r + 1) := by
    rw [hsl, show r * 1 / (r + 1) = 1 / ((j : ℝ) + 1) from reciprocal_add_one (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hjl)
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hA : 0 ≤ A := by
    have hC := coarseGradConstant_nonneg d
    dsimp only [A]
    positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨K, c, hK, hc, hrare⟩ := exists_measure_translatedCubeLocalizationAgreement_compl_le hd hp
  obtain ⟨C₁, hC₁, hG⟩ := exists_osBound_partitionSizeSum_finset_average hd hp hl
  obtain ⟨C₂, hC₂, hM⟩ := exists_osBound_partitionSizeSum_finset_average hd hp hj
  obtain ⟨C₃, hC₃, hsplit⟩ :=
    exists_osBound_of_rare_event_split μ hs hr hsr hC₁.le hC₂.le hA hB hc
  let C := max K (√(d : ℝ) * C₃)
  refine ⟨C, hK.trans_le (le_max_left _ _), ?_⟩
  intro m n z hn hz hscale q
  let S := (translatedCube m z).vertices
  let D := ((translatedCube m z).triadicTrim n).vertices
  let E := (localizationAgreementOn S D n)ᶜ
  let a := √(√(((1 : ℝ) / 3) ^ (m - n)))
  let b := ((1 : ℝ) / 3) ^ n
  let H := ∑ i, |q i|
  let Q := √(∑ i, q i ^ 2)
  let G (ω : Configuration d) := partitionSizeSum ω S l / S.card
  let M (ω : Configuration d) := partitionSizeSum ω S j / S.card
  let N (ω : Configuration d) := partitionSizeSum ω S k / S.card
  let X (ω : Configuration d) := translatedCubeMuGradientDiscrepancy ω z hd₀ hn hz q
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hS := translatedCube_vertices_nonempty m z
  have hV := translatedCube_card_pos (m := m) z
  have hbEq : c / b = c * (3 : ℝ) ^ n := by
    dsimp only [b]
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
  have hrare' : μ E ≤ ENNReal.ofReal (Real.exp (-(c / b))) := by
    rw [hbEq]
    have hKm : K * (m : ℝ) ≤ (3 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hscale
    simpa only [neg_mul] using hrare m n z hn hKm
  have hG' : OsBound μ s C₁ G := hsl.symm ▸ hG S hS
  have hM' : OsBound μ r C₂ M := hM S hS
  have hgood : ∀ᵐ ω ∂μ, ω ∉ E → X ω ≤ H * (A * a * G ω) := by
    filter_upwards with ω hω
    have hw : ω ∈ localizationAgreementOn S D n := not_not.mp hω
    have hg := translatedCubeMuGradientDiscrepancy_le_of_agreement hd₀ hn hz hw.1 hw.2.1 hw.2.2 q
    have he := translatedCubeMuEnergyDiscrepancy_le_of_agreement hd₀ hn hz hw.1 hw.2.1 hw.2.2 q
    let W := translatedCubeMuEnergyDiscrepancy ω z hd₀ hn hz q
    have he' : W ≤ H ^ 2 * A₀ * √(((1 : ℝ) / 3) ^ (m - n)) * √(G ω) := by
      refine he.trans_eq ?_
      dsimp only [H, A₀, G, l, S]
      ring
    have hroot : √W ≤ H * √A₀ * a * √(√(G ω)) := by
      refine (Real.sqrt_le_sqrt he').trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (mul_nonneg (sq_nonneg H) hA₀),
        Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH]
    have hNG : N ω ≤ G ω :=
      div_le_div_of_nonneg_right (partitionSizeSum_le_of_exponent_le hw.1 S hkl) hV.le
    have hG₁ : 1 ≤ G ω := one_le_partitionSizeSum_div hw.1 hS l
    have hC := coarseGradConstant_nonneg d
    change X ω ≤ _
    calc
      _ ≤ (3 : ℝ) ^ d * coarseGradConstant d * √(N ω) * √W := hg
      _ ≤ (3 : ℝ) ^ d * coarseGradConstant d * √(N ω) * (H * √A₀ * a * √(√(G ω))) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = H * (A * a * (√(N ω) * √(√(G ω)))) := by dsimp only [A]; ring
      _ ≤ H * (A * a * G ω) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sqrt_mul_sqrt_sqrt_le hNG hG₁) (mul_nonneg hA ha)) hH
  have hbad : ∀ᵐ ω ∂μ, ω ∈ E → X ω ≤ H * (B * M ω) := by
    filter_upwards [ae_partitionEvent hd hp] with ω hP _
    refine (translatedCubeMuGradientDiscrepancy_le_partitionSizeSum hd₀ hn hz hP q).trans_eq ?_
    dsimp only [H, B, M, j, k, S]
    ring
  have hX := hsplit ha hb hH (fun ω => div_nonneg (partitionSizeSum_nonneg _ _) hV.le)
    (fun ω => div_nonneg (partitionSizeSum_nonneg _ _) hV.le) hG' hM' hrare' hgood hbad
  have hHle : H ≤ √(d : ℝ) * Q := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (sum_abs_slope_sq_le q)
  have hb₁ : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb' : b ≤ √(√b) :=
    (Real.le_sqrt_self_iff.mpr hb₁).trans
      (Real.sqrt_le_sqrt (Real.le_sqrt_self_iff.mpr hb₁))
  refine Rigidity.Proofs.Cluster.OsBound.mono_ae ?_ (Filter.Eventually.of_forall fun _ => le_rfl) hX
  change C₃ * H * (a + b) ≤ C * Q * (a + √(√b))
  calc
    _ ≤ C₃ * (√(d : ℝ) * Q) * (a + b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHle hC₃.le) (add_nonneg ha hb.le)
    _ = (√(d : ℝ) * C₃) * Q * (a + b) := by ring
    _ ≤ C * Q * (a + √(√b)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)
        (add_le_add le_rfl hb') (add_nonneg ha hb.le) (by dsimp only [C]; positivity)

end Rigidity.Percolation
