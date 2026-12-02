import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxCollarEnergy
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxExceptionalBounds
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxTailSupport
import PercolationClusterHomogenization.Proofs.Cluster.OsTailLocalization

/-!
# Stochastic energy localization on translated cubes

The collar estimate and the separate optimizer energy estimates give
the stochastic energy discrepancy on the full translated-cube family.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation MeasureTheory Rigidity.Proofs.Cluster
open scoped ENNReal Classical

variable {d : ℕ}

theorem reciprocal_add_one {k : ℝ} (hk : 0 < k) :
    (1 / k) * 1 / (1 / k + 1) = 1 / (k + 1) := by
  have hsum : 1 / k + 1 = (k + 1) / k := by
    simp only [add_div, div_self hk.ne', add_comm]
  rw [mul_one, hsum, div_div_div_cancel_right₀ hk.ne']

theorem sum_abs_slope_sq_le (q : Fin d → ℝ) :
    (∑ i, |q i|) ^ 2 ≤ (d : ℝ) * ∑ i, q i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ))
    (fun i => |q i|)
  simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

/-- Corrected strength of (4.44) for every translate by a vector in
`3^n ℤ^d`. The global optimizer uses the full partition closure, and
the local optimizer uses `boxLocalHarmonic`, with tests in the lattice
interior of the original box. The exponent and rates are those of (4.44). -/
theorem exists_osBound_translatedCubeMuEnergyDiscrepancy [NeZero d] (hd : 2 ≤ d)
    {p : unitInterval} (hp : criticalProbability d < (p : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), ∀ z : Vertex d, ∀ (hn : n < m)
      (hz : ∀ i, (3 : ℤ) ^ n ∣ z i), C * m ≤ (3 : ℝ) ^ n → ∀ q : Fin d → ℝ,
        OsBound (latticeBondLaw d p) (1 / (2 * (d : ℝ) - 1))
          (C * (∑ i, q i ^ 2) * (√(((1 : ℝ) / 3) ^ (m - n)) + ((1 : ℝ) / 3) ^ n))
          (fun ω => translatedCubeMuEnergyDiscrepancy ω z (by omega : 0 < d) hn hz q) := by
  let μ := latticeBondLaw d p
  let k := 2 * (d - 1)
  let l := 4 * d - 3
  let s := 1 / (2 * (d : ℝ) - 1)
  let r := 1 / (k : ℝ)
  let A := (2 * (d : ℝ)) * coarseGradConstant d ^ 2 * √(4 * (d : ℝ))
  let B := (8 * (d : ℝ)) * coarseGradConstant d ^ 2
  have hd₀ : 0 < d := by omega
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd₀
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 0 < k := by dsimp only [k]; omega
  have hl : 0 < l := by dsimp only [l]; omega
  have hkR : (k : ℝ) = 2 * (d : ℝ) - 2 := by
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  have hlR : (l : ℝ) = 4 * (d : ℝ) - 3 := by
    dsimp only [l]
    rw [Nat.cast_sub (by omega : 3 ≤ 4 * d)]
    push_cast
    ring
  have hs : 0 < s := by dsimp only [s]; apply one_div_pos.mpr; linarith
  have hr : 0 < r := by dsimp only [r]; positivity
  have hsr : s = r * 1 / (r + 1) := by
    rw [show r * 1 / (r + 1) = 1 / ((k : ℝ) + 1) from reciprocal_add_one (by positivity)]
    dsimp only [s]
    rw [hkR]
    congr 1
    ring
  have hsl : s ≤ 2 * (1 / (l : ℝ)) := by
    dsimp only [s]
    rw [hlR, mul_one_div]
    exact (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
  obtain ⟨K, c, hK, hc, hrare⟩ := exists_measure_translatedCubeLocalizationAgreement_compl_le hd hp
  obtain ⟨C₁, hC₁, hG⟩ := exists_osBound_partitionSizeSum_finset_average hd hp hl
  obtain ⟨C₂, hC₂, hM⟩ := exists_osBound_partitionSizeSum_finset_average hd hp hk
  obtain ⟨C₃, hC₃, hsplit⟩ := exists_osBound_of_rare_event_split μ hs hr hsr.le
    (Real.sqrt_nonneg C₁) hC₂.le
    (show 0 ≤ A by dsimp only [A]; positivity) (show 0 ≤ B by dsimp only [B]; positivity) hc
  let C := max K ((d : ℝ) * C₃)
  refine ⟨C, hK.trans_le (le_max_left _ _), ?_⟩
  intro m n z hn hz hscale q
  let S := (translatedCube m z).vertices
  let D := ((translatedCube m z).triadicTrim n).vertices
  let E := (localizationAgreementOn S D n)ᶜ
  let a := √(((1 : ℝ) / 3) ^ (m - n))
  let b := ((1 : ℝ) / 3) ^ n
  let H := ∑ i, |q i|
  let Q := ∑ i, q i ^ 2
  let G (ω : Configuration d) := √(partitionSizeSum ω S l / S.card)
  let M (ω : Configuration d) := partitionSizeSum ω S k / S.card
  let X (ω : Configuration d) := translatedCubeMuEnergyDiscrepancy ω z hd₀ hn hz q
  have hb : 0 < b := by dsimp only [b]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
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
  have hG' : OsBound μ s (√C₁) G := LatticeProb.OsBound.of_exponent_le hsl
    (osBound_sqrt_of_nonneg_scale hC₁.le (hG S hS))
  have hM' : OsBound μ r C₂ M := hM S hS
  have hgood : ∀ᵐ ω ∂μ, ω ∉ E → X ω ≤ H ^ 2 * (A * a * G ω) := by
    filter_upwards with ω hω
    have hw : ω ∈ localizationAgreementOn S D n := not_not.mp hω
    refine (translatedCubeMuEnergyDiscrepancy_le_of_agreement hd₀ hn hz hw.1 hw.2.1 hw.2.2 q).trans_eq ?_
    dsimp only [H, A, a, G, l, S]
    ring
  have hbad : ∀ᵐ ω ∂μ, ω ∈ E → X ω ≤ H ^ 2 * (B * M ω) := by
    filter_upwards [ae_partitionEvent hd hp] with ω hP _
    refine (translatedCubeMuEnergyDiscrepancy_le_partitionSizeSum hd₀ hn hz hP q).trans_eq ?_
    dsimp only [H, B, M, k, S]
    ring
  have hX := hsplit ha hb (sq_nonneg H) (fun _ => Real.sqrt_nonneg _)
    (fun ω => div_nonneg (partitionSizeSum_nonneg _ _) hV.le) hG' hM' hrare' hgood hbad
  refine Rigidity.Proofs.Cluster.OsBound.mono_ae ?_ (Filter.Eventually.of_forall fun _ => le_rfl) hX
  change C₃ * H ^ 2 * (a + b) ≤ C * Q * (a + b)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg ha hb.le)
  calc
    _ ≤ C₃ * ((d : ℝ) * Q) := mul_le_mul_of_nonneg_left (sum_abs_slope_sq_le q) hC₃.le
    _ = ((d : ℝ) * C₃) * Q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hQ

end Rigidity.Percolation
