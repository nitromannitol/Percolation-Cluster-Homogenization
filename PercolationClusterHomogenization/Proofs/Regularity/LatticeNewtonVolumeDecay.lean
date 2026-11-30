import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonBallExcess
import PercolationClusterHomogenization.Proofs.Regularity.MesoscopicContinuum
import PercolationClusterHomogenization.Proofs.Regularity.ContinuumBallExcess

/-!
# Normalized excess decay on balls of the fully open lattice
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation

variable {d : ℕ}

/-- The clustered lattice polynomial space agrees with the original space on the fully open
component. -/
theorem clusterLatticeNewtonHarmonicPoly_latticeComponent [NeZero d] (k : ℕ) :
    clusterLatticeNewtonHarmonicPoly (latticeComponent d) k = latticeNewtonHarmonicPoly d k := by
  ext w
  exact mem_clusterLatticeNewtonHarmonicPoly_iff (latticeComponent d) k w

private theorem volumeExcess_le_countExcess [NeZero d] (P : AddSubgroup (latticeComponent d → ℝ))
    {r : ℝ} (hr : 1 ≤ r) (u : latticeComponent d → ℝ) :
    (⨅ w : P, clusterBallVolumeL2 (latticeComponent d) r (u - w)) ≤
      (5 : ℝ) ^ d * ballExcess (componentBallSeminorm (latticeComponent d) 0) P r u := by
  rw [ballExcess, Real.mul_iInf_of_nonneg (by positivity)]
  apply le_ciInf
  intro w
  exact (iInf_le_of_le (fun _ : P => Real.sqrt_nonneg _) w).trans
    (clusterBallVolumeL2_le_five_pow _ hr _)

private theorem countExcess_le_volumeExcess [NeZero d] (P : AddSubgroup (latticeComponent d → ℝ))
    {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hCard : κ * r ^ d ≤ (componentEuclideanBall (latticeComponent d) 0 r).card)
    (u : latticeComponent d → ℝ) :
    ballExcess (componentBallSeminorm (latticeComponent d) 0) P r u ≤
      √(1 / κ) * ⨅ w : P, clusterBallVolumeL2 (latticeComponent d) r (u - w) := by
  rw [Real.mul_iInf_of_nonneg (Real.sqrt_nonneg _)]
  apply le_ciInf
  intro w
  exact (ballExcess_le (componentBallSeminorm (latticeComponent d) 0) P
    (s := r) (u := u) w.property).trans
    (componentBallL2_le_of_card_pow _ hr hκ hCard _)

/-- The lattice Newton excess decays in the ambient-volume normalization. A margin in the
hypothesis allows the Laplacian equation to be imposed only at graph-interior points of the
original large ball. -/
theorem exists_latticeNewtonVolumeExcessDecay [NeZero d] (k : ℕ)
    {X₀ κ : ℝ} (hX₀ : 1 ≤ X₀) (hκ : 0 < κ)
    (hCard : ∀ r : ℝ, X₀ ≤ r → κ * r ^ d ≤ (componentEuclideanBall (latticeComponent d) 0 r).card) :
    ∃ X K : ℝ, X₀ ≤ X ∧ 0 < K ∧ ∀ R : ℝ, 2 * X ≤ R →
      ∀ u : latticeComponent d → ℝ, u ∈ latticeHarmonicClass 0 (R / 2) →
      let E (t : ℝ) := ⨅ w : latticeNewtonHarmonicPoly d k,
        clusterBallVolumeL2 (latticeComponent d) t (u - w)
      ∀ r : ℝ, X ≤ r → r ≤ R / 2 → E r ≤ K * (r / R) ^ (k + 1) * E R := by
  obtain ⟨Z, C, _, hC, hDecay⟩ := exists_harmonicRegularity_latticeNewtonHarmonicPoly (d := d) k
  let X := max X₀ Z
  let D := √(1 / κ)
  have hD : 0 < D := Real.sqrt_pos.2 (one_div_pos.2 hκ)
  let γ : ℝ := (d : ℝ) / 2
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  let K₁ := (5 : ℝ) ^ d * C * D * (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ γ
  let K₂ := (4 : ℝ) ^ γ * (4 : ℝ) ^ (k + 1)
  let K := max K₁ K₂
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  refine ⟨X, K, le_max_left _ _, hK₁.trans_le (le_max_left _ _), ?_⟩
  intro R hR u hu
  dsimp only
  intro r hr hrR
  let L := latticeComponent d
  let P := latticeNewtonHarmonicPoly d k
  let E (t : ℝ) := ⨅ w : P, clusterBallVolumeL2 L t (u - w)
  let e (t : ℝ) := ballExcess (componentBallSeminorm L 0) P t u
  change E r ≤ K * (r / R) ^ (k + 1) * E R
  have hr₁ := hX₀.trans ((le_max_left X₀ Z).trans hr)
  have hr₀ := one_pos.trans_le hr₁
  have hR₀ : 0 < R := by linarith
  have hER : 0 ≤ E R := le_ciInf fun _ => Real.sqrt_nonneg _
  have hMono (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      E s ≤ (t / s) ^ γ * E t := by
    have h := iInf_clusterBallVolumeL2_le_of_leD L hs hst u (fun w : P => w.val)
    rw [zero_add, ← rpow_half_eq_sqrt (div_nonneg (hs.le.trans hst) hs.le)] at h
    exact h
  by_cases hr₄ : r ≤ R / 4
  · let S := R / 2
    have hXS : X ≤ S := by dsimp [S]; linarith
    have hS₀ := hr₀.trans_le hrR
    have hDecay' : e r ≤ C * (r / S) ^ (k + 1) * e S :=
      hDecay S S le_rfl u hu r ((le_max_right _ _).trans hr) (by dsimp [S]; linarith)
    have hE := countExcess_le_volumeExcess P hS₀ hκ (hCard S ((le_max_left _ _).trans hXS)) u
    have hRdiv : R / S = 2 := by dsimp [S]; field_simp
    have hMul : r / S = 2 * (r / R) := by dsimp [S]; ring
    have hMono' := hMono S R hS₀ (by dsimp [S]; linarith)
    rw [hRdiv] at hMono'
    calc
      E r ≤ (5 : ℝ) ^ d * e r := volumeExcess_le_countExcess P hr₁ u
      _ ≤ (5 : ℝ) ^ d * (C * (r / S) ^ (k + 1) * e S) :=
        mul_le_mul_of_nonneg_left hDecay' (by positivity)
      _ ≤ (5 : ℝ) ^ d * (C * (r / S) ^ (k + 1) * (D * (2 : ℝ) ^ γ * E R)) := by
        have hTerm : e S ≤ D * (2 : ℝ) ^ γ * E R := by
          exact (hE.trans (mul_le_mul_of_nonneg_left hMono' hD.le)).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTerm (by positivity)) (by positivity)
      _ = K₁ * (r / R) ^ (k + 1) * E R := by dsimp only [K₁]; rw [hMul, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hER
  · have hratio : R / r ≤ 4 := (div_le_iff₀ hr₀).2 (by linarith)
    have hfour : (1 : ℝ) ≤ 4 * (r / R) := by
      rw [← mul_div_assoc, one_le_div hR₀]
      linarith
    have hpow : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) * (r / R) ^ (k + 1) := by
      rw [← mul_pow, ← one_pow (k + 1)]
      exact pow_le_pow_left₀ zero_le_one hfour _
    calc
      E r ≤ (R / r) ^ γ * E R := hMono r R hr₀ (by linarith)
      _ ≤ (4 : ℝ) ^ γ * E R :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hratio hγ) hER
      _ ≤ K₂ * (r / R) ^ (k + 1) * E R := by
        have h := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) γ)
        simpa only [K₂, mul_one, mul_assoc] using mul_le_mul_of_nonneg_right h hER
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hER

end Rigidity.Proofs.Regularity
