import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZero

/-!
# Order-zero bounds for coarsening

Order-zero cluster excess decay controls the oscillation, harmonic distance,
and cluster error of the coarsened function.
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- Harmonic approximation with a prescribed power in the
cluster-to-coarsening discrepancy. -/
def CubeHarmonicApproximationAtPower [NeZero d] (C : OpenComponent ω)
    (A α K X β : ℝ) : Prop :=
  ∀ R : ℝ, A * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
    HarmonicApproximation (componentBallSeminorm (latticeComponent d) 0)
        (latticeHarmonicClass 0) (clusterConstants (latticeComponent d)) A α X R
        (K / R * ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a))
        (fun x => partitionCoarse C u x.val) ∧
      (∀ r : ℝ, X ≤ r → r ≤ R / A →
        clusterBallVolumeL2 C r (u - fun x => partitionCoarse C u x.val) ≤
          K / r ^ β * ⨅ a : ℝ, clusterBallVolumeL2 C (A * r) (u - fun _ => a)) ∧
      ∀ r : ℝ, X ≤ r → r ≤ R / A → ∀ a : ℝ,
        componentBallL2 (latticeComponent d) 0 r (fun x => partitionCoarse C u x.val - a) ≤
          K * clusterBallVolumeL2 C (A * r) (u - fun _ => a)

/-- The original coarsening estimate has power one. -/
theorem CubeHarmonicApproximationAt.power_one [NeZero d] {C : OpenComponent ω}
    {A α K X : ℝ} (h : CubeHarmonicApproximationAt C A α K X) :
    CubeHarmonicApproximationAtPower C A α K X 1 := by
  simpa only [CubeHarmonicApproximationAtPower, CubeHarmonicApproximationAt, Real.rpow_one] using h

/-- Order-zero decay controls both errors in the comparison with the coarsened function. -/
theorem coarsening_le_of_orderZeroDecay_of_power [NeZero d] (C : OpenComponent ω)
    {A α K X K₀ R β : ℝ} (hA : 2 ≤ A) (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hR : 2 * A ^ 2 * X ≤ R) (hap : CubeHarmonicApproximationAtPower C A α K X β)
    (u : C → ℝ) (hu : IsHarmonicInBall C R u)
    (hdecay : ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
      (⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)) ≤
        K₀ * (r / R) * ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)) :
    let U : latticeComponent d → ℝ := fun x => partitionCoarse C u x.val
    let N := componentBallSeminorm (latticeComponent d) 0
    let P := clusterConstants (latticeComponent d)
    let G := (⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)) / R
    let T := R / (2 * A)
    (∀ s : ℝ, X ≤ s → s ≤ T → ballExcess N P s U ≤ K * K₀ * A * s * G) ∧
      (∀ s : ℝ, X ≤ s → s ≤ T →
        clusterBallVolumeL2 C s (u - fun x => partitionCoarse C u x.val) ≤ K * K₀ * A * G * s ^ (1 - β)) ∧
      (∀ s : ℝ, X ≤ s → s ≤ T / A →
        ballDist N (latticeHarmonicClass 0 s) s U ≤ s ^ (1 - α) * (K * K₀ * (A + 1) * G)) := by
  dsimp only
  let U : latticeComponent d → ℝ := fun x => partitionCoarse C u x.val
  let N := componentBallSeminorm (latticeComponent d) 0
  let P := clusterConstants (latticeComponent d)
  let D (r : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)
  let G := D R / R
  let T := R / (2 * A)
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hR0 : 0 < R := (show 0 < 2 * A ^ 2 * X by positivity).trans_le hR
  have hD (r : ℝ) : 0 ≤ D r := le_ciInf fun _ => Real.sqrt_nonneg _
  have hG : 0 ≤ G := div_nonneg (hD R) hR0.le
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hT : A * X ≤ T := by
    dsimp only [T]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)]
    nlinarith only [hR]
  have hXT : X ≤ T := (le_mul_of_one_le_left (by linarith : 0 ≤ X) hA1).trans hT
  have hT2 : T ≤ R / 2 := div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith)
  have hTR : T ≤ R := hT2.trans (by linarith)
  have hT_A : T ≤ R / A :=
    div_le_div_of_nonneg_left hR0.le hA0 (by linarith)
  obtain ⟨_, hclose, hosc⟩ := hap R (hT.trans hTR) u hu
  have hDsmall (s : ℝ) (hs : X ≤ s) (hsT : s ≤ T) : D (A * s) ≤ K₀ * A * s * G := by
    have hsA : X ≤ A * s := hs.trans (le_mul_of_one_le_left (by linarith) hA1)
    have hAs : A * s ≤ R / 2 := by
      have he : A * T = R / 2 := by dsimp only [T]; field_simp
      exact (mul_le_mul_of_nonneg_left hsT hA0.le).trans_eq he
    calc
      _ ≤ K₀ * (A * s / R) * D R := hdecay (A * s) hsA hAs
      _ = _ := by dsimp only [G]; ring
  have hU (s : ℝ) (hs : X ≤ s) (hsT : s ≤ T) :
      ballExcess N P s U ≤ K * K₀ * A * s * G := by
    have h₁ : ballExcess N P s U ≤ K * D (A * s) := by
      rw [show K * D (A * s) = ⨅ a : ℝ,
        K * clusterBallVolumeL2 C (A * s) (u - fun _ => a) from Real.mul_iInf_of_nonneg hK _]
      apply le_ciInf
      intro a
      have ha : (fun _ : latticeComponent d => a) ∈ P := ⟨a, fun _ => rfl⟩
      exact (ballExcess_le N P (s := s) (u := U) ha).trans (hosc s hs (hsT.trans hT_A) a)
    calc
      _ ≤ K * D (A * s) := h₁
      _ ≤ K * (K₀ * A * s * G) := mul_le_mul_of_nonneg_left (hDsmall s hs hsT) hK
      _ = _ := by ring
  change (∀ s : ℝ, X ≤ s → s ≤ T → ballExcess N P s U ≤ K * K₀ * A * s * G) ∧ _
  refine ⟨hU, ?_, ?_⟩
  · intro s hs hsT
    have hs0 : 0 < s := by linarith
    calc
      _ ≤ K / s ^ β * D (A * s) := hclose s hs (hsT.trans hT_A)
      _ ≤ K / s ^ β * (K₀ * A * s * G) :=
        mul_le_mul_of_nonneg_left (hDsmall s hs hsT) (by positivity)
      _ = _ := by
        rw [Real.rpow_sub hs0, Real.rpow_one]
        ring
  · intro s hs hsT
    have hs1 : 1 ≤ s := hX.trans hs
    have hs0 : 0 < s := zero_lt_one.trans_le hs1
    obtain ⟨happ, -, -⟩ := hap T hT u (hu.of_le hTR)
    have hDist := happ s hs hsT
    have hSup : (⨆ q : Set.Icc (A * s) T, ballExcess N P q U / q) ≤ K * K₀ * A * G := by
      have hsA : A * s ≤ T := by
        rw [mul_comm A s]
        exact (le_div_iff₀ hA0).mp hsT
      haveI : Nonempty (Set.Icc (A * s) T) := ⟨⟨T, hsA, le_rfl⟩⟩
      apply ciSup_le
      intro q
      have hqs : s ≤ (q : ℝ) := (le_mul_of_one_le_left hs0.le hA1).trans q.2.1
      have hq0 : 0 < (q : ℝ) := hs0.trans_le hqs
      rw [div_le_iff₀ hq0]
      calc
        _ ≤ K * K₀ * A * (q : ℝ) * G := hU q (hs.trans hqs) q.2.2
        _ = _ := by ring
    have hE : K / T * D T ≤ K * K₀ * G := by
      calc
        _ ≤ K / T * (K₀ * (T / R) * D R) :=
          mul_le_mul_of_nonneg_left (hdecay T hXT hT2) (by positivity)
        _ = _ := by dsimp only [G]; field_simp
    have hEs : K / T * D T / s ≤ K * K₀ * G :=
      (div_le_self (mul_nonneg (div_nonneg hK hT0.le) (hD T)) hs1).trans hE
    calc
      _ ≤ s ^ (1 - α) * ((⨆ q : Set.Icc (A * s) T, ballExcess N P q U / q) +
          K / T * D T / s) := hDist
      _ ≤ s ^ (1 - α) * (K * K₀ * A * G + K * K₀ * G) :=
        mul_le_mul_of_nonneg_left (add_le_add hSup hEs) (by positivity)
      _ = _ := by ring

/-- Order-zero decay controls both errors in the comparison with the coarsened function. -/
theorem coarsening_le_of_orderZeroDecay [NeZero d] (C : OpenComponent ω)
    {A α K X K₀ R : ℝ} (hA : 2 ≤ A) (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hR : 2 * A ^ 2 * X ≤ R) (hap : CubeHarmonicApproximationAt C A α K X)
    (u : C → ℝ) (hu : IsHarmonicInBall C R u)
    (hdecay : ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
      (⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)) ≤
        K₀ * (r / R) * ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)) :
    let U : latticeComponent d → ℝ := fun x => partitionCoarse C u x.val
    let N := componentBallSeminorm (latticeComponent d) 0
    let P := clusterConstants (latticeComponent d)
    let G := (⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)) / R
    let T := R / (2 * A)
    (∀ s : ℝ, X ≤ s → s ≤ T → ballExcess N P s U ≤ K * K₀ * A * s * G) ∧
      (∀ s : ℝ, X ≤ s → s ≤ T →
        clusterBallVolumeL2 C s (u - fun x => partitionCoarse C u x.val) ≤ K * K₀ * A * G) ∧
      (∀ s : ℝ, X ≤ s → s ≤ T / A →
        ballDist N (latticeHarmonicClass 0 s) s U ≤ s ^ (1 - α) * (K * K₀ * (A + 1) * G)) := by
  simpa only [sub_self, Real.rpow_zero, mul_one] using
    coarsening_le_of_orderZeroDecay_of_power C hA hK hX hR hap.power_one u hu hdecay

end Rigidity.Proofs.Regularity
