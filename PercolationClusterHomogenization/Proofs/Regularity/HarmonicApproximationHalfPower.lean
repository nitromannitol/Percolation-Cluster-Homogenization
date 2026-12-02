import PercolationClusterHomogenization.Proofs.Regularity.HalfPowerRadiusRecursion
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroInput

/-!
# Harmonic approximation with an inverse-square-root coarsening error
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ} {ω : Configuration d}

/-- The lattice approximation and coarse norm bounds together with a
coarsening discrepancy that decays as the inverse square root of the radius. -/
def CubeHarmonicApproximationAtHalfPower [NeZero d] (C : OpenComponent ω)
    (A α K X : ℝ) : Prop :=
  ∀ R : ℝ, A * X ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
    HarmonicApproximation (componentBallSeminorm (latticeComponent d) 0)
        (latticeHarmonicClass 0) (clusterConstants (latticeComponent d)) A α X R
        (K / R * ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a))
        (fun x => partitionCoarse C u x.val) ∧
      (∀ r : ℝ, X ≤ r → r ≤ R / A →
        clusterBallVolumeL2 C r (u - fun x => partitionCoarse C u x.val) ≤
          K / √r * ⨅ a : ℝ, clusterBallVolumeL2 C (A * r) (u - fun _ => a)) ∧
      ∀ r : ℝ, X ≤ r → r ≤ R / A → ∀ a : ℝ,
        componentBallL2 (latticeComponent d) 0 r (fun x => partitionCoarse C u x.val - a) ≤
          K * clusterBallVolumeL2 C (A * r) (u - fun _ => a)

/-- An inverse-radius bound also gives the inverse-square-root bound above radius one. -/
theorem CubeHarmonicApproximationAt.halfPower [NeZero d]
    {C : OpenComponent ω} {A α K X : ℝ} (h : CubeHarmonicApproximationAt C A α K X)
    (hK : 0 ≤ K) (hX : 1 ≤ X) : CubeHarmonicApproximationAtHalfPower C A α K X := by
  intro R hR u hu
  obtain ⟨ha, hc, hb⟩ := h R hR u hu
  refine ⟨ha, ?_, hb⟩
  intro r hr hrR
  have hr₁ := hX.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hs : √r ≤ r := (Real.sqrt_le_left hr₀.le).2
    (by nlinarith only [hr₁, sq_nonneg (r - 1)])
  have hcoef := div_le_div_of_nonneg_left hK (Real.sqrt_pos.2 hr₀) hs
  exact (hc r hr hrR).trans
    (mul_le_mul_of_nonneg_right hcoef (le_ciInf fun _ => Real.sqrt_nonneg _))


/-- The order-zero conclusion for a half-power coarsening step. -/
theorem cubeOrderZero_halfPower_conclusion [NeZero d] (C : OpenComponent ω) (u : C → ℝ)
    {A K κ C₀ b k₁ k₂ X₁ M₀ R c F G : ℝ} (hA1 : 1 ≤ A) (hK : 0 ≤ K) (hκ : 0 < κ) (hb0 : 0 < b)
    (hC₀ : 0 < C₀) (hF : F = 5 ^ d) (hG1 : 1 ≤ G)
    (hk₁ : k₁ = K * A * (2 * (F * C₀ * A * b) + 4 * A ^ 2 * (G * F)) + F * C₀ * A * b)
    (hk₂ : k₂ = 2 * A ^ 2 * (G * F + F * (C₀ * b / 2 + K * G * F))) (hX₁1 : 1 ≤ X₁)
    (hMX₁ : M₀ ≤ X₁) (hR0 : 0 < R) (hN0 : 0 ≤ componentBallL2 C 0 R u)
    (hV0 : 0 ≤ clusterBallVolumeL2 C R u)
    (hVN : clusterBallVolumeL2 C R u ≤ F * componentBallL2 C 0 R u)
    (hGt : ∀ t : ℝ, R / (2 * A ^ 2) < t → t ≤ R →
      clusterBallVolumeL2 C t u ≤ G * clusterBallVolumeL2 C R u)
    (hcstep : ∀ t : ℝ, X₁ ≤ t → t ≤ R / (2 * A) →
      clusterBallVolumeL2 C t (u - fun _ => c) ≤
        F * C₀ * A * b * componentBallL2 C 0 R u * (t / R) +
          K / √t * ⨅ a : ℝ, clusterBallVolumeL2 C (A * t) (u - fun _ => a))
    (hΓ : ∀ s : ℝ, X₁ ≤ s → s ≤ R / (2 * A) →
      (⨅ a : ℝ, clusterBallVolumeL2 C s (u - fun _ => a)) ≤
        s / R * (2 * (F * C₀ * A * b * componentBallL2 C 0 R u) +
          4 * A ^ 2 * (G * clusterBallVolumeL2 C R u)))
    (hcabs : |c| ≤ C₀ * b * componentBallL2 C 0 R u / 2 + K * G * clusterBallVolumeL2 C R u)
    (hdens : ∀ s : ℝ, M₀ ≤ s → κ * s ^ d ≤ (componentEuclideanBall C 0 s).card)
    {r : ℝ} (hr : A ^ 2 * X₁ ≤ r) (hrR : r ≤ R / 2) :
    componentBallL2 C 0 r (u - fun _ => c) ≤
      Real.sqrt (1 / κ) * (k₁ + k₂) * (r / R) * componentBallL2 C 0 R u := by
  have hA0 : 0 < A := by linarith
  have hX₁0 : 0 < X₁ := by linarith
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have hA2X₁ : X₁ ≤ A ^ 2 * X₁ := le_mul_of_one_le_left hX₁0.le hA2
  have hF1 : 1 ≤ F := by rw [hF]; exact one_le_pow₀ (by norm_num)
  have hG0 : 0 ≤ G := by linarith
  have hk₁0 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have hr1 : 1 ≤ r := hX₁1.trans (hA2X₁.trans hr)
  have hr0 : 0 < r := by linarith
  have hMr : M₀ ≤ r := hMX₁.trans (hA2X₁.trans hr)
  have hdensr := componentBallL2_le_of_card_pow C hr0 hκ (hdens r hMr) (u - fun _ => c)
  set N := componentBallL2 C 0 R u with hNdef
  set V := clusterBallVolumeL2 C R u with hVdef
  have hmain : clusterBallVolumeL2 C r (u - fun _ => c) ≤ (k₁ + k₂) * (r / R) * N := by
    have e2 : (k₁ + k₂) * (r / R) * N = k₁ * (r / R) * N + k₂ * (r / R) * N := by ring
    have h5 : 0 ≤ k₂ * (r / R) * N := by positivity
    have h6 : 0 ≤ k₁ * (r / R) * N := by positivity
    rcases le_or_gt r (R / (2 * A ^ 2)) with hsmall | hlarge
    · have hAA : 2 * A ≤ 2 * A ^ 2 := by nlinarith
      have hrA : r ≤ R / (2 * A) :=
        hsmall.trans (div_le_div_of_nonneg_left hR0.le (by positivity) hAA)
      have hXr : X₁ ≤ r := hA2X₁.trans hr
      have h1 := hcstep r hXr hrA
      have hAr1 : X₁ ≤ A * r := hXr.trans (le_mul_of_one_le_left hr0.le hA1)
      have hAr2 : A * r ≤ R / (2 * A) := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hsmall
        have : A * r * (2 * A) = r * (2 * A ^ 2) := by ring
        linarith
      have h2 := hΓ (A * r) hAr1 hAr2
      have h3 := small_radius_sqrt_bound hK hA0 hr1 hR0 (by positivity) (by positivity)
        (h1.trans (le_of_eq (add_comm _ _))) h2
      have h4 : r / R * (K * A * (2 * (F * C₀ * A * b * N) + 4 * A ^ 2 * (G * V)) +
          F * C₀ * A * b * N) ≤
          r / R * (K * A * (2 * (F * C₀ * A * b * N) + 4 * A ^ 2 * (G * (F * N))) +
            F * C₀ * A * b * N) := by
        gcongr
      have e : r / R * (K * A * (2 * (F * C₀ * A * b * N) + 4 * A ^ 2 * (G * (F * N))) +
          F * C₀ * A * b * N) = k₁ * (r / R) * N := by rw [hk₁]; ring
      linarith
    · have hsplit : (u - fun _ => c) = u + fun _ => -c := by funext x; simp [sub_eq_add_neg]
      rw [hsplit]
      refine (clusterBallVolumeL2_triangle C hr0.le _ _).trans ?_
      have h1 := hGt r hlarge (by linarith)
      have h2 := clusterBallVolumeL2_le_five_pow_lattice C hr1 (fun _ => -c)
      rw [componentBallL2_latticeComponent_const hr0, abs_neg, ← hF] at h2
      have hrR' : 1 ≤ 2 * A ^ 2 * (r / R) := by
        rw [div_lt_iff₀ (by positivity)] at hlarge
        rw [mul_div_assoc', le_div_iff₀ hR0]
        linarith
      have hW0 : 0 ≤ G * V + F * (C₀ * b * N / 2 + K * G * V) := by positivity
      have h4 := mul_le_mul_of_nonneg_right hrR' hW0
      have h5' : 2 * A ^ 2 * (r / R) * (G * V + F * (C₀ * b * N / 2 + K * G * V)) ≤
          2 * A ^ 2 * (r / R) * (G * (F * N) + F * (C₀ * b * N / 2 + K * G * (F * N))) := by
        gcongr
      have e : 2 * A ^ 2 * (r / R) * (G * (F * N) +
          F * (C₀ * b * N / 2 + K * G * (F * N))) = k₂ * (r / R) * N := by rw [hk₂]; ring
      have h7 : clusterBallVolumeL2 C r u + clusterBallVolumeL2 C r (fun _ => -c) ≤
          G * V + F * (C₀ * b * N / 2 + K * G * V) := by
        have := mul_le_mul_of_nonneg_left hcabs (by linarith : (0 : ℝ) ≤ F)
        linarith
      linarith
  calc componentBallL2 C 0 r (u - fun _ => c)
      ≤ Real.sqrt (1 / κ) * clusterBallVolumeL2 C r (u - fun _ => c) := hdensr
    _ ≤ Real.sqrt (1 / κ) * ((k₁ + k₂) * (r / R) * N) :=
        mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 / κ) * (k₁ + k₂) * (r / R) * N := by ring


set_option maxHeartbeats 400000 in
/-- Half-power harmonic approximation implies order-zero decay on a cluster, with constants
depending only on `d, A, α, K, κ`. -/
theorem exists_cubeOrderZeroDecay_halfPower [NeZero d] {A α K κ : ℝ} (hA : 2 ≤ A) (hα : 0 < α)
    (hK : 0 ≤ K) (hκ : 0 < κ) :
    ∃ c₁ K' : ℝ, 1 ≤ c₁ ∧ 0 < K' ∧ ∀ {ω : Configuration d} (C : OpenComponent ω) (X M₀ : ℝ),
      1 ≤ X → CubeHarmonicApproximationAtHalfPower C A α K X →
      (∀ s : ℝ, M₀ ≤ s → κ * s ^ d ≤ (componentEuclideanBall C 0 s).card) →
      ∀ R : ℝ, 2 * (A ^ 2 * max (max X M₀) c₁) ≤ R → ∀ u : C → ℝ, IsHarmonicInBall C R u →
        ∃ c : ℝ, ∀ r : ℝ, A ^ 2 * max (max X M₀) c₁ ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (u - fun _ => c) ≤ K' * (r / R) * componentBallL2 C 0 R u := by
  classical
  obtain ⟨C₀, hC₀, hcamp⟩ := armstrongDario_orderZero_origin_latticeHarmonic d hA hα
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      c₁ = max C₀ (max (latticeHRScale d) (max (24 * Real.sqrt d) (max 1 ((2 * K * A) ^ 2)))) :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 5 ^ d := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.sqrt ((2 * A ^ 2) ^ d) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = F * K * (1 + G) + 1 := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ,
      k₁ = K * A * (2 * (F * C₀ * A * b) + 4 * A ^ 2 * (G * F)) + F * C₀ * A * b := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℝ, k₂ = 2 * A ^ 2 * (G * F + F * (C₀ * b / 2 + K * G * F)) :=
    ⟨_, rfl⟩
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hAsq : A ≤ A ^ 2 := by nlinarith
  have hA2gt : A < 2 * A ^ 2 := by nlinarith
  have hA2two : 2 < 2 * A ^ 2 := by nlinarith
  have hAA2 : 2 * A ≤ 2 * A ^ 2 := by linarith
  have hF1 : 1 ≤ F := by rw [hF]; exact one_le_pow₀ (by norm_num)
  have hG1 : 1 ≤ G := by
    rw [hG, Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact one_le_pow₀ (by linarith)
  have hG0 : 0 ≤ G := by linarith
  have hb1 : 1 ≤ b := by
    have : 0 ≤ F * K * (1 + G) := by positivity
    rw [hb]; linarith
  have hb0 : 0 < b := by linarith
  have hk₁0 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk₂pos : 0 < k₂ := by rw [hk₂]; positivity
  have hc₁1 : 1 ≤ c₁ := by rw [hc₁]; simp
  have hc₁C₀ : C₀ ≤ c₁ := by rw [hc₁]; simp
  have hc₁HR : latticeHRScale d ≤ c₁ := by rw [hc₁]; simp
  have hc₁24 : 24 * Real.sqrt d ≤ c₁ := by rw [hc₁]; simp
  have hc₁KA : (2 * K * A) ^ 2 ≤ c₁ := by rw [hc₁]; simp
  refine ⟨c₁, Real.sqrt (1 / κ) * (k₁ + k₂), hc₁1, by positivity, ?_⟩
  intro ω C X M₀ hX1 hHA hdens R hR u hu
  obtain ⟨X₁, hX₁def⟩ : ∃ X₁ : ℝ, X₁ = max (max X M₀) c₁ := ⟨_, rfl⟩
  rw [← hX₁def] at hR ⊢
  have hXX₁ : X ≤ X₁ := by rw [hX₁def]; simp
  have hMX₁ : M₀ ≤ X₁ := by rw [hX₁def]; simp
  have hcX₁ : c₁ ≤ X₁ := by rw [hX₁def]; exact le_max_right _ _
  have hC₀X₁ : C₀ ≤ X₁ := hc₁C₀.trans hcX₁
  have hHRX₁ : latticeHRScale d ≤ X₁ := hc₁HR.trans hcX₁
  have h24X₁ : 24 * Real.sqrt d ≤ X₁ := hc₁24.trans hcX₁
  have hX₁1 : 1 ≤ X₁ := hc₁1.trans hcX₁
  have hKAX₁ : (2 * K * A) ^ 2 ≤ X₁ := hc₁KA.trans hcX₁
  have hX₁0 : 0 < X₁ := by linarith
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have hA2X₁ : X₁ ≤ A ^ 2 * X₁ := le_mul_of_one_le_left hX₁0.le hA2
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  by_cases hN : componentBallL2 C 0 R u = 0
  · refine ⟨0, fun r hr hrR => ?_⟩
    have hz := (componentBallL2_eq_zero_iff C 0 R u).1 hN
    have hr0 : componentBallL2 C 0 r (u - fun _ => (0 : ℝ)) = 0 := by
      rw [componentBallL2_eq_zero_iff]
      intro x hx
      have hxR : x ∈ componentEuclideanBall C 0 R :=
        componentEuclideanBall_mono C 0 (by linarith) hx
      simp [hz x hxR]
    rw [hr0, hN, mul_zero]
  have hNpos : 0 < componentBallL2 C 0 R u :=
    lt_of_le_of_ne (componentBallL2_nonneg _ _ _ _) (Ne.symm hN)
  have hV0 : 0 ≤ clusterBallVolumeL2 C R u := Real.sqrt_nonneg _
  have hVN : clusterBallVolumeL2 C R u ≤ F * componentBallL2 C 0 R u := by
    rw [hF]; exact clusterBallVolumeL2_le_five_pow C hR1 u
  have hB0 : 0 < b * componentBallL2 C 0 R u := mul_pos hb0 hNpos
  have hsub0 : ∀ g : C → ℝ, (g - fun _ => (0 : ℝ)) = g := fun g => by funext x; simp
  have hGt : ∀ t : ℝ, R / (2 * A ^ 2) < t → t ≤ R →
      clusterBallVolumeL2 C t u ≤ G * clusterBallVolumeL2 C R u := by
    intro t ht htR
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
    refine (clusterBallVolumeL2_le_sqrt_mul C ht0 htR u).trans
      (mul_le_mul_of_nonneg_right ?_ hV0)
    rw [hG]
    apply Real.sqrt_le_sqrt
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ ht0]
    rw [div_lt_iff₀ (by positivity)] at ht
    linarith
  have hR₂ : A * (R / A) = R := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hA0.ne', mul_one]
  have hR₂0 : 0 < R / A := by positivity
  have hR₂R : R / A ≤ R := div_le_self hR0.le hA1
  have hAX₁R₂ : A * X₁ ≤ R / A := by
    rw [le_div_iff₀ hA0]
    have : A * X₁ * A = A ^ 2 * X₁ := by ring
    rw [this]; linarith
  have hX₁R₂ : X₁ ≤ R / A := (le_mul_of_one_le_left hX₁0.le hA1).trans hAX₁R₂
  have hAXR₂ : A * X ≤ R / A := (mul_le_mul_of_nonneg_left hXX₁ hA0.le).trans hAX₁R₂
  have hAXR : A * X ≤ R := hAXR₂.trans hR₂R
  obtain ⟨happ₂, -, -⟩ := hHA (R / A) hAXR₂ u (hu.of_le hR₂R)
  obtain ⟨-, hii, hiii⟩ := hHA R hAXR u hu
  have happ₂' : HarmonicApproximation (componentBallSeminorm (latticeComponent d) 0)
      (latticeHarmonicClass 0) (clusterConstants (latticeComponent d)) A α X₁ (R / A)
      (K / (R / A) * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a))
      (fun x : latticeComponent d => partitionCoarse C u x.val) :=
    fun r hr hrR => happ₂ r (hXX₁.trans hr) hrR
  have hD0 : ballExcess (componentBallSeminorm (latticeComponent d) 0)
      (clusterConstants (latticeComponent d)) (R / A)
      (fun x : latticeComponent d => partitionCoarse C u x.val) ≤
        F * K * componentBallL2 C 0 R u := by
    have h1 := ballExcess_le_self (componentBallSeminorm (latticeComponent d) (0 : Vertex d))
      (clusterConstants (latticeComponent d)) (R / A)
      (fun x : latticeComponent d => partitionCoarse C u x.val)
    have h2 := hiii (R / A) (hXX₁.trans hX₁R₂) le_rfl 0
    rw [hR₂, hsub0] at h2
    simp only [sub_zero] at h2
    rw [componentBallSeminorm_apply] at h1
    have h3 := mul_le_mul_of_nonneg_left hVN hK
    linarith
  have hE₂0 : 0 ≤ K / (R / A) * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a) :=
    mul_nonneg (div_nonneg hK hR₂0.le) (clusterBallVolumeL2_iInf_nonneg C _ _)
  have hE₂ : R / A * (K / (R / A) * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a)) ≤
      F * K * G * componentBallL2 C 0 R u := by
    have h1 := clusterBallVolumeL2_iInf_le C (R / A) u 0
    rw [hsub0] at h1
    have hRA2 : R / (2 * A ^ 2) < R / A := by
      exact div_lt_div_of_pos_left hR0 hA0 hA2gt
    have h2 := hGt (R / A) hRA2 hR₂R
    have e : R / A * (K / (R / A) * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a)) =
        K * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a) := by
      rw [← mul_assoc, mul_div_assoc', mul_comm (R / A) K, mul_div_assoc,
        div_self hR₂0.ne', mul_one]
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hK
    have h4 := mul_le_mul_of_nonneg_left hVN (mul_nonneg hK hG0)
    calc K * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a)
        ≤ K * (G * clusterBallVolumeL2 C R u) := h3
      _ = K * G * clusterBallVolumeL2 C R u := by ring
      _ ≤ K * G * (F * componentBallL2 C 0 R u) := h4
      _ = F * K * G * componentBallL2 C 0 R u := by ring
  have hBsum : ballExcess (componentBallSeminorm (latticeComponent d) 0)
      (clusterConstants (latticeComponent d)) (R / A)
      (fun x : latticeComponent d => partitionCoarse C u x.val) +
      R / A * (K / (R / A) * ⨅ a : ℝ, clusterBallVolumeL2 C (R / A) (u - fun _ => a)) ≤
        b * componentBallL2 C 0 R u := by
    have hN0 := hNpos.le
    rw [hb]; linarith
  have hX₁R₂A : X₁ ≤ R / A / A := by rw [le_div_iff₀ hA0]; linarith
  obtain ⟨φ, ⟨c, hc⟩, hφ⟩ := hcamp 0 (R / A) X₁ _ _ hX₁1 (max_le hHRX₁ h24X₁) hX₁R₂A hE₂0
    happ₂' _ hB0 hBsum
  have hφeq : ((fun x : latticeComponent d => partitionCoarse C u x.val) - φ) =
      fun x => partitionCoarse C u x.val - c := by
    funext x; simp [hc x]
  have hφ' : ∀ t : ℝ, X₁ ≤ t → t ≤ R / (2 * A) →
      componentBallL2 (latticeComponent d) 0 t (fun x => partitionCoarse C u x.val - c) ≤
        C₀ * A * b * componentBallL2 C 0 R u * (t / R) := by
    intro t ht htR
    have h := hφ t (max_le ht (hC₀X₁.trans ht))
      (by linarith [show R / A / 2 = R / (2 * A) by ring])
    rw [hφeq] at h
    have e : t / (R / A) = A * (t / R) := by rw [div_div_eq_mul_div]; ring
    rw [e] at h
    linarith [h]
  have hcstep : ∀ t : ℝ, X₁ ≤ t → t ≤ R / (2 * A) →
      clusterBallVolumeL2 C t (u - fun _ => c) ≤
        F * C₀ * A * b * componentBallL2 C 0 R u * (t / R) +
          K / √t * ⨅ a : ℝ, clusterBallVolumeL2 C (A * t) (u - fun _ => a) := by
    intro t ht htR
    have ht1 : 1 ≤ t := hX₁1.trans ht
    have htA : t ≤ R / A := htR.trans (div_le_div_of_nonneg_left hR0.le hA0 (by linarith))
    have hsplit : (u - fun _ => c) =
        (u - fun x => partitionCoarse C u x.val) + fun x => partitionCoarse C u x.val - c := by
      funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    refine (clusterBallVolumeL2_triangle C (by linarith) _ _).trans ?_
    have h1 := hii t (hXX₁.trans ht) htA
    have h2 := clusterBallVolumeL2_le_five_pow_lattice C ht1 (fun y => partitionCoarse C u y - c)
    rw [← hF] at h2
    have h3 := mul_le_mul_of_nonneg_left (hφ' t ht htR) (by linarith : (0 : ℝ) ≤ F)
    linarith
  have hΓ : ∀ s : ℝ, X₁ ≤ s → s ≤ R / (2 * A) →
      (⨅ a : ℝ, clusterBallVolumeL2 C s (u - fun _ => a)) ≤
        s / R * (2 * (F * C₀ * A * b * componentBallL2 C 0 R u) +
          4 * A ^ 2 * (G * clusterBallVolumeL2 C R u)) := by
    intro s hs hsR
    refine le_of_geometric_sqrt_step_top
      (Γ := fun t => ⨅ a : ℝ, clusterBallVolumeL2 C t (u - fun _ => a))
      (by linarith) hK hX₁0 hKAX₁ (by positivity) (mul_nonneg hG0 hV0) hR0
      (fun t => clusterBallVolumeL2_iInf_nonneg C t u) ?_ ?_ hs hsR
    · intro t ht htR
      have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
      have h1 := clusterBallVolumeL2_iInf_le C t u 0
      rw [hsub0] at h1
      have hAA : R / (2 * A ^ 2) ≤ R / (2 * A) :=
        div_le_div_of_nonneg_left hR0.le (by positivity) hAA2
      have h2 := hGt t (lt_of_le_of_lt hAA ht) htR
      have hRt : 1 ≤ R / t := by rw [le_div_iff₀ ht0]; linarith
      have h3 : G * clusterBallVolumeL2 C R u ≤ R / t * (G * clusterBallVolumeL2 C R u) :=
        le_mul_of_one_le_left (mul_nonneg hG0 hV0) hRt
      exact h1.trans (h2.trans h3)
    · intro t ht htR
      exact (clusterBallVolumeL2_iInf_le C t u c).trans (hcstep t ht htR)
  have hr₀0 : 0 < R / (2 * A) := by positivity
  have hcabs : |c| ≤ C₀ * b * componentBallL2 C 0 R u / 2 +
      K * G * clusterBallVolumeL2 C R u := by
    have hr₀X : X₁ ≤ R / (2 * A) := by
      rw [le_div_iff₀ (by positivity)]
      have hAA : A ≤ A ^ 2 := hAsq
      have := mul_le_mul_of_nonneg_right hAA hX₁0.le
      linarith
    have hconst := componentBallL2_latticeComponent_const (d := d) hr₀0 c
    have htri : componentBallL2 (latticeComponent d) 0 (R / (2 * A)) (fun _ => c) ≤
        componentBallL2 (latticeComponent d) 0 (R / (2 * A))
            (fun x : latticeComponent d => partitionCoarse C u x.val) +
          componentBallL2 (latticeComponent d) 0 (R / (2 * A))
            (fun x => partitionCoarse C u x.val - c) := by
      have h := map_sub_le_add (componentBallSeminorm (latticeComponent d) 0 (R / (2 * A)))
        (fun x : latticeComponent d => partitionCoarse C u x.val)
        (fun x => partitionCoarse C u x.val - c)
      simp only [componentBallSeminorm_apply] at h
      have e : ((fun x : latticeComponent d => partitionCoarse C u x.val) -
          fun x => partitionCoarse C u x.val - c) = fun _ => c := by
        funext x; simp
      rwa [e] at h
    have h1 : componentBallL2 (latticeComponent d) 0 (R / (2 * A))
        (fun x : latticeComponent d => partitionCoarse C u x.val) ≤
          K * G * clusterBallVolumeL2 C R u := by
      have hr₀A : R / (2 * A) ≤ R / A := div_le_div_of_nonneg_left hR0.le hA0 (by linarith)
      have h := hiii (R / (2 * A)) (hXX₁.trans hr₀X) hr₀A 0
      rw [hsub0] at h
      simp only [sub_zero] at h
      have e : A * (R / (2 * A)) = R / 2 := by
        rw [show A * (R / (2 * A)) = R / 2 * (A / A) by ring, div_self hA0.ne', mul_one]
      rw [e] at h
      have hR2 : R / (2 * A ^ 2) < R / 2 := by
        exact div_lt_div_of_pos_left hR0 (by norm_num) hA2two
      have h2 := hGt (R / 2) hR2 (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 hK
      linarith
    have h2 := hφ' (R / (2 * A)) hr₀X le_rfl
    have e : C₀ * A * b * componentBallL2 C 0 R u * (R / (2 * A) / R) =
        C₀ * b * componentBallL2 C 0 R u / 2 := by
      rw [show C₀ * A * b * componentBallL2 C 0 R u * (R / (2 * A) / R) =
        C₀ * b * componentBallL2 C 0 R u / 2 * (A / A) * (R / R) by ring,
        div_self hA0.ne', div_self hR0.ne', mul_one, mul_one]
    rw [e] at h2
    rw [← hconst]; linarith
  exact ⟨c, fun r hr hrR => cubeOrderZero_halfPower_conclusion C u hA1 hK hκ hb0 hC₀ hF hG1 hk₁ hk₂ hX₁1
    hMX₁ hR0 hNpos.le hV0 hVN hGt hcstep hΓ hcabs hdens hr hrR⟩


/-- The stochastic half-power harmonic-approximation input. -/
def CubeHarmonicApproximationHalfPower (d : ℕ) [NeZero d] : Prop :=
  ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
    ∃ (s θ A α K : ℝ), 0 < s ∧ 0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ 0 ≤ K ∧
      ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d p X s θ ∧
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
        CubeHarmonicApproximationAtHalfPower (uniqueInfiniteComponent h) A α K (X ω)


set_option maxHeartbeats 400000 in
/-- The stochastic half-power approximation implies order-zero decay in dimension `d`. -/
theorem orderZeroDecay_of_cubeHarmonicApproximationHalfPower [NeZero d] (hd : 2 ≤ d)
    (hHA : CubeHarmonicApproximationHalfPower d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ (s θ C : ℝ), 0 < s ∧ 0 < θ ∧ 0 < C ∧
      ∃ X : Configuration d → ℝ,
        Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (Real.rpow (X ω / θ) s))
          (latticeBondLaw d p) ∧
        (∫ ω, Real.exp (Real.rpow (X ω / θ) s) ∂latticeBondLaw d p) ≤ 2 ∧
        ∀ᵐ ω ∂latticeBondLaw d p,
          ∃ _h : HasUniqueInfiniteOpenComponent ω,
            ∀ h' : HasUniqueInfiniteOpenComponent ω, ∀ R : ℝ, 2 * X ω ≤ R →
              ∀ u : uniqueInfiniteComponent h' → ℝ,
                IsHarmonicInBall (uniqueInfiniteComponent h') R u →
                ∃ c : ℝ, ∀ r : ℝ, X ω ≤ r → r ≤ R / 2 →
                  componentBallL2 (uniqueInfiniteComponent h') 0 r (u - fun _ => c) ≤
                    C * (r / R) * componentBallL2 (uniqueInfiniteComponent h') 0 R u := by
  obtain ⟨s₁, θ₁, A, α, K, hs₁, hθ₁, hA, hα, hK, X, hXm, hX1, hXos, hae⟩ := hHA p hpc hp1
  have hθp : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s₂, C₂, hs₂, hC₂, hcube⟩ := exists_clusterCubeDensity_of_concentration hd p
    (cluster_density_concentration d hd p hpc hp1) (3 * Real.sqrt d + 3)
  obtain ⟨M, hMm, hM0, hMos, hMae⟩ := hcube 0
  set a := 6 * Real.sqrt d + 6 with hadef
  have ha0 : 0 < a := by rw [hadef]; positivity
  set κ := theta d p / 2 * (2 / a) ^ d with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity
  obtain ⟨c₁, K', hc₁, hK', hdecay⟩ := exists_cubeOrderZeroDecay_halfPower (d := d) hA hα hK hκ
  have hA0 : 0 < A := by linarith
  have hc₁0 : 0 < c₁ := lt_of_lt_of_le one_pos hc₁
  set s := min s₁ s₂ with hsdef
  have hs : 0 < s := lt_min hs₁ hs₂
  have h1 := IsOsBond.mono_exponent hs (by rw [hsdef]; exact min_le_left _ _) hXm hXos
  have hM1 := IsOsBond.max hs₂ hC₂ (by positivity) hMm measurable_const hMos
    (isOsBond_const (p := p) (d := d) one_pos hs₂)
  have hMa := IsOsBond.const_mul ha0 hM1
  have hMam : Measurable fun ω => a * max (M ω) 1 := (hMm.max measurable_const).const_mul a
  have h2 := IsOsBond.mono_exponent hs (by rw [hsdef]; exact min_le_right _ _) hMam hMa
  have h12 := IsOsBond.max hs (by positivity) (by positivity) hXm hMam h1 h2
  have h3 := isOsBond_const (p := p) (d := d) hc₁0 hs
  have h12m : Measurable fun ω => max (X ω) (a * max (M ω) 1) := hXm.max hMam
  have h123 := IsOsBond.max hs (by positivity) (by positivity) h12m measurable_const h12 h3
  have hY := IsOsBond.const_mul (by positivity : (0 : ℝ) < A ^ 2) h123
  set Y : Configuration d → ℝ := fun ω => A ^ 2 * max (max (X ω) (a * max (M ω) 1)) c₁
    with hYdef
  have hYm : Measurable Y := (h12m.max measurable_const).const_mul _
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => by
    simp only [hYdef]
    exact mul_nonneg (sq_nonneg _) (hc₁0.le.trans (le_max_right _ _))
  obtain ⟨θY, hθY, hint, hle⟩ : ∃ θ : ℝ, 0 < θ ∧ IsOsBond d p Y s θ := ⟨_, by positivity, hY⟩
  have e : (fun ω => Real.exp (Real.rpow (max (Y ω / θY) 0) s)) =
      fun ω => Real.exp (Real.rpow (Y ω / θY) s) := by
    funext ω
    rw [max_eq_left (div_nonneg (hY0 ω) hθY.le)]
  refine ⟨s, θY, K', hs, hθY, hK', Y, hYm, hY0, by rw [← e]; exact hint, by rw [← e]; exact hle,
    ?_⟩
  have hUae : ∀ᵐ ω ∂latticeBondLaw d p, ω ∈ uniqueInfiniteComponentEvent d :=
    (ae_iff_measure_eq (measurableSet_uniqueInfiniteComponentEvent d).nullMeasurableSet).2
      (by rw [measure_univ]
          exact Rigidity.Percolation.supercritical_bond_uniqueness.2 d hd p hpc hp1)
  filter_upwards [hUae, hae, hMae] with ω hU hω₁ hω₂
  refine ⟨hU, fun h' => ?_⟩
  have hdens : ∀ t : ℝ, a * max (M ω) 1 ≤ t →
      κ * t ^ d ≤ (componentEuclideanBall (uniqueInfiniteComponent h') 0 t).card := by
    intro t ht
    have := card_ball_ge_of_clusterCubeDensity_pow _ (by positivity) (hω₂ h') ht
    rw [hκdef]; exact this
  exact hdecay (uniqueInfiniteComponent h') (X ω) (a * max (M ω) 1) (hX1 ω) (hω₁ h') hdens

end Rigidity.Proofs.Regularity
