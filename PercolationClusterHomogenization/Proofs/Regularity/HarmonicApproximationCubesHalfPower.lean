import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationCubes
import PercolationClusterHomogenization.Proofs.Regularity.CoarseOscillationRecursion
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicApproximationHalfPower

/-!
# The half-power coarsening comparison on balls
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2

variable {d : ℕ}

/-- The cube estimates with an inverse-square-root coarsening comparison. -/
def CubeEstimatesWithHalfPower {ω : Configuration d} (C : OpenComponent ω)
    (C₁ K₂ K₃ α : ℝ) (j : ℕ) (u : C → ℝ) : Prop :=
  cubeHarmonicDist d j (partitionCoarse C u) ≤
      C₁ / ((3 : ℝ) ^ j) ^ α * clusterCubeOsc C u (j + 3) ∧
    clusterCubeL2 ω j (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x) ≤
      K₂ / √((3 : ℝ) ^ j) * clusterCubeOsc C u (j + 3) ∧
    ∀ a : ℝ, cubeL2 d j (fun y => partitionCoarse C u y - a) ≤
      K₃ * clusterCubeL2 ω (j + 3) (fun x => Rigidity.Section3.extend C u x - a)

/-- The deterministic scale from the half-power recursion. -/
noncomputable def cubeScaleHalf (d : ℕ) (A L C₁ K α : ℝ) : ℝ :=
  max ((54 * K) ^ 2) (max (Real.sqrt d) ((ballCubeFactor d * C₁ *
    max (324 * cubeSlopeConst d A) ((27 * K) ^ 2 * (27 * L) ^ 2)) ^ (2 / α)))

/-- The norm comparison constant for the half-power ball estimates. -/
noncomputable def cubeApproxConstHalf (d : ℕ) (L K₂ K₃ : ℝ) : ℝ :=
  max (Real.sqrt ((27 * L) ^ d))
    (max (K₂ * Real.sqrt (18 ^ d) * Real.sqrt ((118098 * L / 162) ^ d))
      (ballCubeFactor d * K₃ * Real.sqrt ((118098 * L / 54) ^ d)))

set_option maxHeartbeats 400000 in
/-- The half-power cluster comparison transfers from cubes to Euclidean balls. -/
theorem coarseComparison_of_cubeEstimates_half_power (hd : 0 < d) {ω : Configuration d}
    (C : OpenComponent ω) (u : C → ℝ) {L K₂ K A X₀ R r : ℝ} (hLd : Real.sqrt d ≤ L)
    (hA : 4374 * L ≤ A) (hK₂ : 0 ≤ K₂)
    (hK2 : K₂ * Real.sqrt (18 ^ d) * Real.sqrt ((A / 162) ^ d) ≤ K) (hX₀r : X₀ ≤ r)
    (hr1 : 1 ≤ r) (hAr : A * r ≤ R)
    (hsub : ∀ j : ℕ, X₀ ≤ 3 ^ j → ∀ x ∈ crossingClusterVertices ω ⟨j, 0⟩, x ∈ C.supp)
    (hgeo : ∀ (m : ℕ) (r : ℝ), X₀ ≤ r → 2 * r ≤ 3 ^ m → ∀ x : C,
      dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) < r →
        x.val ∈ crossingClusterVertices ω ⟨m + 1, 0⟩)
    (hS3 : ∀ j : ℕ, X₀ ≤ 3 ^ j → L * 3 ^ (j + 3) ≤ R →
      clusterCubeL2 ω j (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x) ≤
        K₂ / √((3 : ℝ) ^ j) * clusterCubeOsc C u (j + 3)) :
    clusterBallVolumeL2 C r (u - fun x => partitionCoarse C u x.val) ≤
      K / √r * ⨅ a : ℝ, clusterBallVolumeL2 C (A * r) (u - fun _ => a) := by
  have hr0 : 0 < r := by linarith
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := hsd.trans hLd
  have hA0 : 0 ≤ A := (mul_nonneg (by norm_num) hL0).trans hA
  obtain ⟨m, hm1, hm2⟩ := exists_three_pow_near hr1
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  have hX₀m : X₀ ≤ 3 ^ m := by linarith
  have e4 : (3 : ℝ) ^ (m + 4) = 81 * 3 ^ m := by ring
  have e1 : (3 : ℝ) ^ (m + 1 + 3) = 81 * 3 ^ m := by ring
  have hdom : L * 3 ^ (m + 1 + 3) ≤ R := by
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left hm2.le (by positivity : (0 : ℝ) ≤ 81 * L)
    have h2 := mul_le_mul_of_nonneg_right hA hr0.le
    have hLr : 0 ≤ L * r := mul_nonneg hL0 hr0.le
    linarith
  have hX₀m1 : X₀ ≤ 3 ^ (m + 1) :=
    hX₀m.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hX₀m4 : X₀ ≤ 3 ^ (m + 4) :=
    hX₀m.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hS3 := hS3 (m + 1) hX₀m1 hdom
  have hm4Ar : Real.sqrt d * 3 ^ (m + 4) ≤ A * r := by
    rw [e4]
    have h2 := mul_le_mul_of_nonneg_right hA hr0.le
    have h3 := mul_le_mul_of_nonneg_right hLd hr0.le
    have h4 := mul_le_mul_of_nonneg_left hm2.le (by positivity : (0 : ℝ) ≤ 81 * Real.sqrt d)
    have hLr : 0 ≤ L * r := mul_nonneg hL0 hr0.le
    linarith
  have hΓ := clusterCubeOsc_le hd C u (hsub (m + 4) hX₀m4) hm4Ar
  -- the cluster ball `C ∩ B_r` inside `C_*(□_{m + 1})`
  have hsum : ∑ x ∈ componentEuclideanBall C 0 r,
      (u x - partitionCoarse C u x.val) ^ 2 ≤
      ∑ x ∈ crossingClusterVertices ω ⟨m + 1, 0⟩,
        (Rigidity.Section3.extend C u x - partitionCoarse C u x) ^ 2 := by
    have e : ∑ x ∈ componentEuclideanBall C 0 r, (u x - partitionCoarse C u x.val) ^ 2 =
        ∑ y ∈ (componentEuclideanBall C 0 r).image Subtype.val,
          (Rigidity.Section3.extend C u y - partitionCoarse C u y) ^ 2 := by
      rw [sum_image fun _ _ _ _ h => Subtype.val_injective h]
      refine sum_congr rfl fun x _ => ?_
      simp only [extend_val_of_mem]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
    rw [mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hgeo m r hX₀r hm1 x ((mem_componentEuclideanBall C 0 r x).1 hx)
  have h31 : (0 : ℝ) < 3 ^ (m + 1) := by positivity
  obtain ⟨G, hGdef⟩ : ∃ G : Vertex d → ℝ,
      G = fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x := ⟨_, rfl⟩
  rw [← hGdef] at hS3
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ, F₁ = Real.sqrt (((3 : ℝ) ^ (m + 1) / r) ^ d) := ⟨_, rfl⟩
  have hcmp : clusterBallVolumeL2 C r (u - fun x => partitionCoarse C u x.val) ≤
      F₁ * clusterCubeL2 ω (m + 1) G := by
    rw [hF₁, hGdef]
    unfold clusterCubeL2 clusterBallVolumeL2
    simp only [Pi.sub_apply]
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_mul_div_comm, mul_comm (((3 : ℝ) ^ (m + 1)) ^ d),
      mul_div_mul_right _ _ (pow_ne_zero d h31.ne')]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  -- the factors
  have hf1 : F₁ ≤ Real.sqrt (18 ^ d) := by
    rw [hF₁]
    apply Real.sqrt_le_sqrt
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hr0]
    have : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
    linarith
  have hf2 : Real.sqrt ((A * r / 3 ^ (m + 4)) ^ d) ≤ Real.sqrt ((A / 162) ^ d) := by
    apply Real.sqrt_le_sqrt
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num), e4]
    have := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 81 * A)
    linarith
  have hf3 : K₂ / √((3 : ℝ) ^ (m + 1)) ≤ K₂ / √r := by
    apply div_le_div_of_nonneg_left hK₂ (Real.sqrt_pos.2 hr0)
    apply Real.sqrt_le_sqrt
    have e : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
    rw [e]
    linarith
  have hI0 := clusterBallVolumeL2_iInf_nonneg C (A * r) u
  have e5 : m + 1 + 3 = m + 4 := by ring
  rw [e5] at hS3
  let I := ⨅ a : ℝ, clusterBallVolumeL2 C (A * r) (u - fun _ => a)
  have hF₁0 : 0 ≤ F₁ := by rw [hF₁]; exact Real.sqrt_nonneg _
  have hΓ' : clusterCubeOsc C u (m + 4) ≤ Real.sqrt ((A / 162) ^ d) * I :=
    hΓ.trans (mul_le_mul_of_nonneg_right hf2 hI0)
  have hΓ₀ := clusterCubeOsc_nonneg C u (m + 4)
  have hleft := mul_le_mul hf3 hΓ' hΓ₀ (by positivity)
  have hs₁ := mul_le_mul hleft hf1 hF₁0
    (by positivity)
  calc
    _ ≤ F₁ * clusterCubeL2 ω (m + 1) G := hcmp
    _ ≤ F₁ * (K₂ / √((3 : ℝ) ^ (m + 1)) * clusterCubeOsc C u (m + 4)) :=
      mul_le_mul_of_nonneg_left hS3 hF₁0
    _ ≤ (K₂ * Real.sqrt (18 ^ d) * Real.sqrt ((A / 162) ^ d)) / √r * I :=
      (by simpa only [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hs₁)
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK2 (Real.sqrt_nonneg _)) hI0


/-- The three half-power cube estimates give the harmonic approximation on balls. -/
theorem cubeHarmonicApproximationAt_of_cubeEstimates_half_power [NeZero d] {L C₁ K₂ K₃ α : ℝ}
    (hL : 1 ≤ L) (hLd : Real.sqrt d ≤ L) (hC₁ : 0 ≤ C₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hα : 0 < α) {ω : Configuration d} (C : OpenComponent ω) {X₀ : ℝ} (hX₀ : 1 ≤ X₀)
    (hsub : ∀ j : ℕ, X₀ ≤ 3 ^ j → ∀ x ∈ crossingClusterVertices ω ⟨j, 0⟩, x ∈ C.supp)
    (hgeo : ∀ (m : ℕ) (r : ℝ), X₀ ≤ r → 2 * r ≤ 3 ^ m → ∀ x : C,
      dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) < r →
        x.val ∈ crossingClusterVertices ω ⟨m + 1, 0⟩)
    (hest : ∀ R : ℝ, ∀ u : C → ℝ, IsHarmonicInBall C R u → ∀ j : ℕ, X₀ ≤ 3 ^ j →
      L * 3 ^ (j + 3) ≤ R → CubeEstimatesWithHalfPower C C₁ K₂ K₃ α j u) :
    CubeHarmonicApproximationAtHalfPower C (118098 * L) (α / 2) (cubeApproxConstHalf d L K₂ K₃)
      (max X₀ (cubeScaleHalf d (118098 * L) L C₁ K₂ α)) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set A := 118098 * L with hAdef
  set K := cubeApproxConstHalf d L K₂ K₃ with hKdef
  set X := max X₀ (cubeScaleHalf d A L C₁ K₂ α) with hXdef
  have hA : 4374 * L ≤ A := by rw [hAdef]; linarith
  have hA' : 118098 * L ≤ A := le_of_eq hAdef.symm
  have hA0 : 0 < A := by linarith
  have hX₀X : X₀ ≤ X := by rw [hXdef]; exact le_max_left _ _
  have hsX : cubeScaleHalf d A L C₁ K₂ α ≤ X := by rw [hXdef]; exact le_max_right _ _
  have hX1 : 1 ≤ X := hX₀.trans hX₀X
  have hXd : Real.sqrt d ≤ X := by
    apply le_trans _ hsX
    simp [cubeScaleHalf]
  have hlarge : (54 * K₂) ^ 2 ≤ X := by
    apply le_trans _ hsX
    simp [cubeScaleHalf]
  have hXC : (ballCubeFactor d * C₁ *
      max (324 * cubeSlopeConst d A) ((27 * K₂) ^ 2 * (27 * L) ^ 2)) ^ (2 / α) ≤ X := by
    apply le_trans _ hsX
    simp [cubeScaleHalf]
  have hKL : Real.sqrt ((27 * L) ^ d) ≤ K := by rw [hKdef]; exact le_max_left _ _
  have hK2 : K₂ * Real.sqrt (18 ^ d) * Real.sqrt ((A / 162) ^ d) ≤ K := by
    rw [hKdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : ballCubeFactor d * K₃ * Real.sqrt ((A / 54) ^ d) ≤ K := by
    rw [hKdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  intro R hR u hu
  have hR0 : 0 < R := lt_of_lt_of_le (mul_pos hA0 (by linarith)) hR
  set I := ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a) with hIdef
  have hI0 : 0 ≤ I := clusterBallVolumeL2_iInf_nonneg C R u
  set B := Real.sqrt ((27 * L) ^ d) * I with hBdef
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hI0
  refine ⟨?_, ?_, ?_⟩
  · -- the harmonic approximation hypothesis on the balls of the lattice
    have H2 : ∀ j : ℕ, X₀ ≤ 3 ^ j → L * 3 ^ (j + 3) ≤ R →
        clusterCubeOsc C u j ≤ cubeOsc d j (partitionCoarse C u) +
          K₂ / √((3 : ℝ) ^ j) * clusterCubeOsc C u (j + 3) := by
      intro j hj hjR
      have hS3 := (hest R u hu j hj hjR).2.1
      have hle : ∀ a : ℝ, clusterCubeOsc C u j - K₂ / √((3 : ℝ) ^ j) * clusterCubeOsc C u (j + 3) ≤
          cubeL2 d j (fun y => partitionCoarse C u y - a) := by
        intro a
        have h1 := clusterCubeOsc_le_clusterCubeL2 C u j a
        have e : (fun x => Rigidity.Section3.extend C u x - a) = fun x =>
            (partitionCoarse C u x - a) +
              (Rigidity.Section3.extend C u x - partitionCoarse C u x) := by
          funext x; ring
        rw [e] at h1
        have h2 := clusterCubeL2_add_le ω j (fun x => partitionCoarse C u x - a)
          (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x)
        have h3 := clusterCubeL2_le_cubeL2 ω j (fun y => partitionCoarse C u y - a)
        linarith
      have := le_ciInf hle
      unfold cubeOsc
      linarith
    have H3 : ∀ j : ℕ, X₀ ≤ 3 ^ j → L * 3 ^ j ≤ R → R < 27 * L * 3 ^ j →
        clusterCubeOsc C u j ≤ R / 3 ^ j * B := by
      intro j hj hjR hjR'
      have h3 : (0 : ℝ) < 3 ^ j := by positivity
      have hdj : Real.sqrt d * 3 ^ j ≤ R :=
        (mul_le_mul_of_nonneg_right hLd h3.le).trans hjR
      have h1 := clusterCubeOsc_le hd C u (hsub j hj) hdj
      have hfac : Real.sqrt ((R / 3 ^ j) ^ d) ≤ Real.sqrt ((27 * L) ^ d) := by
        apply Real.sqrt_le_sqrt
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ h3]; linarith
      have hRj : 1 ≤ R / 3 ^ j := by
        rw [le_div_iff₀ h3]; nlinarith
      calc clusterCubeOsc C u j ≤ Real.sqrt ((R / 3 ^ j) ^ d) * I := h1
        _ ≤ Real.sqrt ((27 * L) ^ d) * I := mul_le_mul_of_nonneg_right hfac hI0
        _ = B := rfl
        _ ≤ R / 3 ^ j * B := le_mul_of_one_le_left hB0 hRj
    have hHA := harmonicApproximation_of_cubes_of_half_power (f := partitionCoarse C u)
      (Γ := clusterCubeOsc C u) (clusterCubeOsc_nonneg C u) hL hLd hA' hC₁ hK₂ hα hX₀X hX1 hXd hlarge hXC hB0
      (fun m hm hmR => (hest R u hu m hm hmR).1) H2 H3
    refine hHA.mono_E (by linarith) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hI0) hR0.le
  · intro r hr hrA
    exact coarseComparison_of_cubeEstimates_half_power hd C u hLd hA hK₂ hK2 (hX₀X.trans hr)
      (hX1.trans hr) (by rw [le_div_iff₀ hA0] at hrA; linarith) hsub hgeo
      (fun j hj hjR => (hest R u hu j hj hjR).2.1)
  · intro r hr hrA a
    exact coarseBound_of_cubeEstimates C u hLd hA hK₃ hK3 (hX₀X.trans hr) (hX1.trans hr)
      (hXd.trans hr) (by rw [le_div_iff₀ hA0] at hrA; linarith) hsub
      (fun j hj hjR => (hest R u hu j hj hjR).2.2) a

end Rigidity.Proofs.Regularity
