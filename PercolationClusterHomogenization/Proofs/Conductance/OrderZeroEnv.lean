import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZero
import PercolationClusterHomogenization.Proofs.Conductance.HarmonicApproximationEnv

/-!
# The order-zero decay on a cluster of `ℤᵈ` from Lemma 7.1, with conductances

The weighted version of `exists_cubeOrderZeroDecay` of `Proofs/Regularity/GeneralOrderZero.lean`
(Armstrong and Dario, proof of Lemma 7.3 for `k = 0`, from Lemmas 7.1 and 7.2). The steps of the
unit proof do not involve the conductances: the iteration of Lemma 7.2 and the Campanato argument
on the balls of the lattice (`armstrongDario_orderZero_origin_latticeHarmonic`), the comparison of
the normalized norms (`clusterBallVolumeL2_le_five_pow`, `clusterBallVolumeL2_le_sqrt_mul`) and the
conclusion at one radius (`cubeOrderZero_conclusion`) are used as they are. The harmonicity of `u`
enters only as the hypothesis of the form of Lemma 7.1 on the balls `R` and `R / A`: the proof is
that of the unit one with `EnvCubeHarmonicApproximationAt ea C` and `IsEnvHarmonicInBall ea C R u`
in place of `CubeHarmonicApproximationAt C` and `IsHarmonicInBall C R u`; the constants `c₁, K'`
depend only on `d, A, α, K, κ`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2
open Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The order-zero decay with constants on a cluster of `ℤᵈ`, with conductances**
(Armstrong–Dario, proof of Lemma 7.3 for `k = 0`, from Lemmas 7.1 and 7.2: the weighted version of
`exists_cubeOrderZeroDecay`, with `ea`-harmonic functions). The constants `c₁, K'` depend only on
`d, A, α, K, κ`. -/
theorem exists_envCubeOrderZeroDecay [NeZero d] {A α K κ : ℝ} (hA : 2 ≤ A) (hα : 0 < α)
    (hK : 0 ≤ K) (hκ : 0 < κ) :
    ∃ c₁ K' : ℝ, 1 ≤ c₁ ∧ 0 < K' ∧ ∀ {ea : Environment d lam} (C : OpenComponent (openEdges ea)) (X
        M₀ : ℝ),
      1 ≤ X → EnvCubeHarmonicApproximationAt ea C A α K X →
      (∀ s : ℝ, M₀ ≤ s → κ * s ^ d ≤ (componentEuclideanBall C 0 s).card) →
      ∀ R : ℝ, 2 * (A ^ 2 * max (max X M₀) c₁) ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall ea C R u →
        ∃ c : ℝ, ∀ r : ℝ, A ^ 2 * max (max X M₀) c₁ ≤ r → r ≤ R / 2 →
          componentBallL2 C 0 r (u - fun _ => c) ≤ K' * (r / R) * componentBallL2 C 0 R u := by
  classical
  obtain ⟨C₀, hC₀, hcamp⟩ := armstrongDario_orderZero_origin_latticeHarmonic d hA hα
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      c₁ = max C₀ (max (latticeHRScale d) (max (24 * Real.sqrt d) (max 1 (2 * K * A)))) :=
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
  have hc₁KA : 2 * K * A ≤ c₁ := by rw [hc₁]; simp
  refine ⟨c₁, Real.sqrt (1 / κ) * (k₁ + k₂), hc₁1, by positivity, ?_⟩
  intro ea C X M₀ hX1 hHA hdens R hR u hu
  obtain ⟨X₁, hX₁def⟩ : ∃ X₁ : ℝ, X₁ = max (max X M₀) c₁ := ⟨_, rfl⟩
  rw [← hX₁def] at hR ⊢
  have hXX₁ : X ≤ X₁ := by rw [hX₁def]; simp
  have hMX₁ : M₀ ≤ X₁ := by rw [hX₁def]; simp
  have hcX₁ : c₁ ≤ X₁ := by rw [hX₁def]; exact le_max_right _ _
  have hC₀X₁ : C₀ ≤ X₁ := hc₁C₀.trans hcX₁
  have hHRX₁ : latticeHRScale d ≤ X₁ := hc₁HR.trans hcX₁
  have h24X₁ : 24 * Real.sqrt d ≤ X₁ := hc₁24.trans hcX₁
  have hX₁1 : 1 ≤ X₁ := hc₁1.trans hcX₁
  have hKAX₁ : 2 * K * A ≤ X₁ := hc₁KA.trans hcX₁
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
        LatticeProb.Percolation.componentEuclideanBall_mono C 0 (by linarith) hx
      simp [hz x hxR]
    rw [hr0, hN, mul_zero]
  have hNpos : 0 < componentBallL2 C 0 R u :=
    lt_of_le_of_ne (componentBallL2_nonneg _ _ _ _) (Ne.symm hN)
  have hV0 : 0 ≤ clusterBallVolumeL2 C R u := Real.sqrt_nonneg _
  have hVN : clusterBallVolumeL2 C R u ≤ F * componentBallL2 C 0 R u := by
    rw [hF]; exact clusterBallVolumeL2_le_five_pow C hR1 u
  have hB0 : 0 < b * componentBallL2 C 0 R u := mul_pos hb0 hNpos
  have hsub0 : ∀ g : C → ℝ, (g - fun _ => (0 : ℝ)) = g := fun g => by funext x; simp
  -- the factor between the radii in `(R / (2 A²), R]` and `R`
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
  -- the two radii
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
  -- the bound `B` on `D_0(R / A) + (R / A) E`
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
  -- the coarsened function is close to `c` on the balls of the lattice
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
  -- the step of the iteration
  have hcstep : ∀ t : ℝ, X₁ ≤ t → t ≤ R / (2 * A) →
      clusterBallVolumeL2 C t (u - fun _ => c) ≤
        F * C₀ * A * b * componentBallL2 C 0 R u * (t / R) +
          K / t * ⨅ a : ℝ, clusterBallVolumeL2 C (A * t) (u - fun _ => a) := by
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
  -- the iteration over the radii `A^k s`
  have hΓ : ∀ s : ℝ, X₁ ≤ s → s ≤ R / (2 * A) →
      (⨅ a : ℝ, clusterBallVolumeL2 C s (u - fun _ => a)) ≤
        s / R * (2 * (F * C₀ * A * b * componentBallL2 C 0 R u) +
          4 * A ^ 2 * (G * clusterBallVolumeL2 C R u)) := by
    intro s hs hsR
    refine le_of_geometric_step_top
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
  -- the size of the constant `c`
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
  -- the conclusion
  exact ⟨c, fun r hr hrR => cubeOrderZero_conclusion C u hA1 hK hκ hb0 hC₀ hF hG1 hk₁ hk₂ hX₁1
    hMX₁ hR0 hNpos.le hV0 hVN hGt hcstep hΓ hcabs hdens hr hrR⟩

end Rigidity.Conductance
