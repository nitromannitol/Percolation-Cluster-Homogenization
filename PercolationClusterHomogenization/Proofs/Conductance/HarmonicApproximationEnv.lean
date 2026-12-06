import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationCubes
import PercolationClusterHomogenization.Proofs.Conductance.RegularityStatementEnv

/-!
# Armstrong–Dario, Lemma 7.1, in every dimension, from the estimates on cubes, with conductances

The weighted version of the statement of Lemma 7.1 in the form used in the proof of Lemma 7.3
(`Proofs/Regularity/GeneralHarmonicApproximation.lean`) and of
`cubeHarmonicApproximationAt_of_cubeEstimates`
(`Proofs/Regularity/GeneralHarmonicApproximationCubes.lean`), for conductances in `{0} ∪ [λ, 1]`.

* `EnvCubeHarmonicApproximationAt a C A α K X` is `CubeHarmonicApproximationAt` with `a`-harmonicity
  on `C ∩ B_R` (`IsEnvHarmonicInBall`) in place of harmonicity for `openLaplacian`: the conclusion
  does not involve the conductances (the approximating class is the one of the lattice `ℤᵈ`,
  `latticeHarmonicClass 0`, the homogenized solution having the unit conductances).
* `EnvCubeHarmonicApproximation d lam` is the statement for the law of the environment, with the
  exponents `s, A, α`, the constants `θ, K` chosen before `P₀` and the minimal scale `𝒳 ≤ O_s(θ)`
  for the law of the environment.
* `envCubeHarmonicApproximationAt_of_cubeEstimates` is the deterministic part: the unit proof with
  the hypothesis `hest` on the cubes for `a`-harmonic functions; its constant
  `cubeApproxConst d L K₂ K₃` and the scale `cubeScale` are those of the unit, the dependence on `λ`
  being in `K₃` and in the `C₁, K₂` of the estimates.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Regularity

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- `a`-harmonicity on a ball is inherited by smaller balls. -/
theorem IsEnvHarmonicInBall.of_le {a : Environment d lam} {C : OpenComponent (openEdges a)}
    {R R' : ℝ} {u : C → ℝ} (h : IsEnvHarmonicInBall a C R u) (hR : R' ≤ R) :
    IsEnvHarmonicInBall a C R' u :=
  fun x hx hnb => h x (LatticeProb.Percolation.componentEuclideanBall_mono C 0 hR hx) fun y hy =>
    LatticeProb.Percolation.componentEuclideanBall_mono C 0 hR (hnb y hy)

/-- The conclusion of Armstrong–Dario, Lemma 7.1, for one cluster `C` of the environment `a` above
the scale `X` (the weighted version of `CubeHarmonicApproximationAt`): for `R ≥ A X` and `u`
`a`-harmonic on `C ∩ B_R`, the coarsening `[u]_𝒫` satisfies on the balls of `ℤᵈ` the harmonic
approximation hypothesis of Lemma 7.2 with the lattice harmonic functions and
`E = K R^{-1} inf_c ‖u - c‖_{R}`, `‖·‖_r = r^{-d/2} ‖·‖_{L²(C ∩ B_r)}`; for `r ∈ [X, R / A]`,
`‖u - [u]_𝒫‖_r ≤ K r^{-1} inf_c ‖u - c‖_{A r}`; and, for every `c ∈ ℝ`,
`‖[u]_𝒫 - c‖_{L̲²(B_r)} ≤ K ‖u - c‖_{A r}` on the balls of `ℤᵈ`. -/
def EnvCubeHarmonicApproximationAt [NeZero d] (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (A α K X : ℝ) : Prop :=
  ∀ R : ℝ, A * X ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
    HarmonicApproximation (componentBallSeminorm (latticeComponent d) 0)
        (latticeHarmonicClass 0) (clusterConstants (latticeComponent d)) A α X R
        (K / R * ⨅ c : ℝ, clusterBallVolumeL2 C R (u - fun _ => c))
        (fun x => partitionCoarse C u x.val) ∧
      (∀ r : ℝ, X ≤ r → r ≤ R / A →
        clusterBallVolumeL2 C r (u - fun x => partitionCoarse C u x.val) ≤
          K / r * ⨅ c : ℝ, clusterBallVolumeL2 C (A * r) (u - fun _ => c)) ∧
      ∀ r : ℝ, X ≤ r → r ≤ R / A → ∀ c : ℝ,
        componentBallL2 (latticeComponent d) 0 r (fun x => partitionCoarse C u x.val - c) ≤
          K * clusterBallVolumeL2 C (A * r) (u - fun _ => c)

/-- **Armstrong–Dario, Lemma 7.1, in dimension `d`, with conductances in `{0} ∪ [λ, 1]`**, in the
form used in the proof of Lemma 7.3, almost surely on the infinite cluster above a minimal scale
`𝒳 ≤ O_s(θ)`. The constants `s, θ, A, α, K` are chosen before the law `P₀` of occupation
probability `𝔭`; `𝒳` is for the law of the environment. -/
def EnvCubeHarmonicApproximation (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1) : Prop :=
  ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) < 1 →
    ∃ (s θ A α K : ℝ), 0 < s ∧ 0 < θ ∧ 2 ≤ A ∧ 0 < α ∧ 0 ≤ K ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = p →
      ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
        IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ hU : HasUniqueInfiniteOpenComponent (openEdges
            a),
          EnvCubeHarmonicApproximationAt a (uniqueInfiniteComponent hU) A α K (X a)

/-- **Armstrong–Dario, Lemma 7.1, in dimension `d`, from the estimates on triadic cubes, with
conductances.** If,
above a scale `X₀ ≥ 1`, the crossing clusters of the cubes lie in `C`, the cluster balls
`C ∩ B_r` with `B_r ⊆ □_m` lie in `C_*(□_{m + 1})`, and every `u` `ea`-harmonic on `C ∩ B_R`
    satisfies
`CubeEstimates` on the cubes `□_j` with `L 3^{j + 3} ≤ R`, `L ≥ max(1, √d)`, then `C` satisfies
`EnvCubeHarmonicApproximationAt ea` with `A = 4374 L`, the exponent `α / 2`, the constant
`cubeApproxConst d L K₂ K₃`, above the scale `max X₀ (cubeScale d A L C₁ K₂ α)`. -/
theorem envCubeHarmonicApproximationAt_of_cubeEstimates [NeZero d] {L C₁ K₂ K₃ α : ℝ}
    (hL : 1 ≤ L) (hLd : Real.sqrt d ≤ L) (hC₁ : 0 ≤ C₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hα : 0 < α) (ea : Environment d lam) (C : OpenComponent (openEdges ea)) {X₀ : ℝ} (hX₀ : 1 ≤ X₀)
    (hsub : ∀ j : ℕ, X₀ ≤ 3 ^ j → ∀ x ∈ crossingClusterVertices (openEdges ea) ⟨j, 0⟩, x ∈ C.supp)
    (hgeo : ∀ (m : ℕ) (r : ℝ), X₀ ≤ r → 2 * r ≤ 3 ^ m → ∀ x : C,
      dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) < r →
        x.val ∈ crossingClusterVertices (openEdges ea) ⟨m + 1, 0⟩)
    (hest : ∀ R : ℝ, ∀ u : C → ℝ, IsEnvHarmonicInBall ea C R u → ∀ j : ℕ, X₀ ≤ 3 ^ j →
      L * 3 ^ (j + 3) ≤ R → CubeEstimates C C₁ K₂ K₃ α j u) :
    EnvCubeHarmonicApproximationAt ea C (4374 * L) (α / 2) (cubeApproxConst d L K₂ K₃)
      (max X₀ (cubeScale d (4374 * L) L C₁ K₂ α)) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set A := 4374 * L with hAdef
  set K := cubeApproxConst d L K₂ K₃ with hKdef
  set X := max X₀ (cubeScale d A L C₁ K₂ α) with hXdef
  have hA : 4374 * L ≤ A := le_of_eq hAdef.symm
  have hA0 : 0 < A := by linarith
  have hX₀X : X₀ ≤ X := by rw [hXdef]; exact le_max_left _ _
  have hsX : cubeScale d A L C₁ K₂ α ≤ X := by rw [hXdef]; exact le_max_right _ _
  have hX1 : 1 ≤ X := hX₀.trans hX₀X
  have hXd : Real.sqrt d ≤ X :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hsX
  have hKL : Real.sqrt ((27 * L) ^ d) ≤ K := by rw [hKdef]; exact le_max_left _ _
  have hK2 : K₂ * Real.sqrt (18 ^ d) * Real.sqrt ((A / 162) ^ d) / 6 ≤ K := by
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
          K₂ / 3 ^ j * clusterCubeOsc C u (j + 3) := by
      intro j hj hjR
      have hS3 := (hest R u hu j hj hjR).2.1
      have hle : ∀ a : ℝ, clusterCubeOsc C u j - K₂ / 3 ^ j * clusterCubeOsc C u (j + 3) ≤
          cubeL2 d j (fun y => partitionCoarse C u y - a) := by
        intro a
        have h1 := clusterCubeOsc_le_clusterCubeL2 C u j a
        have e : (fun x => Rigidity.Section3.extend C u x - a) = fun x =>
            (partitionCoarse C u x - a) +
              (Rigidity.Section3.extend C u x - partitionCoarse C u x) := by
          funext x; ring
        rw [e] at h1
        have h2 := clusterCubeL2_add_le (openEdges ea) j (fun x => partitionCoarse C u x - a)
          (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x)
        have h3 := clusterCubeL2_le_cubeL2 (openEdges ea) j (fun y => partitionCoarse C u y - a)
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
    have hHA := harmonicApproximation_of_cubes (f := partitionCoarse C u)
      (Γ := clusterCubeOsc C u) (clusterCubeOsc_nonneg C u) hL hLd hA hC₁ hK₂ hα hX₀X hsX hB0
      (fun m hm hmR => (hest R u hu m hm hmR).1) H2 H3
    refine hHA.mono_E (by linarith) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKL hI0) hR0.le
  · intro r hr hrA
    exact coarseComparison_of_cubeEstimates hd C u hLd hA hK₂ hK2 (hX₀X.trans hr)
      (hX1.trans hr) (by rw [le_div_iff₀ hA0] at hrA; linarith) hsub hgeo
      (fun j hj hjR => (hest R u hu j hj hjR).2.1)
  · intro r hr hrA a
    exact coarseBound_of_cubeEstimates C u hLd hA hK₃ hK3 (hX₀X.trans hr) (hX1.trans hr)
      (hXd.trans hr) (by rw [le_div_iff₀ hA0] at hrA; linarith) hsub
      (fun j hj hjR => (hest R u hu j hj hjR).2.2) a

end Rigidity.Conductance
