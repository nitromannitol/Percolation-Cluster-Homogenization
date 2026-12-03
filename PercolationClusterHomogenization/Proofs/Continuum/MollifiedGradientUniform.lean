import PercolationClusterHomogenization.Proofs.Continuum.MollifiedGradientSingleMoment

/-!
# Uniform exponent bound for the mollified gradient

A single partition moment and a constant uniform in the exponent control the
normalized continuum gradient norm.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical

namespace Rigidity.Continuum

/-- A single sufficiently high partition moment gives the gradient estimate
uniformly over the exponent interval of Lemma 6.4. -/
theorem exists_normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment
    {d : ℕ} (hd : 0 < d) {p H : ℝ} (hp : 2 < p) (hH : 1 ≤ H) (ρ : CellKernel d) :
    let q := (p + 2) / 2
    let τ := q * d * (p / (p - q)) + d
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (m : ℕ)
      (hU : PartitionResolved ω (originCube d m)) (u : Vertex d → ℝ)
      (_hmoment : (∑ x ∈ (originCube d m).toIntegerCube.vertices,
        ((3 : ℝ) ^ (partitionCube ω x).scale) ^ τ) / ((3 : ℝ) ^ m) ^ d ≤ H)
      {s : ℝ}, 2 ≤ s → s ≤ q →
      let D := (originCube d m).toIntegerCube.vertices
      let w := cellMollification D (cubeDatum hd hP m hU u) ρ.toFun
      IntegrableOn (fun y => ‖gradient w y‖ ^ s) (closedCube m) ∧
        ((∫ y in closedCube m, ‖gradient w y‖ ^ s) / ((3 : ℝ) ^ m) ^ d) ^ (1 / s) ≤
          K * cubeGradNorm ω m p u := by
  dsimp only
  let q := (p + 2) / 2
  let I : Set ℝ := Set.Icc 2 q
  let F (s : ℝ) := ρ.gradientSup ^ s * ((3 : ℝ) ^ d) ^ (s - 1) * (3 : ℝ) ^ d *
    (2 * (2 * (d : ℝ)) ^ (s - 1)) * cubeDatumConst d s p H
  have hpos (s : ℝ) (hs : s ∈ I) : 0 < s := by
    have h := hs.1
    linarith
  have hsub (s : ℝ) (hs : s ∈ I) : 0 < s - 1 := by
    have h := hs.1
    linarith
  have hpow (a : ℝ) : ContinuousOn (fun s : ℝ => a ^ s) I :=
    continuousOn_const.rpow continuousOn_id (fun s hs => Or.inr (hpos s hs))
  have hpowSub (a : ℝ) : ContinuousOn (fun s : ℝ => a ^ (s - 1)) I :=
    continuousOn_const.rpow (continuousOn_id.sub continuousOn_const)
      (fun s hs => Or.inr (hsub s hs))
  have hhalf : ContinuousOn (fun s : ℝ => (2 : ℝ) ^ (s / 2)) I :=
    continuousOn_const.rpow (continuousOn_id.div_const 2)
      (fun s hs => Or.inr (by have h := hpos s hs; positivity))
  have hHne : H ≠ 0 := by linarith
  have hH7ne : (7 : ℝ) ^ d * H ≠ 0 := by positivity
  have hexp : ContinuousOn (fun s : ℝ => 1 - s / p) I := by fun_prop
  have hHpow : ContinuousOn (fun s : ℝ => H ^ (1 - s / p)) I :=
    continuousOn_const.rpow hexp (fun _ _ => Or.inl hHne)
  have hH7pow : ContinuousOn (fun s : ℝ => ((7 : ℝ) ^ d * H) ^ (1 - s / p)) I :=
    continuousOn_const.rpow hexp (fun _ _ => Or.inl hH7ne)
  have hdatum : ContinuousOn (fun s : ℝ => cubeDatumConst d s p H) I := by
    unfold cubeDatumConst
    exact (hpowSub 3).mul
      ((((continuousOn_const.mul hhalf).mul (hpow (cubeConstThree d))).mul hHpow).add
        (((continuousOn_const.mul (hpow (cubeConstTwo d))).mul hH7pow)))
  have hF : ContinuousOn F I := by
    dsimp only [F]
    exact (((((hpow ρ.gradientSup).mul (hpowSub ((3 : ℝ) ^ d))).mul continuousOn_const).mul
      (continuousOn_const.mul (hpowSub (2 * (d : ℝ))))).mul hdatum)
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hF
  let K := max 1 A
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, ?_⟩
  intro ω hP m hU u hmoment s hs hsq
  have hsI : s ∈ I := ⟨hs, hsq⟩
  have hFK : F s ≤ K := (hA ⟨s, hsI, rfl⟩).trans (le_max_right _ _)
  have h2 := cubeConstTwo_nonneg d
  have h3 := cubeConstThree_nonneg d
  have hH0 : 0 ≤ H := by linarith
  have hρ := ρ.gradientSup_nonneg
  have hF0 : 0 ≤ F s := by dsimp [F, cubeDatumConst]; positivity
  have hs0 : 0 < s := hpos s hsI
  have hroot : F s ^ (1 / s) ≤ K := by
    refine (Real.rpow_le_rpow hF0 hFK (by positivity)).trans ?_
    exact Real.rpow_le_self_of_one_le hK (div_le_one₀ hs0 |>.2 (by linarith))
  have ⟨hi, hbound⟩ :=
    normalized_gradient_mollifiedCubeDatum_le_of_partitionMoment hd hP hU u ρ hp hH hmoment hs hsq
  exact ⟨hi, hbound.trans (mul_le_mul_of_nonneg_right hroot (cubeGradNorm_nonneg _ _ _ _))⟩

end Rigidity.Continuum
