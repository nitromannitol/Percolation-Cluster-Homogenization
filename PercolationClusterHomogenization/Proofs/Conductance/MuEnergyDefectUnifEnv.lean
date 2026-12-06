import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect

/-!
# The expected defect of the minimizers of `μ`, with conductances

Lemma 5.4 of Armstrong and Dario (AD18.tex Section 5) for `μ`, the expectation of the defect
`envCubeMuDefect` of the minimizers of `μ` over subcubes, uniformly in the law
(`exists_lintegral_envCubeMuDefect_le_unif`) and for a given law
(`exists_lintegral_envCubeMuDefect_le`); split off from `MuEnergyDefect` for length.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The expected defect of `μ`, uniformly** (Lemma 5.4): `C` and `c` are chosen before `P₀`. -/
theorem exists_lintegral_envCubeMuDefect_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U W : TriadicCube d) (q : Fin d → ℝ),
      W.scale ≤ U.scale →
      ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a U W.scale q)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (U.latticeVolume *
          (∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) W then
              -envCubeMu a W q else 0) ∂(environmentLaw d lam P₀ h.carried) -
            ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
              -envCubeMu a U q else 0) ∂(environmentLaw d lam P₀ h.carried) +
            C * (∑ i, |q i|) ^ 2 *
              (1 / √(√((3 : ℝ) ^ W.scale)) + Real.exp (-c * (3 : ℝ) ^ W.scale)))) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_envSubaddBound_le_unif hd hpc
  obtain ⟨Cs, hCs, c, hc, hstat⟩ := exists_integral_neg_envCubeMu_le_of_scale_eq_unif hd hpc
  have hK0 : 0 ≤ envMuSubaddConst d lam := envMuSubaddConst_nonneg d lam
  refine ⟨envMuSubaddConst d lam * C₀ / 2 + Cs,
    add_nonneg (div_nonneg (mul_nonneg hK0 hC₀) zero_le_two) hCs, c, hc, fun P₀ h hp U W q hn => ?_⟩
  subst hp
  have hbd := hbd P₀ h rfl
  have hstat := hstat P₀ h rfl
  obtain ⟨hBint, hBle⟩ := hbd U W.scale hn
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set n := W.scale with hndef
  set S := U.toIntegerCube.vertices with hS
  set t : ℝ := 1 / √(√((3 : ℝ) ^ n)) with ht
  have ht0 : 0 < t := by positivity
  have hQs0 : 0 ≤ (∑ i, |q i|) ^ 2 := by positivity
  have hvol := U.latticeVolume_pos
  set f : TriadicCube d → Environment d lam → ℝ := fun V a =>
    if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      -envCubeMu a V q else 0 with hf
  have hf0 : ∀ V a, 0 ≤ f V a := fun V a => by
    simp only [hf]
    split_ifs with hh
    · exact neg_nonneg.2 (envCubeMu_nonpos hd0 hh.1 hh.2 q)
    · exact le_rfl
  have hfint : ∀ V, Integrable (f V) μ := fun V => integrable_neg_envCubeMu_indicator h V q
  have hpoint : ∀ a, envCubeMuDefect a U n q ≤
      envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
          (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
              exceptionalSizeSum (openEdges a) S n / t) / 2 +
        ∑ x ∈ S, f (triadicCubeAt n x) a - U.latticeVolume * f U a := by
    intro a
    have hA0 : 0 ≤ partitionSizeSum (openEdges a) S (2 * (d - 1)) := Finset.sum_nonneg fun z _ =>
      pow_nonneg (stoppingSize_goodCubes_nonneg (openEdges a) z) _
    have hB0 : 0 ≤ exceptionalSizeSum (openEdges a) S n := Finset.sum_nonneg fun z _ =>
      mul_nonneg (pow_nonneg (stoppingSize_goodCubes_nonneg (openEdges a) z) _)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hbnd0 : 0 ≤ envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
            exceptionalSizeSum (openEdges a) S n / t) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hK0 hQs0)
        (add_nonneg (mul_nonneg ht0.le hA0) (div_nonneg hB0 ht0.le))) zero_le_two
    have hsum0 : 0 ≤ ∑ x ∈ S, f (triadicCubeAt n x) a := Finset.sum_nonneg fun x _ => hf0 _ _
    by_cases hh : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
    · have h1 := envCubeMuDefect_add_sum_sub_le hd0 hh.1 hh.2 hn q ht0
      rw [envSubaddBound_eq hh.1] at h1
      have h2 : ∑ x ∈ S, (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
          envCubeMu a (triadicCubeAt n x) q else 0) = -∑ x ∈ S, f (triadicCubeAt n x) a := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hf, hh.1, true_and]
        split_ifs <;> ring
      have h3 : f U a = -envCubeMu a U q := by simp only [hf, if_pos hh]
      rw [h2] at h1
      rw [h3]
      linarith
    · have h0 : envCubeMuDefect a U n q = 0 := by rw [envCubeMuDefect, if_neg hh]
      have h3 : f U a = 0 := by simp only [hf, if_neg hh]
      rw [h0, h3]
      linarith
  have hint1 : Integrable (fun a => envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
      (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) S n / t) / 2) μ :=
    (hBint.const_mul _).div_const 2
  have hint2 : Integrable (fun a => ∑ x ∈ S, f (triadicCubeAt n x) a) μ :=
    integrable_finsetSum _ fun x _ => hfint _
  have hint3 : Integrable (fun a => U.latticeVolume * f U a) μ := (hfint U).const_mul _
  have hint12 : Integrable (fun a => envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
      (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) S n / t) / 2 +
        ∑ x ∈ S, f (triadicCubeAt n x) a) μ := hint1.add hint2
  have hgint : Integrable (fun a => envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
      (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) S n / t) / 2 +
        ∑ x ∈ S, f (triadicCubeAt n x) a - U.latticeVolume * f U a) μ := hint12.sub hint3
  have hgval : ∫ a, (envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
      (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) S n / t) / 2 +
        ∑ x ∈ S, f (triadicCubeAt n x) a - U.latticeVolume * f U a) ∂μ =
      envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (∫ a, (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
            exceptionalSizeSum (openEdges a) S n / t) ∂μ) / 2 +
        ∑ x ∈ S, ∫ a, f (triadicCubeAt n x) a ∂μ - U.latticeVolume * ∫ a, f U a ∂μ := by
    rw [integral_sub hint12 hint3, integral_add hint1 hint2, integral_div, integral_const_mul,
      integral_finsetSum _ fun x _ => hfint _, integral_const_mul]
  have hsum : ∑ x ∈ S, ∫ a, f (triadicCubeAt n x) a ∂μ ≤
      U.latticeVolume * (∫ a, f W a ∂μ +
        Cs * ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ n))) := by
    calc ∑ x ∈ S, ∫ a, f (triadicCubeAt n x) a ∂μ ≤ ∑ x ∈ S, (∫ a, f W a ∂μ +
          Cs * ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ n))) :=
          Finset.sum_le_sum fun x _ => hstat W (triadicCubeAt n x) (scale_triadicCubeAt n x).symm q
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hS, U.card_toIntegerCube_vertices]
  have hts : C₀ * U.latticeVolume / √(√((3 : ℝ) ^ n)) = C₀ * U.latticeVolume * t := by
    rw [ht]
    ring
  rw [hts] at hBle
  have hI := mul_le_mul_of_nonneg_left hBle
    (div_nonneg (mul_nonneg hK0 hQs0) zero_le_two)
  have he0 : 0 ≤ Real.exp (-c * (3 : ℝ) ^ n) := (Real.exp_pos _).le
  have k1 : 0 ≤ U.latticeVolume * (envMuSubaddConst d lam * C₀ / 2 * (∑ i, |q i|) ^ 2 *
      Real.exp (-c * (3 : ℝ) ^ n)) :=
    mul_nonneg hvol.le (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hK0 hC₀) zero_le_two) hQs0)
      he0)
  have k2 : 0 ≤ U.latticeVolume * (Cs * (∑ i, |q i|) ^ 2 * t) := by positivity
  have hg0 : ∀ a, 0 ≤ envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
      (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) S n / t) / 2 +
        ∑ x ∈ S, f (triadicCubeAt n x) a - U.latticeVolume * f U a := fun a =>
    (envCubeMuDefect_nonneg a U n q).trans (hpoint a)
  calc ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a U n q) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
          (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
              exceptionalSizeSum (openEdges a) S n / t) / 2 +
            ∑ x ∈ S, f (triadicCubeAt n x) a - U.latticeVolume * f U a) ∂μ :=
        lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hpoint a)
    _ = ENNReal.ofReal (∫ a, (envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
          (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
              exceptionalSizeSum (openEdges a) S n / t) / 2 +
            ∑ x ∈ S, f (triadicCubeAt n x) a - U.latticeVolume * f U a) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hg0)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hgval]
        have e1 : envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
            (∫ a, (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
                exceptionalSizeSum (openEdges a) S n / t) ∂μ) /
              2 = envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 / 2 *
            (∫ a, (t * partitionSizeSum (openEdges a) S (2 * (d - 1)) +
                exceptionalSizeSum (openEdges a) S n / t) ∂μ) :=
          by ring
        rw [e1]
        nlinarith

/-- **Lemma 5.4 of Armstrong and Dario for `μ` with conductances** (display (5.10), first term,
before summing the increments), in every dimension `d ≥ 2`: for triadic cubes `W`, `U` with
`n = W.scale ≤ U.scale`,
`E[D^μ_n(U, q)] ≤ |U| (E[-μ(W, q)] - E[-μ(U, q)] + C |q|₁² (3^{-n/4} + exp(-c 3ⁿ)))`, the
expectations of `-μ` being taken on the event that the partition exists and resolves the cube; the
constant `C` carries `K = envMuSubaddConst d lam`, i.e. the factor `λ⁻²`. -/
theorem exists_lintegral_envCubeMuDefect_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (U W : TriadicCube d) (q : Fin d → ℝ),
      W.scale ≤ U.scale →
      ∫⁻ a, ENNReal.ofReal (envCubeMuDefect a U W.scale q)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (U.latticeVolume *
          (∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) W then
              -envCubeMu a W q else 0) ∂(environmentLaw d lam P₀ h.carried) -
            ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
              -envCubeMu a U q else 0) ∂(environmentLaw d lam P₀ h.carried) +
            C * (∑ i, |q i|) ^ 2 *
              (1 / √(√((3 : ℝ) ^ W.scale)) + Real.exp (-c * (3 : ℝ) ^ W.scale)))) := by
  obtain ⟨C, hC, c, hc, H⟩ :=
    exists_lintegral_envCubeMuDefect_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, c, hc, H P₀ h rfl⟩

end Rigidity.Conductance
