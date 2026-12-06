import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect

/-!
# The expected defect of the maximizers of `ν`, with conductances

Lemma 5.4 of Armstrong and Dario (AD18.tex Section 5) for `ν`, the expectation of the defect
`envCubeNuDefect` of the maximizers of `ν` over subcubes, uniformly in the law
(`exists_lintegral_envCubeNuDefect_le_unif`) and for a given law
(`exists_lintegral_envCubeNuDefect_le`); split off from `CubeNuEnergyDefect` for length.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The expected defect of `ν`, uniformly** (Lemma 5.4): `C` is chosen before `P₀`. -/
theorem exists_lintegral_envCubeNuDefect_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U V : TriadicCube d) (p : Fin d → ℝ), V.scale ≤ U.scale →
      ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U V.scale p)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (U.latticeVolume *
          (∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) -
            ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) +
              C * (∑ i, |p i|) ^ 2 / √3 ^ V.scale)) := by
  obtain ⟨C, hC, herr⟩ := exists_exceptional_error_le hd
    (prob := prob) hpc
  refine ⟨3 ^ d / 2 * C, by positivity, fun P₀ h hp U V p hn => ?_⟩
  subst hp
  haveI := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set n := V.scale
  set t := √3 ^ n with ht
  have ht0 : 0 < t := by positivity
  have hd0 : 0 < d := by omega
  have hvol := U.latticeVolume_pos
  have hmeas : ∀ x, MeasurableSet {a : Environment d lam | ExceptionalMajorant (openEdges a) n x} :=
    fun x => (measurableSet_exceptionalMajorant n x).preimage measurable_openEdges
  obtain ⟨G', hG'⟩ : ∃ G' : Environment d lam → ℝ, G' = fun a => ∑ x ∈ U.toIntegerCube.vertices,
      {a | ExceptionalMajorant (openEdges a) n x}.indicator 1 a := ⟨_, rfl⟩
  have hInd : ∀ x, Integrable ({a : Environment d lam |
      ExceptionalMajorant (openEdges a) n x}.indicator (1 : Environment d lam → ℝ)) μ := fun x =>
    (integrable_const (1 : ℝ)).indicator (hmeas x)
  have hGint : Integrable G' μ := by
    rw [hG']
    exact integrable_finsetSum _ fun x _ => hInd x
  have hGval : ∫ a, G' a ∂μ = ∑ x ∈ U.toIntegerCube.vertices,
      (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal := by
    rw [hG']
    beta_reduce
    rw [integral_finsetSum _ fun x _ => hInd x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_one (hmeas x), measureReal_def, environmentLaw_exceptionalMajorant]
  have hK0 : 0 ≤ 3 ^ d / 2 * (∑ i, |p i|) ^ 2 := by positivity
  set g : Environment d lam → ℝ := fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
        (t * G' a + U.latticeVolume / t) - envCubeNu a U p * U.latticeVolume with hg
  have hpoint : ∀ᵐ a ∂μ, envCubeNuDefect a U n p ≤ g a := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    have h1 := envCubeNuDefect_add_le hd0 hP hn p ht0
    have hGle : subcubeExceptionalCount (openEdges a) U n ≤ G' a := by
      have e : ∑ x ∈ U.toIntegerCube.vertices,
          {a | ExceptionalMajorant (openEdges a) n x}.indicator 1 a =
          ((U.toIntegerCube.vertices.filter fun x => ExceptionalMajorant (openEdges a) n x).card :
            ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
        split_ifs <;> simp
      rw [hG']
      beta_reduce
      rw [subcubeExceptionalCount, e]
      exact_mod_cast Finset.card_le_card fun x hx => by
        obtain ⟨hxC, hxe⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_filter _ hxC,
          exceptionalMajorant_of_isSubcubeExceptional hP hxe⟩
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGle ht0.le) hK0
    simp only [hg]
    nlinarith
  have hint_s : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
      envCubeNu a (triadicCubeAt n x) p) μ :=
    integrable_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p
  have hint_G : Integrable (fun a => 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
      (t * G' a + U.latticeVolume / t)) μ :=
    ((hGint.const_mul t).add (integrable_const _)).const_mul _
  have hint_U : Integrable (fun a => envCubeNu a U p * U.latticeVolume) μ :=
    (integrable_envCubeNu h.carried U p).mul_const _
  have hint_g : Integrable g μ := (hint_s.add hint_G).sub hint_U
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hpoint] with a ha
    exact (envCubeNuDefect_nonneg a U n p).trans ha
  have hS : ∫ a, ∑ x ∈ U.toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p ∂μ =
      U.latticeVolume * ∫ a, envCubeNu a V p ∂μ := by
    rw [integral_finsetSum _ fun x _ => integrable_envCubeNu h.carried _ p,
      Finset.sum_congr rfl fun x _ => integral_envCubeNu_eq_of_scale_eq h.carried
        (scale_triadicCubeAt n x).symm p, Finset.sum_const, nsmul_eq_mul,
      U.card_toIntegerCube_vertices]
  have hGs : Integrable (fun a => t * G' a) μ := hGint.const_mul t
  have hG : ∫ a, 3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * G' a + U.latticeVolume / t) ∂μ =
      3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / t) := by
    rw [integral_const_mul, integral_add hGs (integrable_const _), integral_const_mul, hGval,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hgval : ∫ a, g a ∂μ = U.latticeVolume * ∫ a, envCubeNu a V p ∂μ +
      3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
        (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
          U.latticeVolume / t) -
      (∫ a, envCubeNu a U p ∂μ) * U.latticeVolume := by
    have hint_sG : Integrable (fun a => ∑ x ∈ U.toIntegerCube.vertices,
        envCubeNu a (triadicCubeAt n x) p + 3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
          (t * G' a + U.latticeVolume / t)) μ := hint_s.add hint_G
    simp only [hg]
    rw [integral_sub hint_sG hint_U, integral_add hint_s hint_G, hS, hG, integral_mul_const]
  have hbound := herr U n hn
  calc ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U n p) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ :=
        lintegral_mono_ae (hpoint.mono fun a ha => ENNReal.ofReal_le_ofReal ha)
    _ = ENNReal.ofReal (∫ a, g a ∂μ) := (ofReal_integral_eq_lintegral_ofReal hint_g hg0).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hgval]
        have hK := mul_le_mul_of_nonneg_left hbound hK0
        have e1 : 3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (t * ∑ x ∈ U.toIntegerCube.vertices,
            (latticeBondLaw d (openProbability P₀) {ω | ExceptionalMajorant ω n x}).toReal +
              U.latticeVolume / t) =
            U.latticeVolume * (3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
              (t * (∑ x ∈ U.toIntegerCube.vertices,
                (latticeBondLaw d (openProbability P₀)
                  {ω | ExceptionalMajorant ω n x}).toReal) / U.latticeVolume + 1 / t)) := by
          field_simp
        have e2 : U.latticeVolume * (3 ^ d / 2 * (∑ i, |p i|) ^ 2 * (C / t)) =
            U.latticeVolume * (3 ^ d / 2 * C * (∑ i, |p i|) ^ 2 / t) := by ring
        rw [e1]
        have := mul_le_mul_of_nonneg_left hK hvol.le
        rw [e2] at this
        nlinarith

/-- **Lemma 5.4 of Armstrong and Dario for `ν` with conductances** (display (5.10), second term,
before summing the increments), in every dimension `d ≥ 2`: for triadic cubes `V`, `U` with
`n = V.scale ≤ U.scale`,
`E[D^ν_n(U, p)] ≤ |U| (E[ν(V, p)] - E[ν(U, p)] + C |p|₁² / 3^{n/2})`;
the constant `C` carries the factor `3^d/2` of `envCubeNuDefect_add_le`. -/
theorem exists_lintegral_envCubeNuDefect_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V : TriadicCube d) (p : Fin d → ℝ), V.scale ≤ U.scale →
      ∫⁻ a, ENNReal.ofReal (envCubeNuDefect a U V.scale p)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (U.latticeVolume *
          (∫ a, envCubeNu a V p ∂(environmentLaw d lam P₀ h.carried) -
            ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ h.carried) +
              C * (∑ i, |p i|) ^ 2 / √3 ^ V.scale)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_envCubeNuDefect_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
