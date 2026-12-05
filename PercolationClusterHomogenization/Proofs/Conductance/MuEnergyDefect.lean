import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuStationary
import PercolationClusterHomogenization.Proofs.Conductance.UniformMomentsEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuEnergyDefect

/-!
# Lemma 5.4 of Armstrong and Dario for `μ`, with conductances

The weighted analogue of `Proofs/Cluster/GeneralMuEnergyDefect.lean`. For a resolved triadic cube
`U` and `n ≤` the scale of `U`, let `u` be a minimizer of `μ(U, q)` (`envCubeMuMinimizer`) and
`u_V` the minimizer of `μ(V, q)` for each resolved subcube `V` of scale `n`. The quantity

`D^μ_n(U, q) = ∑_V B_{a,V}(u|_V - u_V, u|_V - u_V) / 2`

(`envCubeMuDefect`, zero off the event that the partition exists and resolves `U`) is the weighted
energy of the differences on the clusters of the subcubes. By the second variation
(`sum_envForm_sub_add_sum_envCubeMu_subcubes_le`, display (5.11)) and the bound of the coarse
pairing of `u` over the exceptional edges (`envExceptionalPairing_le`), on the partition event,

`D^μ_n(U, q) + ∑_{x ∈ U} 1{V(x) res} μ(V(x), q) - |U| μ(U, q) ≤ K |q|₁² (t A + B / t) / 2`

with `K = envMuSubaddConst d lam` (`envCubeMuDefect_add_sum_sub_le`). With `t = 3^{-n/4}` the
expectation of the right side is the unit one transported through `openEdges`
(`exists_integral_envSubaddBound_le`), and by the approximate stationarity of `E[-μ]`
(`exists_integral_neg_envCubeMu_le_of_scale_eq`), for triadic cubes `W`, `U` with
`n = W.scale ≤ U.scale`,

`E[D^μ_n(U, q)] ≤ |U| (E[-μ(W, q)] - E[-μ(U, q)] + C |q|₁² (3^{-n/4} + exp(-c 3ⁿ)))`

(`exists_lintegral_envCubeMuDefect_le`). The statements are the unit ones with ω := `openEdges a`,
the energy `B_a`, and `h : SourceAssumptions d lam P₀`. The only change of constants is the
factor `λ⁻²` of `envMuSubaddConst d lam` in place of the unit `muSubaddConst d` (the two factors
`λ⁻¹` of `envForm_envCubeMu_minimizer_le` and `lam_mul_cubeForm_le_envForm`), which enters `C`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The coarse pairing of a minimizer of `μ` over the exceptional edges with conductances** is
at most `K |q|₁² (t ∑_{z ∈ U} size(z)^{2d-2} + t⁻¹ ∑_{z ∈ U} size(z)^{2d} 1{z exceptional}) / 2`
for every `t > 0`, with `K = envMuSubaddConst d lam`; the argument of
`sum_envCubeMu_subcubes_sub_le` for an arbitrary minimizer `u`. -/
theorem envExceptionalPairing_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (n : ℕ) (q : Fin d → ℝ)
    {u : CubeFun (openEdges a) U} (hu : u ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U q w) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
      (if x + LatticeProb.unit i ∈ U.toIntegerCube.vertices ∧
          ¬ (PartitionResolved (openEdges a) (triadicCubeAt n x) ∧
            x + LatticeProb.unit i ∈ (triadicCubeAt n x).toIntegerCube.vertices) then
        q i * (cubeCoarsen (openEdges a) U u (x + LatticeProb.unit i) -
          cubeCoarsen (openEdges a) U u x) else 0) ≤
      envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * ∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) +
          (∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
              (if ExceptionalMajorant (openEdges a) n z then 1 else 0)) / t) / 2 := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 hlam.le
  have hQ0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0 : 0 ≤ ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hSF0 : 0 ≤ ∑ z ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
        (if ExceptionalMajorant (openEdges a) n z then 1 else 0) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  have herr := exceptional_error_le hd hP hU n q u
  have hvN0 : 0 ≤ ∑ z ∈ crossingClusterVertices (openEdges a) U,
      vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
        (cubeExtend (openEdges a) U u) z * exceptionalEdgeCount (openEdges a) U n z :=
    Finset.sum_nonneg fun z _ =>
      mul_nonneg (vertexVariation_nonneg _ _ _ _) (exceptionalEdgeCount_nonneg _ _ _)
  by_cases hQz : ∑ i, |q i| = 0
  · rw [hQz, zero_mul] at herr
    have h0 : envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * ∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) +
          (∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
              (if ExceptionalMajorant (openEdges a) n z then 1 else 0)) / t) / 2 = 0 := by
      rw [hQz]
      ring
    linarith
  have hQpos : 0 < ∑ i, |q i| := lt_of_le_of_ne hQ0 (Ne.symm hQz)
  have hB : envForm a (crossingClusterVertices (openEdges a) U) u u ≤
      2 * d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
        ∑ z ∈ U.toIntegerCube.vertices,
          ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) := by
    have h := envForm_envCubeMu_minimizer_le hd hP hU q hu hvar
    rw [div_le_div_iff_of_pos_right U.latticeVolume_pos] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity
  have hv2 := sum_vertexVariation_sq_le_envForm a u
  have hN2 := sum_exceptionalEdgeCount_sq_le hP U n
  have hτ : 0 < t / ∑ i, |q i| := div_pos ht hQpos
  have hY : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
        (cubeExtend (openEdges a) U u) z * exceptionalEdgeCount (openEdges a) U n z ≤
      (t / (∑ i, |q i|) * ∑ z ∈ crossingClusterVertices (openEdges a) U,
          vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
            (cubeExtend (openEdges a) U u) z ^ 2 +
        (∑ z ∈ crossingClusterVertices (openEdges a) U,
          exceptionalEdgeCount (openEdges a) U n z ^ 2) / (t / ∑ i, |q i|)) / 2 := by
    have h : ∑ z ∈ crossingClusterVertices (openEdges a) U, 2 *
        (vertexVariation (openEdges a) (crossingClusterVertices (openEdges a) U)
          (cubeExtend (openEdges a) U u) z * exceptionalEdgeCount (openEdges a) U n z) ≤
        ∑ z ∈ crossingClusterVertices (openEdges a) U,
          (t / (∑ i, |q i|) * vertexVariation (openEdges a)
            (crossingClusterVertices (openEdges a) U) (cubeExtend (openEdges a) U u) z ^ 2 +
          exceptionalEdgeCount (openEdges a) U n z ^ 2 / (t / ∑ i, |q i|)) :=
      Finset.sum_le_sum fun z _ => two_mul_mul_le_add_div hτ _ _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h
    linarith
  have hV := hv2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hli)
    (by positivity : (0 : ℝ) ≤ 4 * d))
  have hfin := mul_le_envMuSubaddConst_mul_of_young_bound d lam hQpos ht hS0 hSF0 hY hV hN2
  linarith [herr, hfin]


/-- A minimizer of `μ(U, q)` for the environment `a`, on the partition event and for a resolved
cube (zero otherwise). -/
noncomputable def envCubeMuMinimizer (a : Environment d lam) (U : TriadicCube d)
    (q : Fin d → ℝ) : CubeFun (openEdges a) U :=
  if h : 0 < d ∧ PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
    (exists_envCubeMu_minimizer h.1 h.2.1 h.2.2 q).choose
  else 0

theorem envCubeMuMinimizer_spec (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    envCubeMuMinimizer a U q ∈ envCubeHarmonic a U ∧ ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w (envCubeMuMinimizer a U q) =
        cubeCoarsePairing (openEdges a) U q w := by
  have h : 0 < d ∧ PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U :=
    ⟨hd, hP, hU⟩
  rw [envCubeMuMinimizer, dif_pos h]
  exact ⟨(exists_envCubeMu_minimizer h.1 h.2.1 h.2.2 q).choose_spec.1,
    (exists_envCubeMu_minimizer h.1 h.2.1 h.2.2 q).choose_spec.2.1⟩

/-- The weighted energy `D^μ_n(U, q)` of the differences between the minimizer of `μ(U, q)` and
the minimizers on the resolved subcubes of scale `n` (zero off the event that the partition exists
and resolves `U`). -/
noncomputable def envCubeMuDefect (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (q : Fin d → ℝ) : ℝ :=
  if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
    ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
      envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
        (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q) / 2
  else 0

theorem envCubeMuDefect_nonneg (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (q : Fin d → ℝ) : 0 ≤ envCubeMuDefect a U n q := by
  unfold envCubeMuDefect
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => div_nonneg (envForm_self_nonneg _ _ _) (by norm_num)
  · exact le_rfl

/-- **Deterministic form of Lemma 5.4 for `μ` with conductances** (display (5.11) with the error
of (4.32)), with `K = envMuSubaddConst d lam`. -/
theorem envCubeMuDefect_add_sum_sub_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {n : ℕ} (hn : n ≤ U.scale) (q : Fin d → ℝ)
    {t : ℝ} (ht : 0 < t) :
    envCubeMuDefect a U n q + (∑ x ∈ U.toIntegerCube.vertices,
        (if PartitionResolved (openEdges a) (triadicCubeAt n x)
          then envCubeMu a (triadicCubeAt n x) q else 0) -
        envCubeMu a U q * U.latticeVolume) ≤
      envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * ∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) +
          (∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
              (if ExceptionalMajorant (openEdges a) n z then 1 else 0)) / t) / 2 := by
  obtain ⟨hu, hvar⟩ := envCubeMuMinimizer_spec hd hP hU q
  have h := sum_envForm_sub_add_sum_envCubeMu_subcubes_le hd hP hU hn q hu hvar
    (fun V => envCubeMuMinimizer a V q)
    (fun V hV => envCubeMuMinimizer_spec hd hP (mem_resolvedSubcubesAt.1 hV).2 q)
  have he := envExceptionalPairing_le hd hP hU n q hu hvar ht
  rw [envCubeMuDefect, if_pos ⟨hP, hU⟩]
  linarith

/-- **The expected subadditivity bound under the environment law, uniformly**: `C` is chosen before `P₀`. -/
theorem exists_integral_envSubaddBound_le_unif [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale →
      Integrable (fun a : Environment d lam => 1 / √(√((3 : ℝ) ^ n)) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) U.toIntegerCube.vertices n / (1 / √(√((3 : ℝ) ^ n))))
        (environmentLaw d lam P₀ h.carried) ∧
      ∫ a, (1 / √(√((3 : ℝ) ^ n)) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) U.toIntegerCube.vertices n / (1 / √(√((3 : ℝ) ^ n))))
          ∂(environmentLaw d lam P₀ h.carried) ≤
        C * U.latticeVolume / √(√((3 : ℝ) ^ n)) := by
  obtain ⟨C, hC, hbd⟩ := exists_integral_subaddBound_le hd
    (p := prob) hpc
  refine ⟨C, hC, fun P₀ h hp U n hn => ?_⟩
  subst hp
  obtain ⟨hI, hle⟩ := hbd U n hn
  exact ⟨integrable_comp_openEdges h hI, (integral_comp_openEdges h hI).trans_le hle⟩

/-- **The expected subadditivity bound** with `t = 3^{-n/4}` under the environment law:
`E[t A + B / t] ≤ C |U| 3^{-n/4}`, `A = ∑_{z ∈ U} size(z)^{2d-2}`,
`B = ∑_{z ∈ U} size(z)^{2d} 1{z exceptional}`; the unit bound transported through `openEdges`. -/
theorem exists_integral_envSubaddBound_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale →
      Integrable (fun a : Environment d lam => 1 / √(√((3 : ℝ) ^ n)) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * (d - 1)) +
        exceptionalSizeSum (openEdges a) U.toIntegerCube.vertices n / (1 / √(√((3 : ℝ) ^ n))))
        (environmentLaw d lam P₀ h.carried) ∧
      ∫ a, (1 / √(√((3 : ℝ) ^ n)) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) U.toIntegerCube.vertices n / (1 / √(√((3 : ℝ) ^ n))))
          ∂(environmentLaw d lam P₀ h.carried) ≤
        C * U.latticeVolume / √(√((3 : ℝ) ^ n)) := by
  obtain ⟨C, hC, H⟩ := exists_integral_envSubaddBound_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, H P₀ h rfl⟩


/-- **Approximate stationarity of `E[-μ]`, uniformly**: `C` and `c` are chosen before `P₀`. -/
theorem exists_integral_neg_envCubeMu_le_of_scale_eq_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ 
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V W : TriadicCube d), V.scale = W.scale →
      ∀ q : Fin d → ℝ,
      ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) W then
          -envCubeMu a W q else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          -envCubeMu a V q else 0) ∂(environmentLaw d lam P₀ h.carried) +
          C * ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hst⟩ := exists_lintegral_neg_envCubeMu_le_of_scale_eq_unif hd hpc
  obtain ⟨C', -, hb⟩ := exists_lintegral_neg_envCubeMu_le_unif hd hpc
  refine ⟨C.toReal, ENNReal.toReal_nonneg, c, hc, fun P₀ h hp V W hVW q => ?_⟩
  subst hp
  have hst := hst P₀ h rfl
  have hb := hb P₀ h rfl
  rw [integral_neg_envCubeMu_indicator_eq_toReal h, integral_neg_envCubeMu_indicator_eq_toReal h]
  have hV : ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb V q)
  have hX : C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) ≠ ∞ :=
    ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hV, hX⟩) (hst V W hVW q)
  rw [ENNReal.toReal_add hV hX, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h1
  exact h1

/-- **Approximate stationarity of `E[-μ]` with conductances** across cubes of the same scale, for
the real expectations on the event that the partition exists and resolves the cube. -/
theorem exists_integral_neg_envCubeMu_le_of_scale_eq [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (V W : TriadicCube d), V.scale = W.scale →
      ∀ q : Fin d → ℝ,
      ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) W then
          -envCubeMu a W q else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          -envCubeMu a V q else 0) ∂(environmentLaw d lam P₀ h.carried) +
          C * ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, H⟩ := exists_integral_neg_envCubeMu_le_of_scale_eq_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, c, hc, H P₀ h rfl⟩


/-- On the partition event, the bound of `envExceptionalPairing_le` in terms of the partition sizes
`size(z) = 3^{scale of □_𝒫(z)}`. -/
theorem envSubaddBound_eq {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    (U : TriadicCube d) (n : ℕ) (q : Fin d → ℝ) (t : ℝ) :
    envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * ∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) +
          (∑ z ∈ U.toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * d) *
              (if ExceptionalMajorant (openEdges a) n z then 1 else 0)) / t) / 2 =
      envMuSubaddConst d lam * (∑ i, |q i|) ^ 2 *
        (t * partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * (d - 1)) +
          exceptionalSizeSum (openEdges a) U.toIntegerCube.vertices n / t) / 2 := by
  unfold partitionSizeSum exceptionalSizeSum
  congr 4
  · exact Finset.sum_congr rfl fun z _ => by rw [stoppingSize_goodCubes_eq hP z]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [stoppingSize_goodCubes_eq hP z]
    by_cases hz : ExceptionalMajorant (openEdges a) n z
    · rw [if_pos hz, Set.indicator_of_mem
        (show openEdges a ∈ {ω' | ExceptionalMajorant ω' n z} from hz), Pi.one_apply]
    · rw [if_neg hz, Set.indicator_of_notMem
        (show openEdges a ∉ {ω' | ExceptionalMajorant ω' n z} from hz)]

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
  obtain ⟨C, hC, c, hc, H⟩ := exists_lintegral_envCubeMuDefect_le_unif (lam := lam) h.two_le h.supercritical
  exact ⟨C, hC, c, hc, H P₀ h rfl⟩


end Rigidity.Conductance
