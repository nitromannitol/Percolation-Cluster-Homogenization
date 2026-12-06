import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMeasurable
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuStationary

/-!
# Stationary versions of the weighted cube `μ` and approximate stationarity of its expectation

The weighted analogue of `Proofs/Cluster/GeneralMuStationary.lean`. For a triadic cube `V` of
scale `n` with centre `c`, the stationary version of `1{P, V res} (-μ(V, q))` is the same quantity
on the cube of scale `n` centred at the origin, evaluated at the environment translated by `-c`
(`envCubeMuStat`). It is measurable (`measurable_envCubeMuStat`, from
`measurable_envCubeMu_indicator`), its expectation under the environment law depends only on the
scale (`lintegral_envCubeMuStat_eq`, since `envTranslation` preserves the law), and on the event
`CubeStatGood (openEdges a) V` that the partition agrees with the capped partition at `V` and, after
the translation, at the origin it equals `1{P, V res} (-μ(V, q))` (`envCubeMuStat_eq_of_good`, by
the translation covariance `envCubeMu_envTranslation_of_partition`). The good event is a function
of the occupied edges, so it fails with probability at most `C exp(-c 3ⁿ)` under the environment
law, by the unit bound transported with `environmentLaw_map_openEdges`. Hence
`E[-μ(V, q); P, V res]` and `E[-μ(W, q); P, W res]` differ by at most `C |q|₁² exp(-c 3ⁿ)` for
cubes of the same scale (`exists_lintegral_neg_envCubeMu_le_of_scale_eq`).

The unit file builds the stationary version from the local version `μ_loc`, which is needed only for
the independence of the versions on cubes with disjoint local regions
(`indepFun_cubeMuStat`). The approximate stationarity does not use independence, so here the
stationary version is built directly from the indicator, and the independence is not ported. The
only change with respect to the unit constants is the factor `λ⁻¹` of `neg_envCubeMu_le` in the
deterministic bound `-μ(U, q) ≤ d C₃² λ⁻¹ |q|₁² |U|²`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- A deterministic bound for `-μ` on resolved cubes with conductances:
`-μ(U, q) ≤ d C₃² λ⁻¹ |q|₁² |U|²`. -/
theorem neg_envCubeMu_le_latticeVolume_sq (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    -envCubeMu a U q ≤ d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
      U.latticeVolume ^ 2 := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have h := neg_envCubeMu_le hd hP hU q
  have hvol := U.latticeVolume_pos
  set s : ℝ := (3 : ℝ) ^ U.scale with hs
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hterm : ∀ z ∈ crossingClusterVertices (openEdges a) U,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) ≤ s ^ (2 * (d - 1)) := by
    intro z hz
    have hzU : z ∈ U.vertices :=
      U.crossingCluster_subset (openEdges a) (mem_crossingClusterVertices.1 hz)
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hU z hzU)) _
  have hsum : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) ≤
        U.latticeVolume * s ^ (2 * (d - 1)) := by
    calc _ ≤ ∑ _z ∈ crossingClusterVertices (openEdges a) U, s ^ (2 * (d - 1)) :=
          Finset.sum_le_sum hterm
      _ = ((crossingClusterVertices (openEdges a) U).card : ℝ) * s ^ (2 * (d - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ U.latticeVolume * s ^ (2 * (d - 1)) :=
          mul_le_mul_of_nonneg_right (card_crossingClusterVertices_le U) (by positivity)
  have hpow : s ^ (2 * (d - 1)) ≤ U.latticeVolume ^ 2 := by
    have hv : U.latticeVolume ^ 2 = s ^ (2 * d) := by
      unfold TriadicCube.latticeVolume
      rw [← pow_mul, mul_comm d 2]
    rw [hv]
    exact pow_le_pow_right₀ hs1 (by omega)
  set K := (d : ℝ) * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  calc -envCubeMu a U q ≤ _ := h
    _ ≤ K * (U.latticeVolume * s ^ (2 * (d - 1))) / U.latticeVolume := by gcongr
    _ = K * s ^ (2 * (d - 1)) := by field_simp
    _ ≤ K * U.latticeVolume ^ 2 := mul_le_mul_of_nonneg_left hpow hK0

/-- The indicator `1{P, V res} (-μ(V, q))` is bounded by `d C₃² λ⁻¹ |q|₁² |V|²`. -/
theorem envCubeMu_indicator_le (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ)
    (a : Environment d lam) :
    (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      ENNReal.ofReal (-envCubeMu a V q) else 0) ≤
      ENNReal.ofReal (d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
        V.latticeVolume ^ 2) := by
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (neg_envCubeMu_le_latticeVolume_sq hd h.1 h.2 q)
  · exact zero_le

/-- The translations cancel: `envTranslation z (envTranslation (-z) a) = a`. -/
theorem envTranslation_envTranslation_neg (z : Vertex d) (a : Environment d lam) :
    envTranslation z (envTranslation (-z) a) = a := by
  funext e
  change a (bondTranslation (- -z) (bondTranslation (-z) e)) = a e
  rw [neg_neg, bondTranslation_add, add_neg_cancel, bondTranslation_zero]

/-- On the good events of `openEdges b` at `V` and of the translated environment at the translated
cube, `1{P, V res} (-μ(V, q))` moves with the translation. -/
theorem envCubeMu_indicator_shift_eq_of_good {V : TriadicCube d} {z : Vertex d}
    (hz : ∀ i, V.side ∣ z i) {b : Environment d lam} (hb : CubeLocalGood (openEdges b) V)
    (hb' : CubeLocalGood (openEdges (envTranslation z b)) (V.shift z)) (q : Fin d → ℝ) :
    (if PartitionEvent (openEdges (envTranslation z b)) ∧
        PartitionResolved (openEdges (envTranslation z b)) (V.shift z) then
      ENNReal.ofReal (-envCubeMu (envTranslation z b) (V.shift z) q) else 0) =
      if PartitionEvent (openEdges b) ∧ PartitionResolved (openEdges b) V then
        ENNReal.ofReal (-envCubeMu b V q) else 0 := by
  have hz' : ∀ i, (3 : ℤ) ^ V.scale ∣ z i := hz
  have hO : openEdges (envTranslation z b) = configurationTranslation z (openEdges b) := rfl
  have hpart : ∀ x ∈ V.vertices,
      partitionCube (configurationTranslation z (openEdges b)) (x + z) =
        (partitionCube (openEdges b) x).shift z := by
    intro x hx
    rw [← hO] at *
    rw [hO] at hb'
    rw [partitionCube_eq_cappedCube hb' ((TriadicCube.add_mem_shift_iff hz x).2 hx),
      partitionCube_eq_cappedCube hb hx]
    exact cappedCube_goodCubes_translation hz' (openEdges b) x
  by_cases hres : PartitionResolved (openEdges b) V
  · have hres' := (partitionResolved_shift_iff hz hpart).2 hres
    rw [if_pos ⟨hb'.1, by rw [hO]; exact hres'⟩, if_pos ⟨hb.1, hres⟩,
      envCubeMu_envTranslation_of_partition b hres hz hpart q]
  · have hres' : ¬ PartitionResolved (openEdges (envTranslation z b)) (V.shift z) := by
      rw [hO]
      exact fun h => hres ((partitionResolved_shift_iff hz hpart).1 h)
    rw [if_neg fun h => hres' h.2, if_neg fun h => hres h.2]

/-- **The stationary version of `-μ` with conductances**: the indicator
`1{P, V res} (-μ(V, q))` on the cube of the same scale centred at the origin, at the environment
translated by `-c`, `c` the centre of `V`. -/
noncomputable def envCubeMuStat (V : TriadicCube d) (q : Fin d → ℝ) (a : Environment d lam) :
    ℝ≥0∞ :=
  if PartitionEvent (openEdges (envTranslation (-V.center) a)) ∧
      PartitionResolved (openEdges (envTranslation (-V.center) a)) V.atOrigin then
    ENNReal.ofReal (-envCubeMu (envTranslation (-V.center) a) V.atOrigin q) else 0

/-- The stationary version of `-μ` is measurable. -/
theorem measurable_envCubeMuStat [NeZero d] (V : TriadicCube d) (q : Fin d → ℝ) :
    Measurable (envCubeMuStat (lam := lam) V q) :=
  (measurable_envCubeMu_indicator (lam := lam) V.atOrigin q).comp
    (envTranslationMeasurableEquiv (lam := lam) (-V.center)).measurable

/-- The expectation of the stationary version depends only on the scale of the cube. -/
theorem lintegral_envCubeMuStat_eq [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (V : TriadicCube d)
    (q : Fin d → ℝ) :
    ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ hP₀) =
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V.atOrigin then
        ENNReal.ofReal (-envCubeMu a V.atOrigin q) else 0) ∂(environmentLaw d lam P₀ hP₀) :=
  (measurePreserving_envTranslation hP₀ (-V.center)).lintegral_comp
    (measurable_envCubeMu_indicator (lam := lam) V.atOrigin q)

/-- **Agreement with `μ`.** On the good event, the stationary version equals
`1{P, V res} (-μ(V, q))`. -/
theorem envCubeMuStat_eq_of_good {V : TriadicCube d} {a : Environment d lam}
    (h : CubeStatGood (openEdges a) V) (q : Fin d → ℝ) :
    envCubeMuStat V q a = if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      ENNReal.ofReal (-envCubeMu a V q) else 0 := by
  unfold envCubeMuStat
  have h2 : CubeLocalGood (openEdges (envTranslation V.center
      (envTranslation (-V.center) a))) (V.atOrigin.shift V.center) := by
    rw [envTranslation_envTranslation_neg, V.atOrigin_shift_center]
    exact h.1
  have := envCubeMu_indicator_shift_eq_of_good V.atOrigin_side_dvd_center
    (b := envTranslation (-V.center) a) h.2 h2 q
  rw [envTranslation_envTranslation_neg, V.atOrigin_shift_center] at this
  exact this.symm

/-- The good event of the stationary version fails with probability at most
`2 C exp(-c 3ⁿ)` under the environment law. -/
theorem exists_measure_not_envCubeStatGood_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ V : TriadicCube d,
      environmentLaw d lam P₀ h.carried {a | ¬ CubeStatGood (openEdges a) V} ≤
        2 * C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_cubeStatGood_le h.two_le h.supercritical
  refine ⟨C, hC, c, hc, fun V => (le_trans ?_ (hbad V))⟩
  calc environmentLaw d lam P₀ h.carried {a | ¬ CubeStatGood (openEdges a) V}
      ≤ (environmentLaw d lam P₀ h.carried).map openEdges {ω | ¬ CubeStatGood ω V} :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = _ := by rw [environmentLaw_map_openEdges h.carried]

/-- **Localization of `μ` by the stationary version** (Armstrong and Dario, Proposition 4.10, for
`μ`, with conductances). The expectations of the stationary version and of
`1{P, V res} (-μ(V, q))` differ by at most `C |q|₁² exp(-c 3ⁿ)`; the constant `C` carries the
factor `λ⁻¹` of `neg_envCubeMu_le`. -/
theorem exists_envCubeMuStat_localization [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) ∧
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  have hd := h.two_le
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_envCubeStatGood_le h
  set A : ℝ := d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  set M : ℝ := (max 1 (2 * ((2 * d : ℕ) + 1) / c)) ^ (2 * d) with hM
  refine ⟨ENNReal.ofReal (A * M) * (2 * C), by finiteness, c / 2, by positivity, fun V q => ?_⟩
  set B := {a : Environment d lam | ¬ CubeStatGood (openEdges a) V} with hBdef
  have hB : MeasurableSet B :=
    (measurable_openEdges (measurableSet_cubeStatGood V)).compl
  set s := (∑ i, |q i|) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set K : ℝ≥0∞ := ENNReal.ofReal (A * s * V.latticeVolume ^ 2) with hK
  have hKe : K * environmentLaw d lam P₀ h.carried B ≤
      ENNReal.ofReal (A * M) * (2 * C) *
        ENNReal.ofReal (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) := by
    refine (mul_le_mul' le_rfl (hbad V)).trans ?_
    have hpoly := latticeVolume_sq_mul_exp_le d hc V
    rw [← hM] at hpoly
    have hAB : A * s * V.latticeVolume ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale) ≤
        A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) := by
      calc A * s * V.latticeVolume ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)
          = A * s * (V.latticeVolume ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by ring
        _ ≤ A * s * (M * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale)) := by ring
    calc K * (2 * C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)))
        = 2 * C * ENNReal.ofReal (A * s * V.latticeVolume ^ 2 *
            Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
          rw [hK, ENNReal.ofReal_mul (p := A * s * V.latticeVolume ^ 2) (by positivity)]
          ring
      _ ≤ 2 * C * ENNReal.ofReal (A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale))) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hAB)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  have hle : ∀ a, envCubeMuStat V q a ≤ K := fun a => envCubeMu_indicator_le hd0 _ q _
  refine ⟨?_, ?_⟩
  · refine (lintegral_le_lintegral_add_of_le_off _ hB hle fun a ha => ?_).trans
      (add_le_add le_rfl hKe)
    simp only [B, Set.mem_setOf_eq, not_not] at ha
    exact (envCubeMuStat_eq_of_good ha q).le
  · refine (lintegral_le_lintegral_add_of_le_off _ hB (envCubeMu_indicator_le hd0 V q)
      fun a ha => ?_).trans (add_le_add le_rfl hKe)
    simp only [B, Set.mem_setOf_eq, not_not] at ha
    exact (envCubeMuStat_eq_of_good ha q).ge

/-- **Approximate stationarity of `μ` with conductances** (Armstrong and Dario, (4.40), in
expectation). For triadic cubes `V`, `W` of the same scale `n`,
`E[-μ(W, q); P, W res] ≤ E[-μ(V, q); P, V res] + C |q|₁² exp(-c 3ⁿ)`. -/
theorem exists_lintegral_neg_envCubeMu_le_of_scale_eq [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ (V W : TriadicCube d), V.scale = W.scale →
      ∀ q : Fin d → ℝ,
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) W then
          ENNReal.ofReal (-envCubeMu a W q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hloc⟩ := exists_envCubeMuStat_localization h
  refine ⟨2 * C, by finiteness, c, hc, fun V W hVW q => ?_⟩
  have hstat : ∫⁻ a, envCubeMuStat W q a ∂(environmentLaw d lam P₀ h.carried) =
      ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) := by
    rw [lintegral_envCubeMuStat_eq, lintegral_envCubeMuStat_eq,
      TriadicCube.atOrigin_eq_of_scale_eq hVW]
  have h1 := (hloc W q).2
  have h2 := (hloc V q).1
  rw [← hVW] at h1
  calc _ ≤ _ := h1
    _ = ∫⁻ a, envCubeMuStat V q a ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
        rw [hstat]
    _ ≤ _ := by
        refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
        ring

end Rigidity.Conductance
