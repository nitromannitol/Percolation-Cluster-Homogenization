import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLoc

/-!
# Localization of the weighted cube `μ` and independence of the weighted cube `ν`

The weighted analogue of `exists_cubeMuLoc_localization` (Armstrong and Dario, Proposition 4.10,
for `μ`) and of the independence `indepFun_cubeNu` of `Proofs/Cluster/GeneralMuLocal.lean`.

The good event `CubeLocalGood (openEdges a) V` is a function of the occupied edges, so it fails with
probability at most `C exp(-c 3ⁿ)` under the environment law, by the unit bound transported with
`environmentLaw_map_openEdges`. On it the local version `envCubeMuLoc V q` equals
`1{P, V res} (-μ(V, q))` (`envCubeMuLoc_eq_of_good`), and both are bounded by
`d C₃² λ⁻¹ |q|₁² |V|²`. Hence their expectations differ by at most `C |q|₁² exp(-c 3ⁿ)`
(`exists_envCubeMuLoc_localization`); the only change with respect to the unit constants is the
factor `λ⁻¹` of `neg_envCubeMu_le`, as in `exists_envCubeMuStat_localization`.

`ν(V, p)` depends only on the conductances of the bonds inside `V`
(`measurable_envCubeNu_envLocalBondSigma`), so `ν` on cubes with disjoint vertex sets are
independent under the environment law (`indepFun_envCubeNu`).
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The good event of the localization fails with probability at most `C exp(-c 3ⁿ)` under the
environment law. -/
theorem exists_measure_not_envCubeLocalGood_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ V : TriadicCube d,
      environmentLaw d lam P₀ h.carried {a | ¬ CubeLocalGood (openEdges a) V} ≤
        C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_cubeLocalGood_le h.two_le h.supercritical
  refine ⟨C, hC, c, hc, fun V => (le_trans ?_ (hbad V))⟩
  calc environmentLaw d lam P₀ h.carried {a | ¬ CubeLocalGood (openEdges a) V}
      ≤ (environmentLaw d lam P₀ h.carried).map openEdges {ω | ¬ CubeLocalGood ω V} :=
        Measure.le_map_apply measurable_openEdges.aemeasurable _
    _ = _ := by rw [environmentLaw_map_openEdges h.carried]

/-- **Localization of `μ` with conductances** (Armstrong and Dario, Proposition 4.10, for `μ`).
The expectations of the local version and of `1{P, V res} (-μ(V, q))` differ by at most
`C |q|₁² exp(-c 3ⁿ)`, `n` the scale of `V`; the constant `C` carries the factor `λ⁻¹` of
`neg_envCubeMu_le`. -/
theorem exists_envCubeMuLoc_localization [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ a, envCubeMuLoc V q a ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) ∧
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, envCubeMuLoc V q a ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 * Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
  have hd := h.two_le
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨C, hC, c, hc, hbad⟩ := exists_measure_not_envCubeLocalGood_le h
  set A : ℝ := d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  set M : ℝ := (max 1 (2 * ((2 * d : ℕ) + 1) / c)) ^ (2 * d) with hM
  refine ⟨ENNReal.ofReal (A * M) * C, by finiteness, c / 2, by positivity, fun V q => ?_⟩
  set B := {a : Environment d lam | ¬ CubeLocalGood (openEdges a) V} with hBdef
  have hB : MeasurableSet B :=
    (measurable_openEdges (measurableSet_cubeLocalGood V)).compl
  set s := (∑ i, |q i|) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set K : ℝ≥0∞ := ENNReal.ofReal (A * s * V.latticeVolume ^ 2) with hK
  have hKe : K * environmentLaw d lam P₀ h.carried B ≤
      ENNReal.ofReal (A * M) * C *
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
    calc K * (C * ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ V.scale)))
        = C * ENNReal.ofReal (A * s * V.latticeVolume ^ 2 *
            Real.exp (-c * (3 : ℝ) ^ V.scale)) := by
          rw [hK, ENNReal.ofReal_mul (p := A * s * V.latticeVolume ^ 2) (by positivity)]
          ring
      _ ≤ C * ENNReal.ofReal (A * M * (s * Real.exp (-(c / 2) * (3 : ℝ) ^ V.scale))) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hAB)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          ring
  have hle : ∀ a, envCubeMuLoc V q a ≤ K := fun a => envCubeMuLoc_le hd0 V q a
  refine ⟨?_, ?_⟩
  · refine (lintegral_le_lintegral_add_of_le_off _ hB hle fun a ha => ?_).trans
      (add_le_add le_rfl hKe)
    simp only [B, Set.mem_setOf_eq, not_not] at ha
    exact (envCubeMuLoc_eq_of_good ha q).le
  · refine (lintegral_le_lintegral_add_of_le_off _ hB (envCubeMu_indicator_le hd0 V q)
      fun a ha => ?_).trans (add_le_add le_rfl hKe)
    simp only [B, Set.mem_setOf_eq, not_not] at ha
    exact (envCubeMuLoc_eq_of_good ha q).ge

/-- **Locality of `ν`** (Armstrong and Dario, (4.39), for `ν`). `ν(V, p)` is measurable for the
σ-algebra of the conductances of the bonds inside `V`. -/
theorem measurable_envCubeNu_envLocalBondSigma (V : TriadicCube d) (p : Fin d → ℝ) :
    Measurable[envLocalBondSigma lam V.vertices] fun a : Environment d lam => envCubeNu a V p :=
  measurable_envBondSigma_of_eq _ (measurable_envCubeNu V p) fun _ _ h =>
    envCubeNu_eq_of_bond_eq p h

/-- **Independence of `ν`** on cubes with disjoint vertex sets, under the environment law. -/
theorem indepFun_envCubeNu {P₀ : ProbabilityMeasure ℝ}
    (hc : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {V W : TriadicCube d}
    (hVW : Disjoint V.vertices W.vertices) (p p' : Fin d → ℝ) :
    IndepFun (fun a : Environment d lam => envCubeNu a V p)
      (fun a : Environment d lam => envCubeNu a W p') (environmentLaw d lam P₀ hc) :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_envLocalBondSigma hc hVW)
      (measurable_envCubeNu_envLocalBondSigma V p).comap_le)
    (measurable_envCubeNu_envLocalBondSigma W p').comap_le)

end Rigidity.Conductance
