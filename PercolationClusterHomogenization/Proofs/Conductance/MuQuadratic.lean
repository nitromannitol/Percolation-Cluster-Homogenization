import PercolationClusterHomogenization.Proofs.Conductance.MuMeans
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMoment
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMeasurable
import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Percolation.PlanarNuQuadratic

/-!
# The means of `-μ` with conductances are quadratic forms in the slope

The weighted analogue of `Proofs/Cluster/GeneralMuQuadratic.lean`. The function
`a ↦ 1{P, V res} (-μ(V, q))` is nonnegative (`envCubeMu_nonpos`), measurable
(`measurable_envCubeMu_indicator`) and integrable under the environment law, since its lintegral is
bounded (`exists_lintegral_neg_envCubeMu_le`); its real integral is the `toReal` of the lintegral
(`integral_neg_envCubeMu_indicator_eq_toReal`). Since `μ` is a quadratic form in the slope on the
partition event and for a resolved cube (`envCubeMu_smul_add_smul`), so are the means
`envCubeMuMean h m` (`envCubeMuMean_smul_add_smul`) and their limit `envCubeMuLimit h`
(`envCubeMuLimit_smul_add_smul`). The limit is between `0` and `C |q|₁²` with `C` independent of
`q` (`exists_envCubeMuLimit_bounds`; `C` is the constant of `exists_tendsto_envCubeMuMean`, which
carries the factor `λ⁻¹` of `neg_envCubeMu_le`). The statements are the unit ones with
`(hd, hpc)` replaced by `h : SourceAssumptions d lam P₀`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The real function `1{P, V res} (-μ(V, q))` is the `toReal` of the `ℝ≥0∞`-valued one. -/
theorem neg_envCubeMu_indicator_eq_toReal (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ) :
    (fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        -envCubeMu a V q else 0) = fun a =>
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        ENNReal.ofReal (-envCubeMu a V q) else 0).toReal := by
  funext a
  split_ifs with ha
  · exact (ENNReal.toReal_ofReal (neg_nonneg.2 (envCubeMu_nonpos hd ha.1 ha.2 q))).symm
  · rfl

/-- The function `-μ` on the partition event and the resolved cubes, and `0` elsewhere, is
measurable. -/
theorem measurable_neg_envCubeMu_indicator_real [NeZero d] (V : TriadicCube d) (q : Fin d → ℝ) :
    Measurable fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        -envCubeMu a V q else 0 := by
  rw [neg_envCubeMu_indicator_eq_toReal (Nat.pos_of_ne_zero (NeZero.ne d))]
  exact (measurable_envCubeMu_indicator V q).ennreal_toReal

/-- The function `1{P, V res} (-μ(V, q))` is integrable under the environment law. -/
theorem integrable_neg_envCubeMu_indicator [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (V : TriadicCube d) (q : Fin d → ℝ) :
    Integrable (fun a : Environment d lam =>
      if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        -envCubeMu a V q else 0) (environmentLaw d lam P₀ h.carried) := by
  obtain ⟨C, -, hb⟩ := exists_lintegral_neg_envCubeMu_le h
  rw [neg_envCubeMu_indicator_eq_toReal (Nat.pos_of_ne_zero (NeZero.ne d))]
  exact integrable_toReal_of_lintegral_ne_top (measurable_envCubeMu_indicator V q).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb V q))

/-- The real expectation of `1{P, V res} (-μ(V, q))` is the `toReal` of its lintegral. -/
theorem integral_neg_envCubeMu_indicator_eq_toReal [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (V : TriadicCube d) (q : Fin d → ℝ) :
    ∫ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        -envCubeMu a V q else 0) ∂(environmentLaw d lam P₀ h.carried) =
      (∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried)).toReal := by
  rw [neg_envCubeMu_indicator_eq_toReal (Nat.pos_of_ne_zero (NeZero.ne d)),
    integral_toReal (measurable_envCubeMu_indicator V q).aemeasurable
      (Filter.Eventually.of_forall fun a => by split_ifs <;> simp)]

/-- The expectations `E[-μ(□_m, ·)]` with conductances are quadratic forms in the slope. -/
theorem envCubeMuMean_smul_add_smul [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) (q r : Fin d → ℝ) (a b : ℝ) :
    envCubeMuMean h m (a • q + b • r) = a ^ 2 * envCubeMuMean h m q +
      b ^ 2 * envCubeMuMean h m r +
      a * b * (envCubeMuMean h m (q + r) - envCubeMuMean h m q - envCubeMuMean h m r) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  simp only [envCubeMuMean_eq_integral]
  have hpt : (fun x : Environment d lam =>
      if PartitionEvent (openEdges x) ∧ PartitionResolved (openEdges x) (⟨m, 0⟩ : TriadicCube d)
      then -envCubeMu x (⟨m, 0⟩ : TriadicCube d) (a • q + b • r) else 0) = fun x =>
      a ^ 2 * (if PartitionEvent (openEdges x) ∧
        PartitionResolved (openEdges x) (⟨m, 0⟩ : TriadicCube d) then
        -envCubeMu x (⟨m, 0⟩ : TriadicCube d) q else 0) +
      b ^ 2 * (if PartitionEvent (openEdges x) ∧
        PartitionResolved (openEdges x) (⟨m, 0⟩ : TriadicCube d) then
        -envCubeMu x (⟨m, 0⟩ : TriadicCube d) r else 0) +
      a * b * ((if PartitionEvent (openEdges x) ∧
        PartitionResolved (openEdges x) (⟨m, 0⟩ : TriadicCube d) then
        -envCubeMu x (⟨m, 0⟩ : TriadicCube d) (q + r) else 0) -
        (if PartitionEvent (openEdges x) ∧
          PartitionResolved (openEdges x) (⟨m, 0⟩ : TriadicCube d) then
          -envCubeMu x (⟨m, 0⟩ : TriadicCube d) q else 0) -
        (if PartitionEvent (openEdges x) ∧
          PartitionResolved (openEdges x) (⟨m, 0⟩ : TriadicCube d) then
          -envCubeMu x (⟨m, 0⟩ : TriadicCube d) r else 0)) := by
    funext x
    split_ifs with hx
    · rw [envCubeMu_smul_add_smul hd0 hx.1 hx.2 q r a b]
      ring
    · ring
  rw [hpt]
  exact integral_quadratic_combination (integrable_neg_envCubeMu_indicator h _ q)
    (integrable_neg_envCubeMu_indicator h _ r) (integrable_neg_envCubeMu_indicator h _ (q + r))
    a b

/-- **The limit of `-μ` with conductances is a quadratic form in the slope.** -/
theorem envCubeMuLimit_smul_add_smul [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (q r : Fin d → ℝ) (a b : ℝ) :
    envCubeMuLimit h (a • q + b • r) = a ^ 2 * envCubeMuLimit h q + b ^ 2 * envCubeMuLimit h r +
      a * b * (envCubeMuLimit h (q + r) - envCubeMuLimit h q - envCubeMuLimit h r) := by
  have h1 := ((((tendsto_envCubeMuLimit h q).const_mul (a ^ 2)).add
    ((tendsto_envCubeMuLimit h r).const_mul (b ^ 2))).add
    ((((tendsto_envCubeMuLimit h (q + r)).sub (tendsto_envCubeMuLimit h q)).sub
      (tendsto_envCubeMuLimit h r)).const_mul (a * b)))
  have h' : Tendsto (fun m => envCubeMuMean h m (a • q + b • r)) atTop
      (𝓝 (a ^ 2 * envCubeMuLimit h q + b ^ 2 * envCubeMuLimit h r +
        a * b * (envCubeMuLimit h (q + r) - envCubeMuLimit h q - envCubeMuLimit h r))) := by
    simp only [envCubeMuMean_smul_add_smul h]
    exact h1
  exact tendsto_nhds_unique (tendsto_envCubeMuLimit h _) h'

/-- **Bounds on the limit of `-μ` with conductances**: `0 ≤ L(q) ≤ C |q|₁²`. -/
theorem exists_envCubeMuLimit_bounds [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Fin d → ℝ,
      0 ≤ envCubeMuLimit h q ∧ envCubeMuLimit h q ≤ C * (∑ i, |q i|) ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_tendsto_envCubeMuMean h
  refine ⟨C, hC, fun q => ?_⟩
  obtain ⟨L, hL, hlow, hup⟩ := h1 q
  rw [tendsto_nhds_unique (tendsto_envCubeMuLimit h q) hL]
  exact ⟨hlow, hup⟩

end Rigidity.Conductance
