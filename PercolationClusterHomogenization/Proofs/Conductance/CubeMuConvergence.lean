import PercolationClusterHomogenization.Proofs.Conductance.CubeMuStationary
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuSubadditiveMoments
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMoment
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuMeasurable
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuConvergence

/-!
# Convergence of the expectation of `-μ` with conductances

The weighted analogue of `Proofs/Cluster/GeneralMuConvergence.lean`. The subadditivity of `-μ` in
expectation (`exists_lintegral_sum_envCubeMu_subcubes_sub_le`) and the approximate stationarity of
`μ` (`exists_lintegral_neg_envCubeMu_le_of_scale_eq`) give the approximate monotonicity (Armstrong
and Dario, (4.48))

`E[-μ(U, q); P, U res] ≤ E[-μ(V, q); P, V res] + C |q|₁² (3^{-n/4} + exp(-c 3ⁿ))`

for triadic cubes `V`, `U` of scales `n ≤ m` under the law of the environment
(`exists_lintegral_neg_envCubeMu_le_of_scale_le`). Together with
`0 ≤ E[-μ(V, q); P, V res] ≤ C |q|₁²` (`exists_lintegral_neg_envCubeMu_le`), the expectations of
`-μ(□_m, q)` converge as `m → ∞` (`exists_tendsto_envCubeMuMean`; Armstrong and Dario, Section 5,
after Definition 5.1). The statements are those of the unit file with the hypothesis `(hd, hpc)`
replaced by `SourceAssumptions d lam P₀`; the constants depend on `λ` (through the inputs) but the
shape of the statements, and the proofs, are unchanged.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Approximate monotonicity of `-μ` with conductances** (Armstrong and Dario, (4.48)). For
triadic cubes `V`, `U` with the scale `n` of `V` at most that of `U`,
`E[-μ(U, q); P, U res] ≤ E[-μ(V, q); P, V res] + C |q|₁² (3^{-n/4} + exp(-c 3ⁿ))`. -/
theorem exists_lintegral_neg_envCubeMu_le_of_scale_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ c : ℝ, 0 < c ∧ ∀ (U V : TriadicCube d), V.scale ≤ U.scale →
      ∀ q : Fin d → ℝ,
      ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (-envCubeMu a U q) else 0) ∂(environmentLaw d lam P₀ h.carried) ≤
        ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          ENNReal.ofReal (-envCubeMu a V q) else 0) ∂(environmentLaw d lam P₀ h.carried) +
        C * ENNReal.ofReal ((∑ i, |q i|) ^ 2 *
          (1 / √(√((3 : ℝ) ^ V.scale)) + Real.exp (-c * (3 : ℝ) ^ V.scale))) := by
  have hd0 : 0 < d := by have := h.two_le; omega
  obtain ⟨C₁, hC₁, hsub⟩ := exists_lintegral_sum_envCubeMu_subcubes_sub_le h
  obtain ⟨C₂, hC₂, c, hc, hstat⟩ := exists_lintegral_neg_envCubeMu_le_of_scale_eq h
  refine ⟨ENNReal.ofReal C₁ + C₂, by finiteness, c, hc, fun U V hVU q => ?_⟩
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hvol := U.latticeVolume_pos
  set n := V.scale with hn
  set S := U.toIntegerCube.vertices with hS
  have hpt : ∀ a : Environment d lam,
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        ENNReal.ofReal (-envCubeMu a U q) else 0) ≤
      ENNReal.ofReal (1 / U.latticeVolume) *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ S,
            (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
              envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume)
          else 0) +
        ∑ x ∈ S, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0)) := by
    intro a
    by_cases hU : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
    · rw [if_pos hU, if_pos hU]
      have hnn : ∀ x ∈ S, 0 ≤ -(if PartitionResolved (openEdges a) (triadicCubeAt n x)
          then envCubeMu a (triadicCubeAt n x) q else 0) := fun x _ => by
        split_ifs with hx
        · exact neg_nonneg.2 (envCubeMu_nonpos hd0 hU.1 hx q)
        · simp
      have hsum : ENNReal.ofReal (-∑ x ∈ S,
          (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
            envCubeMu a (triadicCubeAt n x) q else 0)) =
          ∑ x ∈ S, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0) := by
        rw [← Finset.sum_neg_distrib, ENNReal.ofReal_sum_of_nonneg hnn]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : PartitionResolved (openEdges a) (triadicCubeAt n x)
        · rw [if_pos hx, if_pos ⟨hU.1, hx⟩]
        · rw [if_neg hx, if_neg fun h' => hx h'.2, neg_zero, ENNReal.ofReal_zero]
      rw [← hsum]
      set T := ∑ x ∈ S, (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
        envCubeMu a (triadicCubeAt n x) q else 0)
      calc ENNReal.ofReal (-envCubeMu a U q)
          = ENNReal.ofReal (1 / U.latticeVolume *
              ((T - envCubeMu a U q * U.latticeVolume) + -T)) := by
            congr 1
            field_simp
            ring
        _ = ENNReal.ofReal (1 / U.latticeVolume) *
            ENNReal.ofReal ((T - envCubeMu a U q * U.latticeVolume) + -T) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (1 / U.latticeVolume) *
            (ENNReal.ofReal (T - envCubeMu a U q * U.latticeVolume) + ENNReal.ofReal (-T)) :=
            mul_le_mul' le_rfl ENNReal.ofReal_add_le
    · rw [if_neg hU]
      exact zero_le
  have hcard : ((S.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal U.latticeVolume := by
    rw [← U.card_toIntegerCube_vertices, ENNReal.ofReal_natCast]
  have hinv : ENNReal.ofReal (1 / U.latticeVolume) * ENNReal.ofReal U.latticeVolume = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hvol.ne', ENNReal.ofReal_one]
  set s := (∑ i, |q i|) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  set A := ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
    ENNReal.ofReal (-envCubeMu a V q) else 0) ∂μ
  have hX : ENNReal.ofReal (C₁ * s * U.latticeVolume / √(√((3 : ℝ) ^ n))) =
      ENNReal.ofReal U.latticeVolume * (ENNReal.ofReal C₁ *
        ENNReal.ofReal (s / √(√((3 : ℝ) ^ n)))) := by
    rw [← ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_mul hvol.le]
    congr 1
    ring
  have hXZ : ENNReal.ofReal (s * (1 / √(√((3 : ℝ) ^ n)) + Real.exp (-c * (3 : ℝ) ^ n))) =
      ENNReal.ofReal (s / √(√((3 : ℝ) ^ n))) +
        ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hmeas : ∀ x ∈ S, Measurable fun a : Environment d lam =>
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) (triadicCubeAt n x) then
        ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0) :=
    fun x _ => measurable_envCubeMu_indicator _ q
  calc ∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        ENNReal.ofReal (-envCubeMu a U q) else 0) ∂μ
      ≤ ∫⁻ a, ENNReal.ofReal (1 / U.latticeVolume) *
        ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ S,
            (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
              envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume)
          else 0) +
        ∑ x ∈ S, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / U.latticeVolume) *
        (∫⁻ a, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
          ENNReal.ofReal (∑ x ∈ S,
            (if PartitionResolved (openEdges a) (triadicCubeAt n x) then
              envCubeMu a (triadicCubeAt n x) q else 0) - envCubeMu a U q * U.latticeVolume)
          else 0) ∂μ +
        ∑ x ∈ S, ∫⁻ a, (if PartitionEvent (openEdges a) ∧
              PartitionResolved (openEdges a) (triadicCubeAt n x) then
            ENNReal.ofReal (-envCubeMu a (triadicCubeAt n x) q) else 0) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ (Finset.measurable_sum _ hmeas), lintegral_finsetSum _ hmeas]
    _ ≤ ENNReal.ofReal (1 / U.latticeVolume) *
        (ENNReal.ofReal (C₁ * s * U.latticeVolume / √(√((3 : ℝ) ^ n))) +
          ∑ _x ∈ S, (A + C₂ * ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n)))) := by
        gcongr with x hx
        · exact hsub U n hVU q
        · exact hstat V (triadicCubeAt n x) (scale_triadicCubeAt n x).symm q
    _ = (ENNReal.ofReal (1 / U.latticeVolume) * ENNReal.ofReal U.latticeVolume) *
        (ENNReal.ofReal C₁ * ENNReal.ofReal (s / √(√((3 : ℝ) ^ n))) +
          (A + C₂ * ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, hX]
        ring
    _ = A + (ENNReal.ofReal C₁ * ENNReal.ofReal (s / √(√((3 : ℝ) ^ n))) +
          C₂ * ENNReal.ofReal (s * Real.exp (-c * (3 : ℝ) ^ n))) := by
        rw [hinv, one_mul]
        ring
    _ ≤ A + (ENNReal.ofReal C₁ + C₂) * ENNReal.ofReal (s * (1 / √(√((3 : ℝ) ^ n)) +
          Real.exp (-c * (3 : ℝ) ^ n))) := by
        rw [hXZ, add_mul, mul_add, mul_add]
        gcongr
        · exact le_self_add
        · exact le_add_self

/-- The expectation `E[-μ(□_m, q); P, □_m res]` on the triadic cube `□_m` of scale `m` centred at
the origin, under the law of the environment. -/
noncomputable def envCubeMuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) (q : Fin d → ℝ) : ℝ :=
  (∫⁻ a, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d) then
    ENNReal.ofReal (-envCubeMu a (⟨m, 0⟩ : TriadicCube d) q) else 0)
      ∂(environmentLaw d lam P₀ h.carried)).toReal

/-- **Convergence of `E[-μ(□_m, q)]` with conductances** (Armstrong and Dario, Section 5, after
Definition 5.1). For `h : SourceAssumptions d lam P₀`, the expectations of `-μ(□_m, q)` converge as
`m → ∞`, and the limit lies between `0` and `C |q|₁²`, with `C` independent of `q`. -/
theorem exists_tendsto_envCubeMuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Fin d → ℝ, ∃ L : ℝ,
      Tendsto (fun m => envCubeMuMean h m q) atTop (𝓝 L) ∧
        0 ≤ L ∧ L ≤ C * (∑ i, |q i|) ^ 2 := by
  obtain ⟨C, hC, c₁, hc₁, hmono⟩ := exists_lintegral_neg_envCubeMu_le_of_scale_le h
  obtain ⟨C₀, hC₀, hup⟩ := exists_lintegral_neg_envCubeMu_le h
  refine ⟨C₀, hC₀, fun q => ?_⟩
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set s := (∑ i, |q i|) ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hbound' : ∀ m : ℕ, ∫⁻ a, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d) then
        ENNReal.ofReal (-envCubeMu a (⟨m, 0⟩ : TriadicCube d) q) else 0) ∂μ ≤
        ENNReal.ofReal (C₀ * s) := fun m => hup _ q
  have hfin : ∀ m : ℕ, ∫⁻ a, (if PartitionEvent (openEdges a) ∧
      PartitionResolved (openEdges a) (⟨m, 0⟩ : TriadicCube d) then
        ENNReal.ofReal (-envCubeMu a (⟨m, 0⟩ : TriadicCube d) q) else 0) ∂μ ≠ ∞ :=
    fun m => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound' m)
  have hbound : ∀ m, envCubeMuMean h m q ∈ Set.Icc 0 (C₀ * s) := fun m =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound' m)⟩
  set ε : ℕ → ℝ := fun m => C.toReal * (s * (1 / √(√((3 : ℝ) ^ m)) +
    Real.exp (-c₁ * (3 : ℝ) ^ m))) with hεdef
  have hstep : ∀ m m', m ≤ m' → envCubeMuMean h m' q ≤ envCubeMuMean h m q + ε m := by
    intro m m' hmm'
    have h1 := hmono ⟨m', 0⟩ ⟨m, 0⟩ hmm' q
    rw [← hs] at h1
    have h' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hfin m, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin m) (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
    exact h'
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := ((tendsto_one_div_sqrt_sqrt_three_pow.add
      (tendsto_exp_neg_mul_three_pow hc₁)).const_mul s).const_mul C.toReal
    simpa only [add_zero, mul_zero] using this
  obtain ⟨L, hL⟩ := exists_tendsto_of_le_add_of_bounded hbound hε hstep
  exact ⟨L, hL, ge_of_tendsto' hL fun m => (hbound m).1, le_of_tendsto' hL fun m => (hbound m).2⟩

/-- The limit of `E[-μ(□_m, q)]` with conductances. -/
noncomputable def envCubeMuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (q : Fin d → ℝ) : ℝ :=
  limUnder atTop fun m => envCubeMuMean h m q

/-- The weighted cube means of `-μ` converge to `envCubeMuLimit`. -/
theorem tendsto_envCubeMuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (q : Fin d → ℝ) :
    Tendsto (fun m => envCubeMuMean h m q) atTop (𝓝 (envCubeMuLimit h q)) := by
  obtain ⟨C, -, h1⟩ := exists_tendsto_envCubeMuMean h
  obtain ⟨L, hL, -⟩ := h1 q
  rw [envCubeMuLimit, hL.limUnder_eq]
  exact hL

end Rigidity.Conductance
