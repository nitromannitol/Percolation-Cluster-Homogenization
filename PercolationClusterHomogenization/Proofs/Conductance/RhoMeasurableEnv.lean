import PercolationClusterHomogenization.Proofs.Conductance.MinimalSetBounds
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic

/-!
# Measurability of `ρ(U)` with conductances

The quantity `ρ(U) = sup_q |q|⁻² ω(U, q)₊` of an environment (`envCubeRho h a U`) is determined by
the indicators of `ν` and `-μ` (`envCubeRho_eq_of_indicator_eq`) and is a measurable function of
the environment (`measurable_envCubeRho`): `ω(U, q)` is quadratic in `q`, so `ρ` is the
supremum functional `quadSup` of its polarization matrix, which is lower semicontinuous
(`measurable_quadSup`), and the entries of the polarization matrix are measurable
(`measurable_envCubeOmega`). Used by `RhoLocalEnv.lean`.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Rho

variable {P₀ : ProbabilityMeasure ℝ}

/-- `ρ` is determined by the indicators of `ν` and `-μ`. -/
theorem envCubeRho_eq_of_indicator_eq [NeZero d] (h : SourceAssumptions d lam P₀)
    {a a' : Environment d lam} {V V' : TriadicCube d}
    (hν : ∀ ξ, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        envCubeNu a V ξ else 0) =
      if PartitionEvent (openEdges a') ∧ PartitionResolved (openEdges a') V' then
        envCubeNu a' V' ξ else 0)
    (hμ : ∀ q, (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
        -envCubeMu a V q else 0) =
      if PartitionEvent (openEdges a') ∧ PartitionResolved (openEdges a') V' then
        -envCubeMu a' V' q else 0) :
    envCubeRho h a V = envCubeRho h a' V' := by
  have hω : ∀ q, envCubeOmega h a V q = envCubeOmega h a' V' q := fun q => by
    simp only [envCubeOmega, hν, hμ]
  unfold envCubeRho
  simp only [hω]

/-- The supremum `Φ(P) = sup_q |q|⁻² ((1/2) ∑ qᵢ qⱼ Pᵢⱼ)₊` as a function of the polarization
matrix. -/
noncomputable def quadSup (P : Fin d → Fin d → ℝ) : ℝ :=
  ⨆ q : Fin d → ℝ, max (1 / 2 * ∑ i, ∑ j, q i * q j * P i j) 0 / ∑ i, q i ^ 2

/-- The family defining `quadSup` is bounded above. -/
theorem bddAbove_quadSup (P : Fin d → Fin d → ℝ) :
    BddAbove (Set.range fun q : Fin d → ℝ =>
      max (1 / 2 * ∑ i, ∑ j, q i * q j * P i j) 0 / ∑ i, q i ^ 2) := by
  set K : ℝ := 1 / 2 * ∑ i, ∑ j, |P i j| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, Set.forall_mem_range.2 fun q => ?_⟩
  have hS0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hK0
  · rw [div_le_iff₀ hpos]
    have hqq : ∀ i j, |q i * q j| ≤ ∑ k, q k ^ 2 := fun i j => by
      have hi : q i ^ 2 ≤ ∑ k, q k ^ 2 :=
        Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj : q j ^ 2 ≤ ∑ k, q k ^ 2 :=
        Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (q i + q j), sq_nonneg (q i - q j)]
    have hb : ∑ i, ∑ j, q i * q j * P i j ≤ (∑ i, ∑ j, |P i j|) * ∑ k, q k ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      calc q i * q j * P i j ≤ |q i * q j * P i j| := le_abs_self _
        _ = |q i * q j| * |P i j| := abs_mul _ _
        _ ≤ (∑ k, q k ^ 2) * |P i j| := mul_le_mul_of_nonneg_right (hqq i j) (abs_nonneg _)
        _ = |P i j| * ∑ k, q k ^ 2 := mul_comm _ _
    refine max_le ?_ (by positivity)
    rw [hK]
    nlinarith

/-- `quadSup` is measurable. -/
theorem measurable_quadSup : Measurable (quadSup (d := d)) := by
  refine LowerSemicontinuous.measurable ?_
  unfold quadSup
  refine lowerSemicontinuous_ciSup (fun P => bddAbove_quadSup P) fun q => ?_
  refine Continuous.lowerSemicontinuous ?_
  fun_prop

/-- `ρ` is the supremum functional `quadSup` of the polarization matrix of `ω`. -/
theorem envCubeRho_eq_quadSup [NeZero d] (h : SourceAssumptions d lam P₀)
    (a : Environment d lam) (U : TriadicCube d) :
    envCubeRho h a U = quadSup fun i j => slopePolar (envCubeOmega h a U) i j := by
  unfold envCubeRho quadSup
  refine iSup_congr fun q => ?_
  rw [← isSlopeQuadratic_envCubeOmega h a U q]

/-- The quantity `Ω` is measurable in the environment. -/
theorem measurable_envCubeOmega [NeZero d] (h : SourceAssumptions d lam P₀) (U : TriadicCube d)
    (q : Fin d → ℝ) : Measurable fun a : Environment d lam => envCubeOmega h a U q := by
  have e : (fun a : Environment d lam => envCubeOmega h a U q) = fun a =>
      ((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        envCubeNu a U ((envCubeAhom h)⁻¹ *ᵥ q) else 0) +
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
        -envCubeMu a U q else 0)) - ∑ i, q i * ((envCubeAhom h)⁻¹ *ᵥ q) i := rfl
  rw [e]
  exact ((Measurable.ite (measurableSet_envPartitionEvent_resolved (lam := lam) U)
    (measurable_envCubeNu U _) measurable_const).add
      (measurable_neg_envCubeMu_indicator_real U q)).sub measurable_const

/-- `ρ(U)` is measurable. -/
theorem measurable_envCubeRho [NeZero d] (h : SourceAssumptions d lam P₀) (U : TriadicCube d) :
    Measurable fun a : Environment d lam => envCubeRho h a U := by
  have e : (fun a : Environment d lam => envCubeRho h a U) = fun a =>
      quadSup fun i j => slopePolar (envCubeOmega h a U) i j :=
    funext fun a => envCubeRho_eq_quadSup h a U
  rw [e]
  refine measurable_quadSup.comp
    (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_)
  unfold slopePolar
  exact (((measurable_envCubeOmega h U _).sub (measurable_envCubeOmega h U _)).sub
    (measurable_envCubeOmega h U _))

end Rho

end Rigidity.Conductance
