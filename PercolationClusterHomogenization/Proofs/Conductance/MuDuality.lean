import PercolationClusterHomogenization.Proofs.Conductance.AhomIsotropic
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.MuQuadratic
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuDuality

/-!
# The duality inequality between the limits of `-μ` and `ν` with conductances

The weighted analogue of `Proofs/Cluster/GeneralMuDuality.lean`. On resolved cubes, the comparison
of `μ` and `ν` with boundary errors (`exists_envCubeMu_le_envCubeNu_sub`, Armstrong and Dario,
Corollary 4.6), the bound of the boundary error through the boundary weights
(`cubeBoundaryError_le`, Young's parameter `τ = 3^{-m/2}`) and the energy bound for the maximizer
give, for all slopes `q`, `ξ`,

`q · ξ ≤ -μ(U, q) + ν(U, ξ) + ε(U)`

(`sum_mul_le_neg_envCubeMu_add_envCubeNu`), with `ε(U)` built from the partition sizes at and near
the faces of `U` (`faceSizeSum`, `marginSizeSum`, which depend on the environment only through
`openEdges a` and are reused from the unit-conductance file). Taking expectations, with
`q · ξ ≤ |q · ξ| 1{U unresolved} + ν(U, ξ)` off the resolved event, and letting the scale tend to
infinity,

`q · ξ ≤ lim E[-μ(□_m, q)] + lim E[ν(□_m, ξ)] = lim E[-μ(□_m, q)] + (1/2) ξ · ā ξ`

(`sum_mul_le_envCubeMuLimit_add_envCubeNuLimit`). With `ā = σ I` (`exists_envCubeAhom_eq_smul_one`)
this gives `|q|² / (2σ) ≤ lim E[-μ(□_m, q)]` and two-sided bounds for the limit of `-μ`
(`exists_envCubeMuLimit_two_sided`).

The conductances change one constant with respect to the unit-conductance statement. The energy of
the maximizer is controlled through the unweighted energy
`B(v, v) ≤ λ⁻¹ B_a(v, v) ≤ 2 λ⁻¹ |U| ν(U, ξ) ≤ 2 d λ⁻¹ |U| |ξ|₁²`
(`lam_mul_cubeForm_le_envForm`, `envForm_le_of_envCubeNu_variation`, `envCubeNu_le`) instead of
`B(v, v) ≤ 2 |U| (3^d / 4) |ξ|₁²`, so that the last error term `3^d |q|₁ |ξ|₁² / (2 √L)` becomes
`2 d λ⁻¹ |q|₁ |ξ|₁² / √L` (as in `le_envCubeNu_add_of_resolved`).
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Comparison of `μ` and `ν` for arbitrary slopes** on resolved cubes (Armstrong and Dario,
Corollary 4.6, with the boundary error bounded through the partition sizes at and near the faces
of `U`), with conductances. The last error term is `2 d λ⁻¹ |q|₁ |ξ|₁² / √L` instead of the unit
`3^d |q|₁ |ξ|₁² / (2 √L)`. -/
theorem sum_mul_le_neg_envCubeMu_add_envCubeNu (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q ξ : Fin d → ℝ) :
    ∑ i, q i * ξ i ≤ -envCubeMu a U q + envCubeNu a U ξ +
      (|∑ i, q i * ξ i| / (3 : ℝ) ^ U.scale +
        (∑ i, |q i|) * (∑ i, |ξ i|) / U.latticeVolume * faceSizeSum (openEdges a) U +
        2 * d * 3 ^ d * (∑ i, |q i|) * √((3 : ℝ) ^ U.scale) / U.latticeVolume *
          marginSizeSum (openEdges a) U +
        2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2 / √((3 : ℝ) ^ U.scale)) := by
  obtain ⟨v, hv, hvar, h1⟩ := exists_envCubeMu_le_envCubeNu_sub hd hP hU ξ q
  set Q := ∑ i, |q i| with hQ
  set Ξ := ∑ i, |ξ i| with hΞ
  set s := ∑ i, q i * ξ i with hs
  set V := U.latticeVolume with hV
  set R := √((3 : ℝ) ^ U.scale) with hR
  have hV0 : 0 < V := U.latticeVolume_pos
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hL : (U.toIntegerCube.size : ℝ) = (3 : ℝ) ^ U.scale := U.cast_size_toIntegerCube
  rw [hL] at h1
  have hτ : 0 < 1 / R := by positivity
  have h2 := cubeBoundaryError_le hd hP hU ξ v hτ
  set E := cubeBoundaryError (openEdges a) U ξ v with hE
  set B := cubeForm (openEdges a) U v v with hB
  set W := ∑ z ∈ crossingClusterVertices (openEdges a) U,
    cubeBoundaryWeight (openEdges a) U z ^ 2 with hW
  have hface : ∑ i, (∑ x ∈ U.toIntegerCube.upperFace i,
        Ξ * 3 ^ (partitionCube (openEdges a) x).scale +
      ∑ x ∈ U.toIntegerCube.lowerFace i, Ξ * 3 ^ (partitionCube (openEdges a) x).scale) =
      Ξ * faceSizeSum (openEdges a) U := by
    unfold faceSizeSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => by rw [stoppingSize_goodCubes_eq hP x]
  rw [hface] at h2
  have h3 : W ≤ 4 * d * marginSizeSum (openEdges a) U := by
    calc W ≤ ∑ z ∈ U.toIntegerCube.vertices, cubeBoundaryWeight (openEdges a) U z ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      _ ≤ ∑ z ∈ U.toIntegerCube.vertices, 4 * d * ∑ i : Fin d,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
              (if (U.margin z i : ℝ) <
                  TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
                then 1 else 0) :=
          Finset.sum_le_sum fun z _ => cubeBoundaryWeight_sq_le hP U z
      _ = 4 * d * marginSizeSum (openEdges a) U := by rw [marginSizeSum, Finset.mul_sum]
  have h4 : B ≤ 2 * V * ((d : ℝ) * (lam : ℝ)⁻¹ * Ξ ^ 2) := by
    have h5 := envForm_le_of_envCubeNu_variation a ξ hv hvar
    have h6 := envCubeNu_le a U ξ
    rw [← hΞ] at h6
    have h7 := lam_mul_cubeForm_le_envForm a U v
    have h8 : (lam : ℝ) * B ≤ 2 * V * (d * Ξ ^ 2) := by
      have : V * envCubeNu a U ξ ≤ V * (d * Ξ ^ 2) := mul_le_mul_of_nonneg_left h6 hV0.le
      nlinarith
    have h9 : B = (lam : ℝ)⁻¹ * ((lam : ℝ) * B) := by field_simp
    rw [h9]
    calc (lam : ℝ)⁻¹ * ((lam : ℝ) * B) ≤ (lam : ℝ)⁻¹ * (2 * V * (d * Ξ ^ 2)) :=
          mul_le_mul_of_nonneg_left h8 (inv_nonneg.2 hlam.le)
      _ = 2 * V * ((d : ℝ) * (lam : ℝ)⁻¹ * Ξ ^ 2) := by ring
  have hE' : Q * E / V ≤ Q * Ξ / V * faceSizeSum (openEdges a) U +
      2 * d * 3 ^ d * Q * R / V * marginSizeSum (openEdges a) U +
        2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2 / R := by
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB0 : 0 ≤ B := cubeForm_self_nonneg v
    have h5 : E ≤ Ξ * faceSizeSum (openEdges a) U +
        (3 ^ d * (4 * d * marginSizeSum (openEdges a) U) * R +
          2 * (2 * V * ((d : ℝ) * (lam : ℝ)⁻¹ * Ξ ^ 2)) / R) / 2 := by
      refine h2.trans ?_
      have e1 : 3 ^ d * W / (1 / R) = 3 ^ d * W * R := by field_simp
      have e2 : 1 / R * (2 * B) = 2 * B / R := by ring
      rw [e1, e2]
      gcongr
    calc Q * E / V ≤ Q * (Ξ * faceSizeSum (openEdges a) U +
          (3 ^ d * (4 * d * marginSizeSum (openEdges a) U) * R +
            2 * (2 * V * ((d : ℝ) * (lam : ℝ)⁻¹ * Ξ ^ 2)) / R) / 2) / V := by gcongr
      _ = _ := by
          field_simp
          ring
  linarith

/-- **The pointwise comparison with the unresolved event**, with conductances. -/
theorem sum_mul_le_envIndicator (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : TriadicCube d) (q ξ : Fin d → ℝ) :
    ∑ i, q i * ξ i ≤
      (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
        then -envCubeMu a U q else 0) +
      (1 * envCubeNu a U ξ +
        (∑ i, |q i|) * (∑ i, |ξ i|) / U.latticeVolume * faceSizeSum (openEdges a) U +
        2 * d * 3 ^ d * (∑ i, |q i|) * √((3 : ℝ) ^ U.scale) / U.latticeVolume *
          marginSizeSum (openEdges a) U +
        |∑ i, q i * ξ i| * (LargePartitionSize U).indicator 1 (openEdges a) +
        (|∑ i, q i * ξ i| / (3 : ℝ) ^ U.scale +
          2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2 /
            √((3 : ℝ) ^ U.scale))) := by
  have hV0 := U.latticeVolume_pos
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hF := faceSizeSum_nonneg (openEdges a) U
  have hM := marginSizeSum_nonneg (openEdges a) U
  have hI0 : (0 : ℝ) ≤ (LargePartitionSize U).indicator 1 (openEdges a) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hν0 := envCubeNu_nonneg a U ξ
  have hQ0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΞ0 : 0 ≤ ∑ i, |ξ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc2 : 0 ≤ (∑ i, |q i|) * (∑ i, |ξ i|) / U.latticeVolume * faceSizeSum (openEdges a) U := by
    positivity
  have hc3 : 0 ≤ 2 * d * 3 ^ d * (∑ i, |q i|) * √((3 : ℝ) ^ U.scale) / U.latticeVolume *
      marginSizeSum (openEdges a) U := by positivity
  have hc4 : 0 ≤ |∑ i, q i * ξ i| * (LargePartitionSize U).indicator 1 (openEdges a) := by
    positivity
  have hc5 : 0 ≤ |∑ i, q i * ξ i| / (3 : ℝ) ^ U.scale +
      2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2 / √((3 : ℝ) ^ U.scale) := by
    positivity
  by_cases hU : PartitionResolved (openEdges a) U
  · rw [if_pos ⟨hP, hU⟩]
    have h := sum_mul_le_neg_envCubeMu_add_envCubeNu hd hP hU q ξ
    linarith
  · rw [if_neg fun h => hU h.2]
    rw [Set.indicator_of_mem (mem_largePartitionSize_of_not_resolved hP hU), Pi.one_apply,
      mul_one]
    have := le_abs_self (∑ i, q i * ξ i)
    linarith

/-- **The duality inequality in expectation**, for the cubes at the origin, with conductances. The
error term `3^d |q|₁ |ξ|₁² / 2` of the unit statement is `2 d λ⁻¹ |q|₁ |ξ|₁²`. -/
theorem exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (q ξ : Fin d → ℝ) (m : ℕ),
      ∑ i, q i * ξ i ≤ envCubeMuMean h m q + envCubeNuMean h m ξ +
        ((∑ i, |q i|) * (∑ i, |ξ i|) * C + 2 * d * 3 ^ d * (∑ i, |q i|) * C +
          |∑ i, q i * ξ i| + 2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2) /
            √((3 : ℝ) ^ m) +
        |∑ i, q i * ξ i| * C * Real.exp (-c * (3 : ℝ) ^ m) := by
  have hd := h.two_le
  have hpc := h.supercritical
  have hd0 : 0 < d := by omega
  obtain ⟨CF, hCF, hfac⟩ := exists_integral_sum_faces_le hd hpc
  obtain ⟨CM, hCM, hmar⟩ := exists_integral_sum_margin_le hd hpc
  obtain ⟨Cr, cr, hcr, hres⟩ := exists_measure_not_resolved_le hd hpc
  refine ⟨max (max CF CM) (max Cr 0), cr, by positivity, hcr, fun q ξ m => ?_⟩
  set C := max (max CF CM) (max Cr 0) with hCdef
  have hCF' : CF ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCM' : CM ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCr' : Cr ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  set U : TriadicCube d := ⟨m, 0⟩ with hUdef
  set μ := latticeBondLaw d (openProbability P₀) with hμ
  set ν := environmentLaw d lam P₀ h.carried with hν
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_environmentLaw (d := d) h.carried
  set Q := ∑ i, |q i| with hQ
  set Ξ := ∑ i, |ξ i| with hΞ
  set s := ∑ i, q i * ξ i with hs
  set V := U.latticeVolume with hV
  set R := √((3 : ℝ) ^ m) with hR
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hV0 : 0 < V := U.latticeVolume_pos
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRR : R ^ 2 = (3 : ℝ) ^ m := Real.sq_sqrt (by positivity)
  have hVm : V = ((3 : ℝ) ^ m) ^ d := rfl
  have h3R : R ≤ (3 : ℝ) ^ m := by
    have h1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    rw [hR]
    calc √((3 : ℝ) ^ m) ≤ √((3 : ℝ) ^ m * 3 ^ m) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 ^ m := Real.sqrt_mul_self (by positivity)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the pointwise inequality, almost surely
  have hae : ∀ᵐ a ∂ν, s ≤ (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U
      then -envCubeMu a U q else 0) + (1 * envCubeNu a U ξ +
        Q * Ξ / V * faceSizeSum (openEdges a) U +
        2 * d * 3 ^ d * Q * R / V * marginSizeSum (openEdges a) U +
        |s| * (LargePartitionSize U).indicator 1 (openEdges a) +
        (|s| / (3 : ℝ) ^ U.scale + 2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2 / R)) := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a hP
    exact sum_mul_le_envIndicator hd0 hP U q ξ
  have hi₂ : Integrable (fun ω => faceSizeSum ω U) μ := (hfac U).1
  have hi₃ : Integrable (fun ω => marginSizeSum ω U) μ := (hmar U).1
  have hi₄ : Integrable ((LargePartitionSize U).indicator (1 : Configuration d → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_largePartitionSize U)
  have hint := le_integral_add_of_ae_le (integrable_neg_envCubeMu_indicator h U q)
    (integrable_envCubeNu h.carried U ξ)
    (integrable_comp_openEdges h hi₂) (integrable_comp_openEdges h hi₃)
    (integrable_comp_openEdges h hi₄) _ _ _ _ _ hae
  rw [← envCubeMuMean_eq_integral h m q, one_mul,
    integral_comp_openEdges h hi₂, integral_comp_openEdges h hi₃,
    integral_comp_openEdges h hi₄] at hint
  -- the expectations of the error terms
  have hF : ∫ ω, faceSizeSum ω U ∂μ ≤ C * ((3 : ℝ) ^ m) ^ (d - 1) :=
    (hfac U).2.trans (mul_le_mul_of_nonneg_right hCF' (by positivity))
  have hM : ∫ ω, marginSizeSum ω U ∂μ ≤ C * ((3 : ℝ) ^ m) ^ (d - 1) :=
    (hmar U).2.trans (mul_le_mul_of_nonneg_right hCM' (by positivity))
  have hA : ∫ ω, (LargePartitionSize U).indicator (1 : Configuration d → ℝ) ω ∂μ ≤
      C * Real.exp (-cr * (3 : ℝ) ^ m) := by
    rw [integral_indicator_one (measurableSet_largePartitionSize U), measureReal_def]
    have hsub : LargePartitionSize U ≤ᵐ[μ]
        {ω | ∃ z ∈ U.vertices, U.scale < (partitionCube ω z).scale} := by
      filter_upwards [ae_partitionEvent hd hpc] with ω hP
      rintro ⟨z, hz, hlt⟩
      refine ⟨z, (U.mem_toIntegerCube_vertices z).1 hz, ?_⟩
      rw [stoppingSize_goodCubes_eq hP z] at hlt
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hlt
    have h1 := (measure_mono_ae hsub).trans (hres U)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal'] at h2
    exact h2.trans (max_le (mul_le_mul_of_nonneg_right hCr' (Real.exp_pos _).le)
      (by positivity))
  have hVd : ((3 : ℝ) ^ m) ^ (d - 1) / V = 1 / (3 : ℝ) ^ m := by
    rw [hVm]
    have h3 : (0 : ℝ) < 3 ^ m := by positivity
    rw [show ((3 : ℝ) ^ m) ^ d = ((3 : ℝ) ^ m) ^ (d - 1) * 3 ^ m by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    field_simp
  have hcF : Q * Ξ / V * ∫ ω, faceSizeSum ω U ∂μ ≤ Q * Ξ * C / R := by
    calc Q * Ξ / V * ∫ ω, faceSizeSum ω U ∂μ ≤ Q * Ξ / V * (C * ((3 : ℝ) ^ m) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = Q * Ξ * C * (((3 : ℝ) ^ m) ^ (d - 1) / V) := by ring
      _ = Q * Ξ * C / (3 : ℝ) ^ m := by rw [hVd]; ring
      _ ≤ Q * Ξ * C / R := div_le_div_of_nonneg_left (by positivity) hR0 h3R
  have hcM : 2 * d * 3 ^ d * Q * R / V * ∫ ω, marginSizeSum ω U ∂μ ≤
      2 * d * 3 ^ d * Q * C / R := by
    calc 2 * d * 3 ^ d * Q * R / V * ∫ ω, marginSizeSum ω U ∂μ
        ≤ 2 * d * 3 ^ d * Q * R / V * (C * ((3 : ℝ) ^ m) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2 * d * 3 ^ d * Q * C * R * (((3 : ℝ) ^ m) ^ (d - 1) / V) := by ring
      _ = 2 * d * 3 ^ d * Q * C * R / (3 : ℝ) ^ m := by rw [hVd]; ring
      _ = 2 * d * 3 ^ d * Q * C / R := by
          rw [← hRR]
          field_simp
  have hcA : |s| * ∫ ω, (LargePartitionSize U).indicator (1 : Configuration d → ℝ) ω ∂μ ≤
      |s| * C * Real.exp (-cr * (3 : ℝ) ^ m) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have hc5 : |s| / (3 : ℝ) ^ U.scale ≤ |s| / R :=
    div_le_div_of_nonneg_left (abs_nonneg _) hR0 h3R
  have hfin : (Q * Ξ * C + 2 * d * 3 ^ d * Q * C + |s| + 2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2) / R =
      Q * Ξ * C / R + 2 * d * 3 ^ d * Q * C / R + |s| / R +
        2 * d * (lam : ℝ)⁻¹ * Q * Ξ ^ 2 / R := by
    field_simp
  have hcA' : |s| * ∫ ω, (LargePartitionSize U).indicator (fun _ => (1 : ℝ)) ω ∂μ ≤
      |s| * C * Real.exp (-cr * (3 : ℝ) ^ m) := hcA
  have hnu : ∫ a, envCubeNu a U ξ ∂ν = envCubeNuMean h m ξ := rfl
  rw [hnu] at hint
  rw [hfin]
  linarith

/-- **The duality inequality between the limits** (Armstrong and Dario, Section 5, after
Definition 5.1, with conductances): `q · ξ ≤ lim E[-μ(□_m, q)] + lim E[ν(□_m, ξ)]`. -/
theorem sum_mul_le_envCubeMuLimit_add_envCubeNuLimit [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (q ξ : Fin d → ℝ) :
    ∑ i, q i * ξ i ≤ envCubeMuLimit h q + envCubeNuLimit h ξ := by
  obtain ⟨C, c, hC, hc, hineq⟩ := exists_sum_mul_le_envCubeMuMean_add_envCubeNuMean h
  set K := (∑ i, |q i|) * (∑ i, |ξ i|) * C + 2 * d * 3 ^ d * (∑ i, |q i|) * C +
    |∑ i, q i * ξ i| + 2 * d * (lam : ℝ)⁻¹ * (∑ i, |q i|) * (∑ i, |ξ i|) ^ 2
  have hlim : Tendsto (fun m : ℕ => envCubeMuMean h m q + envCubeNuMean h m ξ +
      K / √((3 : ℝ) ^ m) + |∑ i, q i * ξ i| * C * Real.exp (-c * (3 : ℝ) ^ m)) atTop
      (𝓝 (envCubeMuLimit h q + envCubeNuLimit h ξ + K * 0 +
        |∑ i, q i * ξ i| * C * 0)) := by
    refine (((tendsto_envCubeMuLimit h q).add (tendsto_envCubeNuLimit h ξ)).add ?_).add
      ((tendsto_exp_neg_mul_three_pow hc).const_mul _)
    have := tendsto_one_div_sqrt_three_pow_atTop.const_mul K
    simpa only [mul_one_div] using this
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun m => hineq q ξ m

/-- **Lower bound for the limit of `-μ`** with conductances: if `ā = σ I`, then
`|q|² / (2σ) ≤ lim E[-μ(□_m, q)]` (from the duality inequality with `ξ = q / σ`). -/
theorem envCubeMuLimit_ge_of_envCubeAhom_eq_smul_one [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {σ : ℝ} (hσ : 0 < σ)
    (hA : envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ)) (q : Fin d → ℝ) :
    (∑ i, q i ^ 2) / (2 * σ) ≤ envCubeMuLimit h q := by
  have hdual := sum_mul_le_envCubeMuLimit_add_envCubeNuLimit h q (σ⁻¹ • q)
  rw [envCubeNuLimit_eq_envCubeAhom h, hA] at hdual
  have hsum : ∑ i, ∑ j, (σ⁻¹ • q) i * (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * (σ⁻¹ • q) j =
      σ⁻¹ * ∑ i, q i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by
      simp [Matrix.one_apply_ne' hji]) (fun h => absurd (Finset.mem_univ i) h)]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply_eq]
    field_simp
  have hlhs : ∑ i, q i * (σ⁻¹ • q) i = σ⁻¹ * ∑ i, q i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, hlhs] at hdual
  have e : (∑ i, q i ^ 2) / (2 * σ) =
      σ⁻¹ * ∑ i, q i ^ 2 - 1 / 2 * (σ⁻¹ * ∑ i, q i ^ 2) := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Two-sided bounds for the limit of `-μ`** with conductances (the bounds of (5.1) for `μ`):
`c |q|² ≤ lim E[-μ(□_m, q)] ≤ C |q|₁²`. -/
theorem exists_envCubeMuLimit_two_sided [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q : Fin d → ℝ,
      c * ∑ i, q i ^ 2 ≤ envCubeMuLimit h q ∧ envCubeMuLimit h q ≤ C * (∑ i, |q i|) ^ 2 := by
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  obtain ⟨C, hC, hup⟩ := exists_envCubeMuLimit_bounds h
  refine ⟨1 / (2 * σ), C, by positivity, hC, fun q => ⟨?_, (hup q).2⟩⟩
  have hlow := envCubeMuLimit_ge_of_envCubeAhom_eq_smul_one h hσ hA q
  calc 1 / (2 * σ) * ∑ i, q i ^ 2 = (∑ i, q i ^ 2) / (2 * σ) := by ring
    _ ≤ _ := hlow

end Rigidity.Conductance
