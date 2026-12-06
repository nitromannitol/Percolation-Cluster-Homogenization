import PercolationClusterHomogenization.Proofs.Conductance.CoarseEnergyMomentsEnv
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSubcubeCrossing

/-!
# Pairings on a cube and on its subcubes with conductances

The weighted version of `Proofs/Cluster/GeneralSubcubeCrossing.lean`: Step 2 of the proof of
Lemma 5.7 of Armstrong and Dario (display (5.29)), in every dimension `d ≥ 2`. For a triadic cube
`U`, a scale `n ≤ scale U`, a field `g` with `|g| ≤ G` and the minimizer `u(·, U, q)` of the
weighted `μ` (`envCubeMuMinimizer`, zero off the partition event and the resolved cubes), the
expectation under the environment law of the square of the crossing term
`⟨∇[u]_𝒫, g⟩_U - ∑_V ⟨∇[u]_𝒫, g⟩_V` is at most
`C G² |q|² (|U| / 3ⁿ) |U| |U|^{1/a}`
(`exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le`).

The deterministic bound of the pairings by the unweighted energy of the coarsening
(`latticeEdgePairing_sub_sum_subcubesAt_sq_le`) and the bound of the energy of the coarsening by
`K² X^{1/a} B(w, w)` (`sum_gradNormIn_coarse_sq_le_rpow`) do not involve the conductances and are
used as they are, with `B` the unweighted energy `cubeForm`. The conductances enter in the energy
of the minimizer: `B(u, u) ≤ λ⁻¹ B_a(u, u)` (`lam_mul_cubeForm_le_envForm`) and
`B_a(u, u) = -2 |U| μ ≤ 2 |U| λ⁻¹ d² C₃² |q|² |U|⁻¹ ∑ size^{2d-2}`
(`neg_envCubeMu_le_envCubeMuBound_mul`), so that
`B(u, u) ≤ 2 λ⁻² d² C₃² |q|² ∑_U size^{2d-1}` (`cubeForm_envCubeMuMinimizer_le`): the constants of
the unit statements are multiplied by `λ⁻²`, in `sum_gradNormIn_coarse_envCubeMuMinimizer_le_rpow`,
`exists_lintegral_coarse_envCubeMuMinimizer_le` and the final bound. The transfer of the moments
of the partition sizes to the environment law is
`lintegral_ofReal_le_of_ae_le_partitionSizeSum` (`CoarseEnergyMomentsEnv.lean`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The Dirichlet energy of the minimizer of `μ` by the partition sizes, with conductances**:
`B(u, u) ≤ 2 λ⁻² d² C₃² |q|² ∑_U size^{2d-1}` for the unweighted energy `B` (the unit bound times
`λ⁻²`). -/
theorem cubeForm_envCubeMuMinimizer_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    cubeForm (openEdges a) U (envCubeMuMinimizer a U q) (envCubeMuMinimizer a U q) ≤
      2 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) *
        partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hL : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 hlam.le
  obtain ⟨hu, hvar⟩ := envCubeMuMinimizer_spec hd hP hU q
  have hμ := envCubeMu_eq_of_forall_envForm_eq hd hP hU hu hvar
  have hneg := neg_envCubeMu_le_envCubeMuBound_mul hd hP hU q
  have hvol := U.latticeVolume_pos
  have hlf := lam_mul_cubeForm_le_envForm a U (envCubeMuMinimizer a U q)
  set u := envCubeMuMinimizer a U q with hudef
  set Bw := envForm a (crossingClusterVertices (openEdges a) U) u u with hBw
  set Bu := cubeForm (openEdges a) U u u with hBu
  have hΛ : cubeMuBound (openEdges a) U * U.latticeVolume ≤
      d * d * coarseGradConstant d ^ 2 *
        partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) := by
    rw [cubeMuBound, div_mul_cancel₀ _ hvol.ne']
    exact mul_le_mul_of_nonneg_left (partitionSizeSum_le_succ hP _ hd) (by positivity)
  rw [hμ] at hneg
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have h1 : Bw ≤ 2 * (envCubeMuBound a U * U.latticeVolume) * ∑ i, q i ^ 2 := by
    rw [neg_div, neg_neg, div_le_iff₀ hvol] at hneg
    nlinarith
  have h2 : envCubeMuBound a U * U.latticeVolume ≤ (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 *
      partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1)) := by
    unfold envCubeMuBound
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hΛ hL
  have h3 : Bu ≤ (lam : ℝ)⁻¹ * Bw := by
    have : Bu = (lam : ℝ)⁻¹ * ((lam : ℝ) * Bu) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlf hL
  calc Bu ≤ (lam : ℝ)⁻¹ * Bw := h3
    _ ≤ (lam : ℝ)⁻¹ * (2 * ((lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1))) *
            ∑ i, q i ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hL
        gcongr
    _ = _ := by ring

/-- **The energy of the coarsened minimizer of `μ` with conductances, pointwise**:
`∑_U |∇[u]_𝒫|² ≤ 2 λ⁻² d² C₃⁴ |q|² |U| X^{1/a}`, `X = ∑_U size^{(2d-1) 2a}`. -/
theorem sum_gradNormIn_coarse_envCubeMuMinimizer_le_rpow (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : TriadicCube d) (q : Fin d → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ x ∈ U.toIntegerCube.vertices, gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤
      2 * (d * d * coarseGradConstant d ^ 2) * coarseGradConstant d ^ 2 * ((lam : ℝ)⁻¹) ^ 2 *
        (∑ i, q i ^ 2) * U.latticeVolume *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices ((2 * d - 1) * (2 * n)) ^
            (1 / (n : ℝ)) := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  set X := partitionSizeSum (openEdges a) U.toIntegerCube.vertices ((2 * d - 1) * (2 * n))
    with hX
  have hX0 : 0 ≤ X := partitionSizeSum_nonneg _ _
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hR0 : 0 ≤ 2 * (d * d * coarseGradConstant d ^ 2) * coarseGradConstant d ^ 2 *
      ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) * U.latticeVolume * X ^ (1 / (n : ℝ)) := by
    have := U.latticeVolume_pos
    have := Real.rpow_nonneg hX0 (1 / (n : ℝ))
    positivity
  by_cases hU : PartitionResolved (openEdges a) U
  · have hM := sum_gradNormIn_coarse_sq_le_rpow hd hP hU (envCubeMuMinimizer a U q)
      (a := 2 * n) (by omega)
    have hB := cubeForm_envCubeMuMinimizer_le hd hP hU q
    have hS := partitionSizeSum_le_card_mul_rpow (ω := openEdges a) U.toIntegerCube.vertices hn
    rw [← hX] at hM hS
    have hcard : (U.toIntegerCube.vertices.card : ℝ) = U.latticeVolume :=
      U.card_toIntegerCube_vertices
    rw [hcard] at hS
    have hr : X ^ (1 / ((2 * n : ℕ) : ℝ)) * X ^ (1 / ((2 * n : ℕ) : ℝ)) = X ^ (1 / (n : ℝ)) := by
      rw [← Real.rpow_add' hX0]
      · congr 1
        have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        push_cast
        field_simp
        ring
      · have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        positivity
    have hXr := Real.rpow_nonneg hX0 (1 / ((2 * n : ℕ) : ℝ))
    have hB0 := cubeForm_self_nonneg (ω := openEdges a) (envCubeMuMinimizer a U q)
    refine hM.trans ?_
    calc coarseGradConstant d ^ 2 * (X ^ (1 / ((2 * n : ℕ) : ℝ)) *
          cubeForm (openEdges a) U (envCubeMuMinimizer a U q) (envCubeMuMinimizer a U q))
        ≤ coarseGradConstant d ^ 2 * (X ^ (1 / ((2 * n : ℕ) : ℝ)) *
          (2 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) *
            (U.latticeVolume * X ^ (1 / ((2 * n : ℕ) : ℝ))))) := by
          gcongr
          exact hB.trans (mul_le_mul_of_nonneg_left hS (by positivity))
      _ = 2 * (d * d * coarseGradConstant d ^ 2) * coarseGradConstant d ^ 2 *
          ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) * U.latticeVolume *
          (X ^ (1 / ((2 * n : ℕ) : ℝ)) * X ^ (1 / ((2 * n : ℕ) : ℝ))) := by
          ring
      _ = _ := by rw [hr]
  · have h0 : envCubeMuMinimizer a U q = 0 := by
      rw [envCubeMuMinimizer, dif_neg fun h => hU h.2.2]
    rw [h0]
    simp only [map_zero, Pi.zero_apply]
    have hz : ∀ x, gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
        (fun _ => (0 : ℝ)) x ^ 2 = 0 := fun x => by simp [gradNormIn]
    simp only [hz, Finset.sum_const_zero]
    exact hR0

/-- **The expected energy of the coarsened minimizers of `μ`, uniformly** (proof of Lemma 5.7): `C`
is chosen before `P₀`. -/
theorem exists_lintegral_coarse_envCubeMuMinimizer_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ x, ENNReal.ofReal (∑ z ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) V (envCubeMuMinimizer x V q)
              (partitionAnchor (openEdges x) y)) z ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * V.latticeVolume *
          V.latticeVolume ^ (1 / (a : ℝ))) := by
  have hd0 : 0 < d := by omega
  have hlam : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨Cτ, hCτ0, hgen⟩ := lintegral_ofReal_le_of_ae_le_partitionSizeSum_unif hd hpc ha
    ((2 * d - 1) * (2 * a))
  set K : ℝ := 2 * (d * d * coarseGradConstant d ^ 2) * coarseGradConstant d ^ 2 *
    ((lam : ℝ)⁻¹) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * Cτ ^ (1 / (a : ℝ)), by positivity, fun P₀ h hp V q => ?_⟩
  subst hp
  have hgen := hgen P₀ h rfl
  set P : ℝ := ∑ i, q i ^ 2 with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
  have hvol := V.latticeVolume_pos
  have hM : 0 ≤ K * P * V.latticeVolume := by positivity
  refine (hgen V.toIntegerCube.vertices (K * P * V.latticeVolume) hM _ ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_partitionEvent_environmentLaw h] with x hPx
    refine (sum_gradNormIn_coarse_envCubeMuMinimizer_le_rpow hd0 hPx V q ha).trans (le_of_eq ?_)
    rw [hK]
  · rw [V.card_toIntegerCube_vertices]
    congr 1
    ring

/-- **The expected energy of the coarsened minimizers of `μ` with conductances** (Armstrong and
Dario, display (4.24), in expectation, every dimension `d ≥ 2`): for every `a ≥ 1`,
`E[∑_{x ∈ V} |∇[u(·, V, q)]_𝒫|²(x)] ≤ C |q|² |V| |V|^{1/a}`; the constant of the unit statement
multiplied by `λ⁻²`. -/
theorem exists_lintegral_coarse_envCubeMuMinimizer_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : TriadicCube d) (q : Fin d → ℝ),
      ∫⁻ x, ENNReal.ofReal (∑ z ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) V (envCubeMuMinimizer x V q)
              (partitionAnchor (openEdges x) y)) z ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * V.latticeVolume *
          V.latticeVolume ^ (1 / (a : ℝ))) := by
  obtain ⟨C, hC0, H⟩ :=
    exists_lintegral_coarse_envCubeMuMinimizer_le_unif (lam := lam) h.two_le h.supercritical ha
  exact ⟨C, hC0, H P₀ h rfl⟩

/-- **Pairings on a cube and on its subcubes, in expectation, uniformly** (proof of Lemma 5.7): `C`
is chosen before `P₀`. -/
theorem exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le_unif [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ (q : Fin d → ℝ)
      (g : Vertex d → Fin d → ℝ) (G : ℝ), (∀ x i, |g x i| ≤ G) →
      ∫⁻ x, ENNReal.ofReal ((latticeEdgePairing U.toIntegerCube.vertices g
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y)) -
          ∑ V ∈ U.subcubesAt n, latticeEdgePairing V.toIntegerCube.vertices g
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y))) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * G ^ 2 * (∑ i, q i ^ 2) * (U.latticeVolume / 3 ^ n) *
          U.latticeVolume * U.latticeVolume ^ (1 / (a : ℝ))) := by
  obtain ⟨C, hC, hE⟩ := exists_lintegral_coarse_envCubeMuMinimizer_le_unif hd hpc ha
  refine ⟨2 * d * C, by positivity, fun P₀ h hp U n hn q g G hg => ?_⟩
  subst hp
  have hE := hE P₀ h rfl
  set μ := environmentLaw d lam P₀ h.carried with hμ
  have hv : 0 ≤ U.latticeVolume / 3 ^ n := div_nonneg U.latticeVolume_pos.le (by positivity)
  have hpoint : ∀ x : Environment d lam, ENNReal.ofReal ((latticeEdgePairing
        U.toIntegerCube.vertices g
        (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
          (partitionAnchor (openEdges x) y)) -
      ∑ V ∈ U.subcubesAt n, latticeEdgePairing V.toIntegerCube.vertices g
        (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
          (partitionAnchor (openEdges x) y))) ^ 2) ≤
      ENNReal.ofReal (2 * d * G ^ 2 * (U.latticeVolume / 3 ^ n)) *
        ENNReal.ofReal (∑ z ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y)) z ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((latticeEdgePairing_sub_sum_subcubesAt_sq_le hn hg _).trans
      (le_of_eq ?_))
    ring
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * d * G ^ 2 * (U.latticeVolume / 3 ^ n)) *
        ENNReal.ofReal (∑ z ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y)) z ^ 2) ∂μ :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (2 * d * G ^ 2 * (U.latticeVolume / 3 ^ n)) *
        ∫⁻ x, ENNReal.ofReal (∑ z ∈ U.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y)) z ^ 2) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * d * G ^ 2 * (U.latticeVolume / 3 ^ n)) *
        ENNReal.ofReal (C * (∑ i, q i ^ 2) * U.latticeVolume *
          U.latticeVolume ^ (1 / (a : ℝ))) := by
        gcongr
        exact hE U q
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **Pairings on a cube and on its subcubes, in expectation, with conductances** (Armstrong and
Dario, proof of Lemma 5.7, Step 2, every dimension `d ≥ 2`): for a field `g` with `|g| ≤ G` and
every `a ≥ 1`,
`E[(⟨∇[u(·, U, q)]_𝒫, g⟩_U - ∑_V ⟨∇[u(·, U, q)]_𝒫, g⟩_V)²] ≤
  C G² |q|² (|U| / 3ⁿ) |U| |U|^{1/a}`. -/
theorem exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le [NeZero d]
    {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀) {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : TriadicCube d) (n : ℕ), n ≤ U.scale → ∀ (q : Fin d → ℝ)
      (g : Vertex d → Fin d → ℝ) (G : ℝ), (∀ x i, |g x i| ≤ G) →
      ∫⁻ x, ENNReal.ofReal ((latticeEdgePairing U.toIntegerCube.vertices g
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y)) -
          ∑ V ∈ U.subcubesAt n, latticeEdgePairing V.toIntegerCube.vertices g
            (fun y => cubeExtend (openEdges x) U (envCubeMuMinimizer x U q)
              (partitionAnchor (openEdges x) y))) ^ 2)
          ∂(environmentLaw d lam P₀ h.carried) ≤
        ENNReal.ofReal (C * G ^ 2 * (∑ i, q i ^ 2) * (U.latticeVolume / 3 ^ n) *
          U.latticeVolume * U.latticeVolume ^ (1 / (a : ℝ))) := by
  obtain ⟨C, hC, H⟩ :=
    exists_lintegral_latticeEdgePairing_sub_sum_subcubesAt_le_unif (lam := lam) h.two_le
      h.supercritical ha
  exact ⟨C, hC, H P₀ h rfl⟩

end Rigidity.Conductance
