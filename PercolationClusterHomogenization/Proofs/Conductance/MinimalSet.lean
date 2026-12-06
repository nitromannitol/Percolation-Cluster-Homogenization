import PercolationClusterHomogenization.Proofs.Conductance.MuDuality
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMinimalSet

/-!
# Lemma 5.3 of Armstrong and Dario with conductances

The weighted analogue of `Proofs/Cluster/GeneralMinimalSet.lean`. For a triadic cube `U` of `ℤᵈ`
and an environment `a`, let `ω(U, q) = ν(U, ā⁻¹ q) - μ(U, q) - q · ā⁻¹ q` (`envCubeOmega`, with
`ν` and `μ` replaced by `0` off the event that the partition of `openEdges a` exists and resolves
`U`) and `ρ(U) = sup_q |q|⁻² ω(U, q)₊` (`envCubeRho`), where `ā = envCubeAhom h`. Lemma 5.3
(display (5.6)) bounds `|μ(U, q) + (1/2) q · ā⁻¹ q|` and `|ν(U, ā⁻¹ q) - (1/2) q · ā⁻¹ q|` by
`C |q|² ρ(U)^{1/2}` plus random errors (`env_cube_minimalset`, in `MinimalSetBounds`). This file
has the quadratic dependence of `μ` and `ν` on the slope, the comparison error `Y(U)` and the
bound `Λ(U)`; `MinimalSetBounds` has `ω`, `ρ` and Lemma 5.3.

The conductance-free parts of the unit file are reused: the linearity of the coarse pairing
(`cubeCoarsePairing_eq_sum_single`), the Young lemma `le_two_mul_of_forall_le_div_add_mul`, the
sums `faceSizeSum`, `marginSizeSum` at `openEdges a`, and the bound `cubeMuBound`.

The conductances change the constants of the two random bounds, exactly as in `MuDuality`:

* the bound `-μ(U, r) ≤ Λ(U) |r|²` of Lemma 4.4 has `Λ(U) = λ⁻¹ cubeMuBound (openEdges a) U`
  (`envCubeMuBound`; the factor `λ⁻¹` of `neg_envCubeMu_le`);
* the error of the comparison `q · ξ ≤ -μ(U, q) + ν(U, ξ) + |q|₁ |ξ|₁ Y(U)` (Corollary 4.6,
  display (4.29)) is `Y(U) = 3^{-n} + |U|⁻¹ ∑_{x ∈ ∂U} size + 4 d (3^d λ⁻¹ |U|⁻¹ ∑_{z near ∂U}
  size^{2d-2})^{1/2}`, with the last term instead of the unit
  `2 · 3^d (d |U|⁻¹ ∑_{z near ∂U} size^{2d-2})^{1/2}` (`envCubeComparisonError`), because the
  energy of the maximizer is bounded by `B(v, v) ≤ 2 d λ⁻¹ |U| |ξ|₁²` instead of
  `2 |U| (3^d / 4) |ξ|₁²` (`envCubeNu_le`, `lam_mul_cubeForm_le_envForm`).

The statement of Lemma 5.3 keeps the form of the unit statement, with these `Λ` and `Y`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped ENNReal Classical Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Polarization of the weighted `μ`.** On the partition event and for a resolved cube,
`μ(U, ·)` is the quadratic form
`μ(U, q) = (1/2) ∑_{i,j} qᵢ qⱼ (μ(U, eᵢ + eⱼ) - μ(U, eᵢ) - μ(U, eⱼ))`. -/
theorem envCubeMu_eq_sum_polarization (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q : Fin d → ℝ) :
    envCubeMu a U q = 1 / 2 * ∑ i, ∑ j, q i * q j *
      (envCubeMu a U (Pi.single i 1 + Pi.single j 1) - envCubeMu a U (Pi.single i 1) -
        envCubeMu a U (Pi.single j 1)) := by
  have hex : ∀ i : Fin d, ∃ u ∈ envCubeHarmonic a U, ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w u =
        cubeCoarsePairing (openEdges a) U (Pi.single i 1) w := fun i => by
    obtain ⟨u, hu, hvar, -⟩ := exists_envCubeMu_minimizer hd hP hU (Pi.single i 1)
    exact ⟨u, hu, hvar⟩
  choose u hu hvar using hex
  have hvol := U.latticeVolume_pos
  have hq : envCubeMu a U q =
      -(envForm a (crossingClusterVertices (openEdges a) U) (∑ i, q i • u i) (∑ i, q i • u i) /
        2) / U.latticeVolume := by
    refine envCubeMu_eq_of_forall_envForm_eq hd hP hU
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)) fun w hw => ?_
    rw [map_sum, cubeCoarsePairing_eq_sum_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hvar i w hw]
  have hpair : ∀ i j, envCubeMu a U (Pi.single i 1 + Pi.single j 1) =
      -(envForm a (crossingClusterVertices (openEdges a) U) (u i + u j) (u i + u j) / 2) /
        U.latticeVolume := by
    intro i j
    refine envCubeMu_eq_of_forall_envForm_eq hd hP hU (Submodule.add_mem _ (hu i) (hu j))
      fun w hw => ?_
    rw [map_add, hvar i w hw, hvar j w hw]
    have h := cubeCoarsePairing_smul_add_smul (ω := openEdges a) (U := U) (Pi.single i 1)
      (Pi.single j 1) 1 1 w
    simp only [one_smul, one_mul] at h
    rw [h]
  have hone : ∀ i, envCubeMu a U (Pi.single i 1) =
      -(envForm a (crossingClusterVertices (openEdges a) U) (u i) (u i) / 2) /
        U.latticeVolume :=
    fun i => envCubeMu_eq_of_forall_envForm_eq hd hP hU (hu i) (hvar i)
  have hexp : envForm a (crossingClusterVertices (openEdges a) U) (∑ i, q i • u i)
      (∑ i, q i • u i) = ∑ i, ∑ j, q i * q j *
        envForm a (crossingClusterVertices (openEdges a) U) (u i) (u j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [envForm_symm a (crossingClusterVertices (openEdges a) U) (u j) (u i)]
    ring
  have hBij : ∀ i j, envCubeMu a U (Pi.single i 1 + Pi.single j 1) -
      envCubeMu a U (Pi.single i 1) - envCubeMu a U (Pi.single j 1) =
      -(envForm a (crossingClusterVertices (openEdges a) U) (u i) (u j) /
        U.latticeVolume) := by
    intro i j
    rw [hpair i j, hone i, hone j]
    simp only [map_add, LinearMap.add_apply]
    rw [envForm_symm a (crossingClusterVertices (openEdges a) U) (u j) (u i)]
    field_simp
    ring
  rw [hq, hexp]
  simp only [hBij]
  have e : ∑ i, ∑ j, q i * q j * -(envForm a (crossingClusterVertices (openEdges a) U) (u i)
      (u j) / U.latticeVolume) = -(∑ i, ∑ j, q i * q j *
        envForm a (crossingClusterVertices (openEdges a) U) (u i) (u j)) / U.latticeVolume := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  ring

/-- On a resolved cube `μ` is a quadratic form in the slope. -/
theorem isSlopeQuadratic_envCubeMu (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) : IsSlopeQuadratic (envCubeMu a U) :=
  fun q => envCubeMu_eq_sum_polarization hd hP hU q

/-- `ν` is a quadratic form in the slope. -/
theorem isSlopeQuadratic_envCubeNu (a : Environment d lam) (U : TriadicCube d) :
    IsSlopeQuadratic (envCubeNu a U) :=
  fun ξ => envCubeNu_eq_sum_polarization a U ξ

/-- **The error of the comparison of `μ` and `ν`** on `U` with conductances, per unit of
`|q|₁ |ξ|₁`: `3^{-n} + |U|⁻¹ ∑_{x ∈ ∂U} size + 4 d (3^d λ⁻¹ |U|⁻¹ ∑_{z near ∂U} size^{2d-2})^{1/2}`.
The last term replaces the unit `2 · 3^d (d |U|⁻¹ ∑_{z near ∂U} size^{2d-2})^{1/2}`. -/
noncomputable def envCubeComparisonError (a : Environment d lam) (U : TriadicCube d) : ℝ :=
  1 / (3 : ℝ) ^ U.scale + faceSizeSum (openEdges a) U / U.latticeVolume +
    4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume)

/-- The comparison error of a cube is nonnegative. -/
theorem envCubeComparisonError_nonneg (a : Environment d lam) (U : TriadicCube d) :
    0 ≤ envCubeComparisonError a U := by
  have := faceSizeSum_nonneg (openEdges a) U
  have := U.latticeVolume_pos
  unfold envCubeComparisonError
  positivity

/-- **Comparison of `μ` and `ν`** (Armstrong and Dario, Corollary 4.6, display (4.29), one side,
with conductances): on the partition event and for a resolved cube,
`q · ξ ≤ -μ(U, q) + ν(U, ξ) + |q|₁ |ξ|₁ Y(U)`. -/
theorem sum_mul_le_neg_envCubeMu_add_envCubeNu_add_mul (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (q ξ : Fin d → ℝ) :
    ∑ i, q i * ξ i ≤ -envCubeMu a U q + envCubeNu a U ξ +
      (∑ i, |q i|) * (∑ i, |ξ i|) * envCubeComparisonError a U := by
  obtain ⟨v, hv, hvar, h1⟩ := exists_envCubeMu_le_envCubeNu_sub hd hP hU ξ q
  set Q := ∑ i, |q i| with hQ
  set Ξ := ∑ i, |ξ i| with hΞ
  set s := ∑ i, q i * ξ i with hs
  set V := U.latticeVolume with hV
  set F := faceSizeSum (openEdges a) U with hF
  set M := marginSizeSum (openEdges a) U with hM
  have hV0 : 0 < V := U.latticeVolume_pos
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : 0 ≤ M := marginSizeSum_nonneg (openEdges a) U
  have hL : (U.toIntegerCube.size : ℝ) = (3 : ℝ) ^ U.scale := U.cast_size_toIntegerCube
  rw [hL] at h1
  set E := cubeBoundaryError (openEdges a) U ξ v with hE
  set B := cubeForm (openEdges a) U v v with hB
  set W := ∑ z ∈ crossingClusterVertices (openEdges a) U,
    cubeBoundaryWeight (openEdges a) U z ^ 2 with hW
  have hface : ∑ i, (∑ x ∈ U.toIntegerCube.upperFace i,
        Ξ * 3 ^ (partitionCube (openEdges a) x).scale +
      ∑ x ∈ U.toIntegerCube.lowerFace i, Ξ * 3 ^ (partitionCube (openEdges a) x).scale) =
      Ξ * F := by
    rw [hF]
    unfold faceSizeSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => by rw [stoppingSize_goodCubes_eq hP x]
  have h3 : W ≤ 4 * d * M := by
    calc W ≤ ∑ z ∈ U.toIntegerCube.vertices, cubeBoundaryWeight (openEdges a) U z ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
      _ ≤ ∑ z ∈ U.toIntegerCube.vertices, 4 * d * ∑ i : Fin d,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
              (if (U.margin z i : ℝ) <
                  TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
                then 1 else 0) :=
          Finset.sum_le_sum fun z _ => cubeBoundaryWeight_sq_le hP U z
      _ = 4 * d * M := by rw [hM, marginSizeSum, Finset.mul_sum]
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
  have hτ : ∀ τ : ℝ, 0 < τ → E - Ξ * F ≤
      √(3 ^ d * 2 * d * M) ^ 2 / τ + (Ξ * √(2 * d * (lam : ℝ)⁻¹ * V)) ^ 2 * τ := by
    intro τ hτ
    have h2 := cubeBoundaryError_le hd hP hU ξ v hτ
    rw [hface] at h2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have a' : 3 ^ d * W / τ ≤ 3 ^ d * (4 * d * M) / τ := by gcongr
    have b : τ * (2 * B) ≤ τ * (2 * (2 * V * ((d : ℝ) * (lam : ℝ)⁻¹ * Ξ ^ 2))) := by gcongr
    have e1 : (3 ^ d * (4 * d * M) / τ +
        τ * (2 * (2 * V * ((d : ℝ) * (lam : ℝ)⁻¹ * Ξ ^ 2)))) / 2 =
        3 ^ d * 2 * d * M / τ + Ξ ^ 2 * (2 * d * (lam : ℝ)⁻¹ * V) * τ := by
      field_simp
      ring
    linarith
  have hEF := le_two_mul_of_forall_le_div_add_mul (Real.sqrt_nonneg _)
    (mul_nonneg hΞ0 (Real.sqrt_nonneg _)) hτ
  have hsq : √(3 ^ d * 2 * d * M) * √(2 * d * (lam : ℝ)⁻¹ * V) =
      2 * d * V * √(3 ^ d * (lam : ℝ)⁻¹ * M / V) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 3 ^ d * 2 * d * M * (2 * d * (lam : ℝ)⁻¹ * V) =
        (2 * d * V) ^ 2 * (3 ^ d * (lam : ℝ)⁻¹ * M / V) := by
      field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hE' : E ≤ Ξ * F + 2 * Ξ * (2 * d * V * √(3 ^ d * (lam : ℝ)⁻¹ * M / V)) := by
    have e : 2 * √(3 ^ d * 2 * d * M) * (Ξ * √(2 * d * (lam : ℝ)⁻¹ * V)) =
        2 * Ξ * (√(3 ^ d * 2 * d * M) * √(2 * d * (lam : ℝ)⁻¹ * V)) := by ring
    rw [e, hsq] at hEF
    linarith
  have hQE : Q * E / V ≤ Q * Ξ * (F / V) +
      Q * Ξ * (4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * M / V)) := by
    rw [div_le_iff₀ hV0]
    have hV' := hV0.ne'
    calc Q * E ≤ Q * (Ξ * F + 2 * Ξ * (2 * d * V * √(3 ^ d * (lam : ℝ)⁻¹ * M / V))) :=
          mul_le_mul_of_nonneg_left hE' hQ0
      _ = _ := by
          field_simp
          ring
  have hs_abs : |s| / (3 : ℝ) ^ U.scale ≤ Q * Ξ * (1 / (3 : ℝ) ^ U.scale) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (abs_sum_mul_le_sum_abs_mul q ξ) (by positivity)
  have hC : Q * Ξ * envCubeComparisonError a U = Q * Ξ * (1 / (3 : ℝ) ^ U.scale) +
      Q * Ξ * (F / V) + Q * Ξ * (4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * M / V)) := by
    unfold envCubeComparisonError
    ring
  rw [hC]
  linarith

/-- The bound `Λ(U) = λ⁻¹ d² C₃² |U|⁻¹ ∑_{z ∈ U} size^{2d-2}` of `-μ(U, ·)` with conductances
(Lemma 4.4); the unit bound `cubeMuBound` multiplied by `λ⁻¹`. -/
noncomputable def envCubeMuBound (a : Environment d lam) (U : TriadicCube d) : ℝ :=
  (lam : ℝ)⁻¹ * cubeMuBound (openEdges a) U

/-- The bound on `μ` of a cube is nonnegative. -/
theorem envCubeMuBound_nonneg (a : Environment d lam) (U : TriadicCube d) :
    0 ≤ envCubeMuBound a U :=
  mul_nonneg (inv_nonneg.2 lam.2.1.le) (cubeMuBound_nonneg _ _)

/-- **Upper bound for `-μ`** (Armstrong and Dario, Lemma 4.4, with conductances):
`-μ(U, r) ≤ Λ(U) |r|²`. -/
theorem neg_envCubeMu_le_envCubeMuBound_mul (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (r : Fin d → ℝ) :
    -envCubeMu a U r ≤ envCubeMuBound a U * ∑ i, r i ^ 2 := by
  have h := neg_envCubeMu_le hd hP hU r
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hsum : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) ≤
      ∑ z ∈ U.toIntegerCube.vertices,
        TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) := by
    calc _ = ∑ z ∈ crossingClusterVertices (openEdges a) U,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) :=
          Finset.sum_congr rfl fun z _ => by rw [stoppingSize_goodCubes_eq hP z]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => pow_nonneg (stoppingSize_nonneg _ _) _
  have hr := sq_sum_abs_le_card_mul r
  have hV0 := U.latticeVolume_pos
  calc -envCubeMu a U r ≤ _ := h
    _ ≤ d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (d * ∑ i, r i ^ 2) *
          (∑ z ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1))) /
            U.latticeVolume :=
        (div_le_div_iff_of_pos_right hV0).2 (mul_le_mul
          (mul_le_mul_of_nonneg_left hr (by positivity)) hsum (by positivity) (by positivity))
    _ = envCubeMuBound a U * ∑ i, r i ^ 2 := by
        unfold envCubeMuBound cubeMuBound
        ring

end Rigidity.Conductance
