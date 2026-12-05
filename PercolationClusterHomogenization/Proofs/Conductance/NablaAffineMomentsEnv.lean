import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet
import PercolationClusterHomogenization.Proofs.Conductance.CoarseEnergyMomentsEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralNablaAffineMoments

/-!
# Display (4.26) of Armstrong and Dario with conductances: the pointwise bound

The weighted version of `Proofs/Cluster/GeneralNablaAffineMoments.lean` and the pointwise half of
`Proofs/Cluster/GeneralNablaAffineExpect.lean`. For a resolved cube `U` on the partition event, the
maximizer `v` of the weighted `ν(U, ξ)` is affine of slope `ξ` on the cluster vertices which are
not lattice-interior (`exists_affine_boundary_of_envCubeNu_variation`), so
`| |U|⁻¹ ⟨eⱼ, ∇[v]_𝒫⟩_U - ξⱼ | ≤ |ξ|₁ Y(U)`
(`abs_cubeCoarsePairing_single_div_sub_le_env`), with the comparison error `Y` of
`envCubeComparisonError`. Off the resolved cubes the solution `envCubeNuSolution` vanishes and some
vertex of `U` has a partition cube of side at least `3L`
(`one_le_sum_size_div_of_not_resolved`). The sums of the partition sizes `faceSizeSum`,
`marginSizeSum`, `faceSizeSqSum` at `openEdges a`, the coarse pairing and its boundary error
`cubeBoundaryError_le` are conductance-free and used as they are.

The conductances change the constants. The energy of the maximizer is
`B(v, v) ≤ 2 |U| d λ⁻¹ |ξ|₁²` (`envForm_le_of_envCubeNu_variation`, `envCubeNu_le`,
`lam_mul_cubeForm_le_envForm`) in place of `2 |U| (3^d/4) |ξ|₁²`, so the boundary error is
`E(v) ≤ |ξ|₁ (F + 4 d (3^d λ⁻¹ M / |U|)^{1/2} |U|)` in place of
`|ξ|₁ (F + 2 · 3^d (d M / |U|)^{1/2} |U|)`, and in the pointwise majorant the margin term
`4 · 9^d d M / |U|` becomes `16 d² 3^d λ⁻¹ M / |U|`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The boundary error of a maximizer of `ν` with conductances** (the proof of Corollary 4.6):
for a function `v` satisfying the first variation of `ν(U, ξ)` on a resolved cube,
`E(v) ≤ |ξ|₁ (F + 4 d (3^d λ⁻¹ M / |U|)^{1/2} |U|)`. -/
theorem cubeBoundaryError_le_envComparison (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (ξ : Fin d → ℝ) {v : CubeFun (openEdges a) U}
    (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) ξ w) :
    cubeBoundaryError (openEdges a) U ξ v ≤ (∑ i, |ξ i|) * (faceSizeSum (openEdges a) U +
      4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume) *
        U.latticeVolume) := by
  set Ξ := ∑ i, |ξ i| with hΞ
  set V := U.latticeVolume with hV
  set F := faceSizeSum (openEdges a) U with hF
  set M := marginSizeSum (openEdges a) U with hM
  have hV0 : 0 < V := U.latticeVolume_pos
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 : 0 ≤ M := marginSizeSum_nonneg (openEdges a) U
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
  have e : 2 * √(3 ^ d * 2 * d * M) * (Ξ * √(2 * d * (lam : ℝ)⁻¹ * V)) =
      2 * Ξ * (√(3 ^ d * 2 * d * M) * √(2 * d * (lam : ℝ)⁻¹ * V)) := by ring
  rw [e, hsq] at hEF
  nlinarith

/-- **The spatial average of the coarsened gradient of a maximizer of `ν` with conductances**
(display (4.26), pointwise): `| |U|⁻¹ ⟨eⱼ, ∇[v]_𝒫⟩_U - ξⱼ | ≤ |ξ|₁ Y(U)`, with the comparison error
`envCubeComparisonError`. -/
theorem abs_cubeCoarsePairing_single_div_sub_le_env (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (ξ : Fin d → ℝ) {v : CubeFun (openEdges a) U}
    (hv : v ∈ envCubeHarmonic a U)
    (hvar : ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) ξ w) (j : Fin d) :
    |cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / U.latticeVolume - ξ j| ≤
      (∑ i, |ξ i|) * envCubeComparisonError a U := by
  obtain ⟨c, hc⟩ := exists_affine_boundary_of_envCubeNu_variation hd hP hU ξ hvar
  have h := abs_cubeCoarsePairing_sub_le hd hP hU ξ (Pi.single j 1) hc
  have hE := cubeBoundaryError_le_envComparison hd hP hU ξ hv hvar
  set Ξ := ∑ i, |ξ i| with hΞ
  set V := U.latticeVolume with hV
  have hV0 : 0 < V := U.latticeVolume_pos
  set L : ℝ := (U.toIntegerCube.size : ℝ) with hL
  have hL3 : L = (3 : ℝ) ^ U.scale := U.cast_size_toIntegerCube
  have hL1 : (1 : ℝ) ≤ L := by rw [hL3]; exact one_le_pow₀ (by norm_num)
  have hVL : V = L ^ d := U.latticeVolume_eq_size_pow
  have hs1 : ∑ i, (Pi.single j 1 : Fin d → ℝ) i * ξ i = ξ j := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have ha1 : ∑ i, |(Pi.single j 1 : Fin d → ℝ) i| = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rw [hs1, ha1, one_mul] at h
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hξj : |ξ j| ≤ Ξ :=
    Finset.single_le_sum (f := fun i => |ξ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hLd : L ^ (d - 1) * (L - 1) = V * (1 - 1 / L) := by
    rw [hVL]
    have hL0 : L ≠ 0 := by linarith
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  rw [hLd] at h
  have h2 : |cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / V - ξ j * (1 - 1 / L)| ≤
      cubeBoundaryError (openEdges a) U ξ v / V := by
    rw [show cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / V - ξ j * (1 - 1 / L) =
      (cubeCoarsePairing (openEdges a) U (Pi.single j 1) v - ξ j * (V * (1 - 1 / L))) / V by
        field_simp, abs_div, abs_of_pos hV0]
    exact div_le_div_of_nonneg_right h hV0.le
  have h3 : cubeBoundaryError (openEdges a) U ξ v / V ≤
      Ξ * (faceSizeSum (openEdges a) U / V +
        4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / V)) := by
    rw [div_le_iff₀ hV0]
    calc cubeBoundaryError (openEdges a) U ξ v ≤ Ξ * (faceSizeSum (openEdges a) U +
          4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / V) * V) := hE
      _ = Ξ * (faceSizeSum (openEdges a) U / V +
          4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / V)) * V := by
          field_simp
  have h4 : |ξ j * (1 / L)| ≤ Ξ * (1 / (3 : ℝ) ^ U.scale) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L), ← hL3]
    exact mul_le_mul_of_nonneg_right hξj (by positivity)
  have e : cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / V - ξ j =
      (cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / V - ξ j * (1 - 1 / L)) -
        ξ j * (1 / L) := by
    ring
  rw [e]
  calc |(cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / V - ξ j * (1 - 1 / L)) -
        ξ j * (1 / L)|
      ≤ |cubeCoarsePairing (openEdges a) U (Pi.single j 1) v / V - ξ j * (1 - 1 / L)| +
          |ξ j * (1 / L)| := abs_sub _ _
    _ ≤ Ξ * (faceSizeSum (openEdges a) U / V +
          4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / V)) +
          Ξ * (1 / (3 : ℝ) ^ U.scale) := add_le_add (h2.trans h3) h4
    _ = Ξ * envCubeComparisonError a U := by
        unfold envCubeComparisonError
        ring

/-- **The pointwise majorant of display (4.26) with conductances** on the partition event:
`∑ⱼ (|U|⁻¹ ⟨eⱼ, ∇[v]_𝒫⟩_U - ξⱼ)² ≤ |ξ|₁² (3d (L⁻² + 2d L^{d-1} ∑_{faces} size² / L^{2d}
  + 16 d² 3^d λ⁻¹ M / L^d) + S / (3L)^{d+1})`, where `S = ∑_{x ∈ U} size(x)^{d+1}`; the term
`16 d² 3^d λ⁻¹` replaces the unit `4 · 9^d d`. -/
theorem sum_sq_envCubeNuGradAvg_sub_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : TriadicCube d) (ξ : Fin d → ℝ) :
    ∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1) (envCubeNuSolution a U ξ) /
        U.latticeVolume - ξ j) ^ 2 ≤
      (∑ i, |ξ i|) ^ 2 * (3 * d * (1 / ((3 : ℝ) ^ U.scale) ^ 2 +
        2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) * faceSizeSqSum (openEdges a) U /
          U.latticeVolume ^ 2 +
        16 * d ^ 2 * 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume) +
        (∑ x ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
            (3 * 3 ^ U.scale) ^ (d + 1)) := by
  set Ξ := ∑ i, |ξ i| with hΞ
  have hΞ0 : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hVpos := U.latticeVolume_pos
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hFS0 := faceSizeSqSum_nonneg (openEdges a) U
  have hM0 := marginSizeSum_nonneg (openEdges a) U
  have hS0 : 0 ≤ (∑ x ∈ U.toIntegerCube.vertices,
      TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
        (3 * 3 ^ U.scale) ^ (d + 1) :=
    div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg (TriadicCube.stoppingSize_nonneg _ _) _)
      (by positivity)
  set T := 3 * d * (1 / ((3 : ℝ) ^ U.scale) ^ 2 +
    2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) * faceSizeSqSum (openEdges a) U /
      U.latticeVolume ^ 2 +
    16 * d ^ 2 * 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume)
    with hT
  have hT0 : 0 ≤ T := by positivity
  by_cases hU : PartitionResolved (openEdges a) U
  · rw [envCubeNuSolution_eq hP hU]
    obtain ⟨hv, hvar⟩ := envCubeNuMaximizer_spec a U ξ
    set Y := envCubeComparisonError a U with hY
    have hsum : ∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1)
        (envCubeNuMaximizer a U ξ) / U.latticeVolume - ξ j) ^ 2 ≤ d * (Ξ * Y) ^ 2 := by
      calc _ ≤ ∑ _j : Fin d, (Ξ * Y) ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_cubeCoarsePairing_single_div_sub_le_env hd hP hU ξ hv hvar j) 2
        _ = d * (Ξ * Y) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hF2 := faceSizeSum_sq_le (openEdges a) U
    have hm : √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume) ^ 2 =
        3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume :=
      Real.sq_sqrt (by positivity)
    have hYsq : Y ^ 2 ≤ 3 * (1 / ((3 : ℝ) ^ U.scale) ^ 2 +
        2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) * faceSizeSqSum (openEdges a) U /
          U.latticeVolume ^ 2 +
        16 * d ^ 2 * 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U /
          U.latticeVolume) := by
      have hYabc : Y = 1 / (3 : ℝ) ^ U.scale + faceSizeSum (openEdges a) U / U.latticeVolume +
          4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume) := by
        rw [hY, envCubeComparisonError]
      have hb2 : (faceSizeSum (openEdges a) U / U.latticeVolume) ^ 2 ≤
          2 * d * (U.toIntegerCube.size : ℝ) ^ (d - 1) * faceSizeSqSum (openEdges a) U /
            U.latticeVolume ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right hF2 (sq_nonneg _)
      have hc2 : (4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U /
          U.latticeVolume)) ^ 2 =
          16 * d ^ 2 * 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U /
            U.latticeVolume := by
        rw [mul_pow, hm]
        ring
      have ha2 : (1 / (3 : ℝ) ^ U.scale) ^ 2 = 1 / ((3 : ℝ) ^ U.scale) ^ 2 := by
        rw [div_pow, one_pow]
      rw [hYabc]
      nlinarith [sq_nonneg (1 / (3 : ℝ) ^ U.scale - faceSizeSum (openEdges a) U /
          U.latticeVolume),
        sq_nonneg (faceSizeSum (openEdges a) U / U.latticeVolume -
          4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume)),
        sq_nonneg (1 / (3 : ℝ) ^ U.scale -
          4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume))]
    calc ∑ j, (cubeCoarsePairing (openEdges a) U (Pi.single j 1) (envCubeNuMaximizer a U ξ) /
          U.latticeVolume - ξ j) ^ 2
        ≤ d * (Ξ * Y) ^ 2 := hsum
      _ = Ξ ^ 2 * (d * Y ^ 2) := by ring
      _ ≤ Ξ ^ 2 * T := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [hT]
          have := mul_le_mul_of_nonneg_left hYsq (Nat.cast_nonneg (α := ℝ) d)
          linarith
      _ ≤ Ξ ^ 2 * (T + (∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
              (3 * 3 ^ U.scale) ^ (d + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          linarith
  · have h0 : envCubeNuSolution a U ξ = 0 := by rw [envCubeNuSolution, if_neg fun h => hU h.2]
    rw [h0]
    simp only [map_zero, zero_div, zero_sub, neg_sq]
    have h1 := one_le_sum_size_div_of_not_resolved hP hU
    have hSeq : ∑ x ∈ U.toIntegerCube.vertices,
        (TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x /
          (3 * 3 ^ U.scale)) ^ (d + 1) =
        (∑ x ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
            (3 * 3 ^ U.scale) ^ (d + 1) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [div_pow]
    rw [hSeq] at h1
    calc ∑ j, ξ j ^ 2 ≤ Ξ ^ 2 := sum_sq_le_sq_sum_abs_vec ξ
      _ = Ξ ^ 2 * 1 := (mul_one _).symm
      _ ≤ Ξ ^ 2 * (T + (∑ x ∈ U.toIntegerCube.vertices,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x ^ (d + 1)) /
              (3 * 3 ^ U.scale) ^ (d + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          linarith

end Rigidity.Conductance
