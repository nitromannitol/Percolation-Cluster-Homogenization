import PercolationClusterHomogenization.Proofs.Conductance.RestrictErrorGoodEnv
import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictMajorant

/-!
# Majorants of the quantity of Lemma 5.5 by the partition sizes, with conductances

The weighted version of `Proofs/Cluster/GeneralRestrictMajorant.lean`. The quantity of display
(5.12) is bounded by the energies of the coarsenings (`cubeRestrictError_le_energy`, which does
not involve the conductances) and, by Lemma 3.3, the energy of the coarsening of a function `w` is
at most `K² S(U) B(w, w)` with the unit form `B`, `S(U) = ∑_{x ∈ U} size(x)^{2d-1}`. With
conductances `B(w, w) ≤ λ⁻¹ B_a(w, w)` (`cubeForm_le_inv_lam_mul_envForm`), and

* for the minimizers of `μ`, `B_a(u, u) = -2 |U| μ_a(U, q) ≤ 2 |U| Λ_a(U) |q|²` with
  `|U| Λ_a(U) ≤ λ⁻¹ d² K² S(U)` (`envCubeMuBound`, Lemma 4.4 with conductances), so
  `B(u, u) ≤ 2 λ⁻² d² K² S(U) |q|²`;
* for the maximizers of `ν`, `B_a(v, v) = 2 |U| ν_a ≤ 2 d |U| |ξ|₁²`, so
  `B(v, v) ≤ 2 d λ⁻¹ |ξ|₁² |U|` (`cubeForm_envCubeNuMaximizer_le`).

Hence, with `Λ = λ⁻²` for `μ` and `λ⁻¹` for `ν` multiplying the unit constants (the unit constant
`3^d/4` of `ν` becomes `d λ⁻¹`):

`envCubeMuRestrictError ≤ 16 d² (λ⁻² d² K²) K² |q|² S(U)² / |U|`,
`envCubeNuRestrictError ≤ 16 d³ λ⁻¹ K² |ξ|₁² S(U)`

(`envCubeMuRestrictError_le_sizeSum`, `envCubeNuRestrictError_le_sizeSum`), majorants which are
measurable functions of the open edges with all moments. The conductances enter only through the
two constants.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The energy of a coarsened function by the partition sizes and the weighted form**: on a
resolved cube, `∑_U |∇[w]_𝒫|² ≤ K² S(U) λ⁻¹ B_a(w, w)`. -/
theorem sum_gradNormIn_coarse_sq_le_sizeSum_env (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (w : CubeFun (openEdges a) U) :
    ∑ x ∈ U.toIntegerCube.vertices, gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x)) x ^ 2 ≤
      coarseGradConstant d ^ 2 * (partitionSizeSum (openEdges a) U.toIntegerCube.vertices
        (2 * d - 1) * ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) w w)) :=
  (sum_gradNormIn_coarse_sq_le_sizeSum hd hP hU w).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cubeForm_le_inv_lam_mul_envForm a U w) (partitionSizeSum_nonneg _ _)) (sq_nonneg _))

/-- **The energy of the coarsened minimizer of `μ` with conductances**:
`∑_U |∇[u]_𝒫|² ≤ 2 λ⁻² d² K⁴ |q|² S(U)²`. -/
theorem sum_gradNormIn_coarse_envCubeMuMinimizer_le (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : TriadicCube d) (q : Fin d → ℝ) :
    ∑ x ∈ U.toIntegerCube.vertices, gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤
      2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) * coarseGradConstant d ^ 2 *
        (∑ i, q i ^ 2) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 2 := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hS0 := partitionSizeSum_nonneg (ω := openEdges a) U.toIntegerCube.vertices (2 * d - 1)
  have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 ≤ 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
      coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) *
        partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 2 := by
    positivity
  by_cases hU : PartitionResolved (openEdges a) U
  · obtain ⟨hu, hvar⟩ := envCubeMuMinimizer_spec hd hP hU q
    have hμ := envCubeMu_mul_latticeVolume_eq hd hP hU q hu hvar
    have hneg := neg_envCubeMu_le_envCubeMuBound_mul hd hP hU q
    have hvol := U.latticeVolume_pos
    set F := envForm a (crossingClusterVertices (openEdges a) U) (envCubeMuMinimizer a U q)
      (envCubeMuMinimizer a U q) with hF
    set S := partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) with hS
    have hΛ : envCubeMuBound a U * U.latticeVolume ≤
        (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * S) := by
      rw [envCubeMuBound, mul_assoc, cubeMuBound, div_mul_cancel₀ _ hvol.ne']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (partitionSizeSum_le_succ hP _ hd) (by positivity)) (inv_nonneg.2 hlam.le)
    have hFle : F ≤ 2 * ((lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * S)) *
        ∑ i, q i ^ 2 := by
      have h1 : F / 2 ≤ envCubeMuBound a U * (∑ i, q i ^ 2) * U.latticeVolume := by
        have := mul_le_mul_of_nonneg_right hneg hvol.le
        nlinarith
      have h2 : envCubeMuBound a U * (∑ i, q i ^ 2) * U.latticeVolume ≤
          (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * S) * ∑ i, q i ^ 2 := by
        have := mul_le_mul_of_nonneg_right hΛ hq0
        nlinarith
      nlinarith
    have hB : cubeForm (openEdges a) U (envCubeMuMinimizer a U q) (envCubeMuMinimizer a U q) ≤
        2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) * (∑ i, q i ^ 2) * S := by
      have h1 := cubeForm_le_inv_lam_mul_envForm a U (envCubeMuMinimizer a U q)
      rw [← hF] at h1
      refine h1.trans ?_
      calc (lam : ℝ)⁻¹ * F ≤ (lam : ℝ)⁻¹ * (2 * ((lam : ℝ)⁻¹ *
              (d * d * coarseGradConstant d ^ 2 * S)) * ∑ i, q i ^ 2) :=
            mul_le_mul_of_nonneg_left hFle (inv_nonneg.2 hlam.le)
        _ = _ := by ring
    refine (sum_gradNormIn_coarse_sq_le_sizeSum hd hP hU _).trans ?_
    calc coarseGradConstant d ^ 2 * (S * cubeForm (openEdges a) U (envCubeMuMinimizer a U q)
          (envCubeMuMinimizer a U q))
        ≤ coarseGradConstant d ^ 2 * (S * (2 * ((lam : ℝ)⁻¹ ^ 2 *
          (d * d * coarseGradConstant d ^ 2)) * (∑ i, q i ^ 2) * S)) := by gcongr
      _ = _ := by ring
  · have h0 : envCubeMuMinimizer a U q = 0 := by
      rw [envCubeMuMinimizer, dif_neg fun h => hU h.2.2]
    rw [h0]
    simp only [map_zero, Pi.zero_apply]
    have hz : ∀ x, gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
        (fun _ => (0 : ℝ)) x ^ 2 = 0 := fun x => by simp [gradNormIn]
    simp only [hz, Finset.sum_const_zero]
    exact hR0

/-- **A majorant of the quantity of display (5.12) for `μ` with conductances by the partition
sizes**: `envCubeMuRestrictError ≤ 16 d² (λ⁻² d² K²) K² |q|² S(U)² / |U|`. -/
theorem envCubeMuRestrictError_le_sizeSum (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (q : Fin d → ℝ) :
    envCubeMuRestrictError a U n q ≤
      16 * d ^ 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
        coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) *
          partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ^ 2 /
            U.latticeVolume := by
  set c := 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
    coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) with hc
  have hc0 : 0 ≤ c := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i)
    positivity
  set S := partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) with hS
  have h := cubeRestrictError_le_energy (ω := openEdges a) hn (envCubeMuMinimizer a U q)
    (fun V => envCubeMuMinimizer a V q)
  have hU := sum_gradNormIn_coarse_envCubeMuMinimizer_le hd hP U q
  have hV : ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices,
      gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤ c * S ^ 2 := by
    calc ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) V (envCubeMuMinimizer a V q)
              (partitionAnchor (openEdges a) x)) x ^ 2
        ≤ ∑ V ∈ U.subcubesAt n,
            c * partitionSizeSum (openEdges a) V.toIntegerCube.vertices (2 * d - 1) ^ 2 :=
          Finset.sum_le_sum fun V _ => sum_gradNormIn_coarse_envCubeMuMinimizer_le hd hP V q
      _ ≤ ∑ V ∈ U.subcubesAt n,
            c * (partitionSizeSum (openEdges a) V.toIntegerCube.vertices (2 * d - 1) * S) := by
          refine Finset.sum_le_sum fun V hVm => mul_le_mul_of_nonneg_left ?_ hc0
          rw [sq]
          refine mul_le_mul_of_nonneg_left ?_ (partitionSizeSum_nonneg _ _)
          rw [hS, ← sum_subcubesAt_partitionSizeSum hn]
          exact Finset.single_le_sum (f := fun V => partitionSizeSum (openEdges a)
            V.toIntegerCube.vertices (2 * d - 1)) (fun V _ => partitionSizeSum_nonneg _ _) hVm
      _ = c * S ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, sum_subcubesAt_partitionSizeSum hn, ← hS]
          ring
  have hvol := U.latticeVolume_pos
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hvol]
  have e : 16 * (d : ℝ) ^ 2 * ((lam : ℝ)⁻¹ ^ 2 * (d * d * coarseGradConstant d ^ 2)) *
      coarseGradConstant d ^ 2 * (∑ i, q i ^ 2) * S ^ 2 = 4 * d ^ 2 * (c * S ^ 2 + c * S ^ 2) := by
    rw [hc]
    ring
  rw [e]
  gcongr

/-- **A majorant of the quantity of display (5.12) for `ν` with conductances by the partition
sizes**: `envCubeNuRestrictError ≤ 16 d³ λ⁻¹ K² |ξ|₁² S(U)`. -/
theorem envCubeNuRestrictError_le_sizeSum (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (ξ : Fin d → ℝ) :
    envCubeNuRestrictError a U n ξ ≤
      16 * d ^ 3 * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * (∑ i, |ξ i|) ^ 2 *
        partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) := by
  have hlam : 0 < (lam : ℝ) := lam.2.1
  set a₀ : ℝ := d * (lam : ℝ)⁻¹ * (∑ i, |ξ i|) ^ 2 with ha
  have ha0 : 0 ≤ a₀ := by positivity
  have hsol : ∀ V : TriadicCube d, ∑ x ∈ V.toIntegerCube.vertices,
      gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤
      coarseGradConstant d ^ 2 * (partitionSizeSum (openEdges a) V.toIntegerCube.vertices
        (2 * d - 1) * (2 * V.latticeVolume * a₀)) := by
    intro V
    by_cases hV : PartitionResolved (openEdges a) V
    · rw [envCubeNuSolution_eq hP hV]
      refine (sum_gradNormIn_coarse_sq_le_sizeSum hd hP hV _).trans ?_
      have hB : cubeForm (openEdges a) V (envCubeNuMaximizer a V ξ) (envCubeNuMaximizer a V ξ) ≤
          2 * V.latticeVolume * a₀ := by
        refine (cubeForm_envCubeNuMaximizer_le a V ξ).trans (le_of_eq ?_)
        rw [ha]
        ring
      gcongr
      exact partitionSizeSum_nonneg _ _
    · have h0 : envCubeNuSolution a V ξ = 0 := by
        rw [envCubeNuSolution, if_neg fun h => hV h.2]
      rw [h0]
      simp only [map_zero, Pi.zero_apply]
      have hz : ∀ x, gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
          (fun _ => (0 : ℝ)) x ^ 2 = 0 := fun x => by simp [gradNormIn]
      simp only [hz, Finset.sum_const_zero]
      have := V.latticeVolume_pos
      have := partitionSizeSum_nonneg (ω := openEdges a) V.toIntegerCube.vertices (2 * d - 1)
      positivity
  set S := partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) with hS
  have h := cubeRestrictError_le_energy (ω := openEdges a) hn (envCubeNuSolution a U ξ)
    (fun V => envCubeNuSolution a V ξ)
  have hvol := U.latticeVolume_pos
  have hV : ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices,
      gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
        (fun x => cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤
      coarseGradConstant d ^ 2 * (S * (2 * U.latticeVolume * a₀)) := by
    calc ∑ V ∈ U.subcubesAt n, ∑ x ∈ V.toIntegerCube.vertices,
          gradNormIn (nearestNeighborGraph d) V.toIntegerCube.vertices
            (fun x => cubeExtend (openEdges a) V (envCubeNuSolution a V ξ)
              (partitionAnchor (openEdges a) x)) x ^ 2
        ≤ ∑ V ∈ U.subcubesAt n, coarseGradConstant d ^ 2 *
            (partitionSizeSum (openEdges a) V.toIntegerCube.vertices (2 * d - 1) *
              (2 * U.latticeVolume * a₀)) := by
          refine Finset.sum_le_sum fun V hVm => (hsol V).trans ?_
          have hVs : V.scale = n := TriadicCube.scale_of_mem_subcubesAt hVm
          have hle : V.latticeVolume ≤ U.latticeVolume := by
            rw [TriadicCube.latticeVolume, TriadicCube.latticeVolume, hVs]
            exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn) d
          gcongr
          exact partitionSizeSum_nonneg _ _
      _ = coarseGradConstant d ^ 2 * (S * (2 * U.latticeVolume * a₀)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, sum_subcubesAt_partitionSizeSum hn, ← hS]
  refine h.trans ?_
  have hU := hsol U
  rw [← hS] at hU
  have e : 16 * (d : ℝ) ^ 3 * (lam : ℝ)⁻¹ * coarseGradConstant d ^ 2 * (∑ i, |ξ i|) ^ 2 * S =
      4 * d ^ 2 / U.latticeVolume * (coarseGradConstant d ^ 2 * (S * (2 * U.latticeVolume * a₀)) +
        coarseGradConstant d ^ 2 * (S * (2 * U.latticeVolume * a₀))) := by
    rw [ha]
    field_simp
    ring
  rw [e]
  have hc0' : (0 : ℝ) ≤ 4 * d ^ 2 / U.latticeVolume := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add hU hV) hc0'

end Rigidity.Conductance
