import PercolationClusterHomogenization.Proofs.Conductance.OmegaChainEnv
import PercolationClusterHomogenization.Proofs.Conductance.NablaAffineMomentsEnv
import PercolationClusterHomogenization.Proofs.Conductance.SubaddTailEnv
import PercolationClusterHomogenization.Proofs.Conductance.SubcubeCrossingEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaExpect
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaBound

/-!
# The pointwise bound of the proof of Lemma 5.9 on the event of small partition cubes, with
conductances

The weighted version of `Proofs/Cluster/GeneralOmegaBound.lean`. With `V = □_n`, `U = □_{n+1}`,
`1 ≤ n`, `ℓ ≤ n` and the event `PartitionSizeLe (openEdges a) U ℓ`,

`ν(V, p) - μ(V, q) - q · p ≤ c₀ + 3 (M_ν + D^μ_n(U, q)) / |V| + K_n · 4 |U| (F_v + F_u)`

(`envCubeNu_sub_envCubeMu_le_of_sizeLe`). Nothing of `Proofs/Cluster/GeneralOmegaExpect.lean` has
to be ported: the coarsening error is controlled by the unit energy `B(w, w)` of the open graph
(`cubeCoarseningError_le_of_sizeLe`), and this is bounded here through the weighted statements
`cubeForm_envCubeNuMaximizer_le` and `cubeForm_envCubeMuMinimizer_le`. The changes with respect to
the unit statement are:

* `K_n = 12 d / (λ (3ⁿ - 1)² |□_n|)` (`envCaccioppoliFactor`: the factor `λ⁻¹` of the Caccioppoli
  inequality);
* the comparison cap is `envComparisonCap d λ ℓ` (the weighted boundary error);
* in `c₀` (`envOmegaConst`) the bound of `B(w, w) ≤ 2 B(v_U) + 2 B(u_U)` is
  `4 d λ⁻¹ |p|₁² |U| + 4 d² C₃² λ⁻² |q|² |U| 3^{ℓ(2d-1)}`: the factor `3^d` of the unit bound
  of `ν` is replaced by `d λ⁻¹ · 4`, and the one for `μ` carries `λ⁻²`;
* the majorant `M_ν` (`envNuDefectMajorant`) has the constant `3^d/2` of
  `envCubeNuDefect_add_le` instead of `3^d/4`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The factor `K_n = 12 d / (λ (3ⁿ - 1)² |□_n|)` of the Caccioppoli term. -/
noncomputable def envCaccioppoliFactor (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (n : ℕ) : ℝ :=
  12 * d / ((lam : ℝ) * ((3 : ℝ) ^ n - 1) ^ 2 * (⟨n, 0⟩ : TriadicCube d).latticeVolume)

/-- The deterministic part `c₀` of the pointwise bound. -/
noncomputable def envOmegaConst (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (n ℓ : ℕ)
    (p q : Fin d → ℝ) : ℝ :=
  |∑ i, q i * p i| / (3 : ℝ) ^ n +
    (∑ i, |q i|) * (∑ i, |p i|) * envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ n)) +
    envCaccioppoliFactor d lam n * 2 * (coarseningConst d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * d) *
      (4 * d * (lam : ℝ)⁻¹ * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume * (∑ i, |p i|) ^ 2 +
        4 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) *
          ((⟨n + 1, 0⟩ : TriadicCube d).latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * d - 1))))

/-- The majorant of the energy `D^ν_n(□_{n+1}, p)` given by the subadditivity of `ν` with
conductances. -/
noncomputable def envNuDefectMajorant (a : Environment d lam) (n : ℕ) (p : Fin d → ℝ) : ℝ :=
  ∑ x ∈ (⟨n + 1, 0⟩ : TriadicCube d).toIntegerCube.vertices, envCubeNu a (triadicCubeAt n x) p -
    envCubeNu a ⟨n + 1, 0⟩ p * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume +
    3 ^ d / 2 * (∑ i, |p i|) ^ 2 *
      (√3 ^ n * (((⟨n + 1, 0⟩ : TriadicCube d).toIntegerCube.vertices.filter
          (ExceptionalMajorant (openEdges a) n)).card : ℝ) +
        (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume / √3 ^ n)

/-- The Caccioppoli factor is nonnegative. -/
theorem envCaccioppoliFactor_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ envCaccioppoliFactor d lam n := by
  unfold envCaccioppoliFactor
  have := (⟨n, 0⟩ : TriadicCube d).latticeVolume_pos
  have : (0 : ℝ) < lam := lam.2.1
  positivity

/-- The constant of the bound on `ω` is nonnegative. -/
theorem envOmegaConst_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (n ℓ : ℕ) (p q : Fin d → ℝ) :
    0 ≤ envOmegaConst d lam n ℓ p q := by
  unfold envOmegaConst
  have := envComparisonCap_nonneg d lam ℓ
  have := coarseningConst_nonneg d
  have := envCaccioppoliFactor_nonneg d lam n
  have : (0 : ℝ) < lam := lam.2.1
  have := (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume_pos
  positivity

/-- On the event of small partition cubes the energy of the differences of the maximizers of `ν`
is at most its majorant. -/
theorem envCubeNuDefect_le_envNuDefectMajorant (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (n : ℕ) (p : Fin d → ℝ) :
    envCubeNuDefect a ⟨n + 1, 0⟩ n p ≤ envNuDefectMajorant a n p := by
  have hsn : (0 : ℝ) < √3 ^ n := by positivity
  have h := envCubeNuDefect_add_le hd hP (U := ⟨n + 1, 0⟩)
    (show n ≤ (⟨n + 1, 0⟩ : TriadicCube d).scale by change n ≤ n + 1; omega) p hsn
  have hc := subcubeExceptionalCount_le hP (⟨n + 1, 0⟩ : TriadicCube d) n
  unfold envNuDefectMajorant
  have hK : 0 ≤ 3 ^ d / 2 * (∑ i, |p i|) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hc hsn.le)
    ((⟨n + 1, 0⟩ : TriadicCube d).latticeVolume / √3 ^ n)) hK
  linarith

/-- **The pointwise bound on the event of small partition cubes, with conductances.** -/
theorem envCubeNu_sub_envCubeMu_le_of_sizeLe (hd : 0 < d) {a : Environment d lam} {n ℓ : ℕ}
    (hn : 1 ≤ n) (hℓ : ℓ ≤ n) (hS : PartitionSizeLe (openEdges a) ⟨n + 1, 0⟩ ℓ)
    (p q ξ : Fin d → ℝ) :
    envCubeNu a ⟨n, 0⟩ p - envCubeMu a ⟨n, 0⟩ q - ∑ i, q i * p i ≤
      envOmegaConst d lam n ℓ p q +
        3 * (envNuDefectMajorant a n p + envCubeMuDefect a ⟨n + 1, 0⟩ n q) /
          (⟨n, 0⟩ : TriadicCube d).latticeVolume +
        envCaccioppoliFactor d lam n * (4 * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume *
          (cubeFlatnessError ⟨n + 1, 0⟩ (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩
              (envCubeNuSolution a ⟨n + 1, 0⟩ p) (partitionAnchor (openEdges a) x)) ξ +
            cubeFlatnessError ⟨n + 1, 0⟩ (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩
              (envCubeMuMinimizer a ⟨n + 1, 0⟩ q) (partitionAnchor (openEdges a) x)) ξ)) := by
  set V : TriadicCube d := ⟨n, 0⟩ with hVdef
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hUdef
  have hP := hS.1
  have hlam : (0 : ℝ) < lam := lam.2.1
  have hVU : V.vertices ⊆ U.vertices := by
    intro x hx
    rw [mem_vertices_originCube_iff] at hx ⊢
    intro i
    have h1 := hx i
    have h2 : (3 : ℤ) ^ n ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    linarith
  have hU : PartitionResolved (openEdges a) U := hS.resolved subset_rfl (by change ℓ ≤ n + 1; omega)
  have hV : PartitionResolved (openEdges a) V := hS.resolved hVU hℓ
  have hSV : PartitionSizeLe (openEdges a) V ℓ := ⟨hP, fun x hx => hS.2 x (hVU hx)⟩
  have hchain := envCubeNu_sub_envCubeMu_chain hd hP hn hU hV p q ξ
  -- the boundary error
  obtain ⟨hv, hvar⟩ := envCubeNuMaximizer_spec a V p
  have hE := cubeBoundaryError_le_envComparison hd hP hV p hv hvar
  have hY := envCubeComparisonError_le_of_sizeLe hd hSV
  have hvolV := V.latticeVolume_pos
  have hQ0 : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP0 : 0 ≤ ∑ i, |p i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEb : (∑ i, |q i|) * cubeBoundaryError (openEdges a) V p (envCubeNuMaximizer a V p) /
        V.latticeVolume ≤
      (∑ i, |q i|) * (∑ i, |p i|) * envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ n)) := by
    have h1 : cubeBoundaryError (openEdges a) V p (envCubeNuMaximizer a V p) / V.latticeVolume ≤
        (∑ i, |p i|) * envCubeComparisonError a V := by
      rw [div_le_iff₀ hvolV]
      refine hE.trans ?_
      unfold envCubeComparisonError
      have hF0 := faceSizeSum_nonneg (openEdges a) V
      set c : ℝ := 4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) V /
        V.latticeVolume) with hc
      have e2 : (∑ i, |p i|) * (1 / (3 : ℝ) ^ V.scale +
          faceSizeSum (openEdges a) V / V.latticeVolume + c) * V.latticeVolume =
          (∑ i, |p i|) * (faceSizeSum (openEdges a) V + c * V.latticeVolume) +
          (∑ i, |p i|) * (V.latticeVolume / (3 : ℝ) ^ V.scale) := by
        field_simp
        ring
      have : 0 ≤ (∑ i, |p i|) * (V.latticeVolume / (3 : ℝ) ^ V.scale) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonneg_left hY hP0
    calc (∑ i, |q i|) * cubeBoundaryError (openEdges a) V p (envCubeNuMaximizer a V p) /
          V.latticeVolume
        = (∑ i, |q i|) * (cubeBoundaryError (openEdges a) V p (envCubeNuMaximizer a V p) /
            V.latticeVolume) := by ring
      _ ≤ (∑ i, |q i|) * ((∑ i, |p i|) *
            (envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ V.scale)))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hQ0
      _ = _ := by ring
  -- the energy of the differences of the maximizers of `ν`
  have hDν : envCubeNuDefect a U n p ≤ envNuDefectMajorant a n p :=
    envCubeNuDefect_le_envNuDefectMajorant hd hP n p
  -- the coarsening error
  set w := envCubeNuMaximizer a U p - envCubeMuMinimizer a U q with hw
  have hCE := cubeCoarseningError_le_of_sizeLe hd hP hU (fun x hx => hS.2 x hx) w
  have hBw : cubeForm (openEdges a) U w w ≤
      4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * (∑ i, |p i|) ^ 2 +
        4 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) *
          (U.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * d - 1)) := by
    have h1 := cubeForm_sub_le (ω := openEdges a) (envCubeNuMaximizer a U p)
      (envCubeMuMinimizer a U q)
    have h2 := cubeForm_envCubeNuMaximizer_le a U p
    have h4 := cubeForm_envCubeMuMinimizer_le hd hP hU q
    have hS2 : partitionSizeSum (openEdges a) U.toIntegerCube.vertices (2 * d - 1) ≤
        U.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * d - 1) := by
      unfold partitionSizeSum
      calc _ ≤ ∑ _z ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ ℓ) ^ (2 * d - 1) :=
            Finset.sum_le_sum fun z hz =>
              pow_le_pow_left₀ (TriadicCube.stoppingSize_nonneg _ _) (hS.stoppingSize_le hz) _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, U.card_toIntegerCube_vertices]
    have hvolU := U.latticeVolume_pos
    have hq0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hL : 0 ≤ ((lam : ℝ)⁻¹) ^ 2 := by positivity
    have h5 : cubeForm (openEdges a) U (envCubeMuMinimizer a U q) (envCubeMuMinimizer a U q) ≤
        2 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) *
          (U.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * d - 1)) :=
      h4.trans (mul_le_mul_of_nonneg_left hS2 (by positivity))
    rw [hw]
    nlinarith
  have hKn := envCaccioppoliFactor_nonneg d lam n
  have hCE2 : envCaccioppoliFactor d lam n * (2 * cubeCoarseningError (openEdges a) U w) ≤
      envCaccioppoliFactor d lam n * 2 * (coarseningConst d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * d) *
        (4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * (∑ i, |p i|) ^ 2 +
          4 * (d * d * coarseGradConstant d ^ 2) * ((lam : ℝ)⁻¹) ^ 2 * (∑ i, q i ^ 2) *
            (U.latticeVolume * ((3 : ℝ) ^ ℓ) ^ (2 * d - 1)))) := by
    have hc0 : 0 ≤ coarseningConst d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * d) := by positivity
    have := hCE.trans (mul_le_mul_of_nonneg_left hBw hc0)
    nlinarith
  -- the flatness error of the maximizer is that of the solution
  have hFv : (fun x => cubeExtend (openEdges a) U (envCubeNuMaximizer a U p)
        (partitionAnchor (openEdges a) x)) =
      fun x => cubeExtend (openEdges a) U (envCubeNuSolution a U p)
        (partitionAnchor (openEdges a) x) := by
    rw [envCubeNuSolution_eq hP hU]
  -- assembly
  have hsize : ((V.toIntegerCube.size : ℕ) : ℝ) = (3 : ℝ) ^ n := by
    change ((3 ^ n : ℕ) : ℝ) = _
    push_cast
    rfl
  rw [hsize, hFv] at hchain
  have hKdef : 12 * (d : ℝ) / ((lam : ℝ) * ((3 : ℝ) ^ n - 1) ^ 2 * V.latticeVolume) =
      envCaccioppoliFactor d lam n := rfl
  rw [hKdef] at hchain
  have hDν' : 3 * (envCubeNuDefect a U n p + envCubeMuDefect a U n q) / V.latticeVolume ≤
      3 * (envNuDefectMajorant a n p + envCubeMuDefect a U n q) / V.latticeVolume := by
    gcongr
  unfold envOmegaConst
  have e : envCaccioppoliFactor d lam n * (2 * cubeCoarseningError (openEdges a) U w +
      4 * U.latticeVolume * (cubeFlatnessError U (fun x => cubeExtend (openEdges a) U
          (envCubeNuSolution a U p) (partitionAnchor (openEdges a) x)) ξ +
        cubeFlatnessError U (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
          (partitionAnchor (openEdges a) x)) ξ)) =
      envCaccioppoliFactor d lam n * (2 * cubeCoarseningError (openEdges a) U w) +
        envCaccioppoliFactor d lam n * (4 * U.latticeVolume *
          (cubeFlatnessError U (fun x => cubeExtend (openEdges a) U (envCubeNuSolution a U p)
              (partitionAnchor (openEdges a) x)) ξ +
            cubeFlatnessError U (fun x => cubeExtend (openEdges a) U (envCubeMuMinimizer a U q)
              (partitionAnchor (openEdges a) x)) ξ)) := by ring
  rw [e] at hchain
  linarith

end Rigidity.Conductance
