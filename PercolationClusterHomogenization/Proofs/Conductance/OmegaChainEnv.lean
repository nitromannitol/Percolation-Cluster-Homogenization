import PercolationClusterHomogenization.Proofs.Conductance.OmegaCaccioppoliEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuDirichlet
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaChain

/-!
# The pointwise chain of the proof of Lemma 5.9 with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaChain.lean` (displays (5.38)-(5.41) of
Armstrong and Dario). Let `V = □_n`, `U = □_{n+1}`, `n ≥ 1`, both resolved, on the partition
event, `u_V, u_U` the minimizers of `μ(·, q)`, `v_V, v_U` the maximizers of `ν(·, p)` for the
environment `a`. The facts of the unit file that do not involve the conductances
(`cubeRestrictExt_sub`, the coarsening error `cubeCoarseningError`, the flatness errors and
`sum_sq_coarsen_sub_le_cubeFlatness`) are reused with `ω = openEdges a`. The weighted statements
are:

* the quadratic response (5.38), `envCubeNu_sub_envCubeMu_sub_le_envForm`, from the weighted
  comparison identity (4.8) and the unit estimate `abs_cubeCoarsePairing_sub_le` of the boundary
  term (the coarse pairing and the boundary error do not depend on the conductances);
* `envForm_add_add_le` and the bounds of the restriction differences by the defects
  `envCubeMuDefect`, `envCubeNuDefect`;
* the Caccioppoli inequality `envForm_restrict_le_caccioppoli`, in which the constant `8d/(3ⁿ - 1)²`
  of the unit statement becomes `8d/(λ (3ⁿ - 1)²)`.

Together (`envCubeNu_sub_envCubeMu_chain`): the unit inequality with the coefficient `12 d` of the
last term divided by `λ`,

`ν(V, p) - μ(V, q) - q · p ≤ |q · p| / L + |q|₁ E_p(v_V) / |V| + 3 (D^ν_n + D^μ_n) / |V|
  + 12 d (λ (3ⁿ - 1)² |V|)⁻¹ (2 ∑_{C_*(U)} |w - [w]_𝒫|² + 4 |U| (F_u + F_v))`.
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

open Rigidity.Proofs.Multiscale (finsetMean affineFun)

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- `B_a(x + y + z) ≤ 3 (B_a(x) + B_a(y) + B_a(z))` for the weighted Dirichlet form. -/
theorem envForm_add_add_le (a : Environment d lam) {S : Finset (Vertex d)}
    (x y z : FiniteClusterFun S) :
    envForm a S (x + y + z) (x + y + z) ≤
      3 * (envForm a S x x + envForm a S y y + envForm a S z z) := by
  have h2 : ∀ s t : FiniteClusterFun S,
      2 * envForm a S s t ≤ envForm a S s s + envForm a S t t := by
    intro s t
    have h := envForm_self_nonneg a S (s - t)
    simp only [map_sub, LinearMap.sub_apply] at h
    rw [envForm_symm a S t s] at h
    linarith
  have hab := h2 x y
  have hac := h2 x z
  have hbc := h2 y z
  have e : envForm a S (x + y + z) (x + y + z) = envForm a S x x + envForm a S y y +
      envForm a S z z + 2 * envForm a S x y + 2 * envForm a S x z + 2 * envForm a S y z := by
    simp only [map_add, LinearMap.add_apply]
    rw [envForm_symm a S y x, envForm_symm a S z x, envForm_symm a S z y]
    ring
  rw [e]
  linarith

/-- **Quadratic response** (Armstrong and Dario, (5.38), pointwise) for the chosen minimizer of
`μ` and maximizer of `ν`, with conductances. -/
theorem envCubeNu_sub_envCubeMu_sub_le_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p q : Fin d → ℝ) :
    envCubeNu a U p - envCubeMu a U q - ∑ i, q i * p i ≤
      envForm a (crossingClusterVertices (openEdges a) U)
          (envCubeNuMaximizer a U p - envCubeMuMinimizer a U q)
          (envCubeNuMaximizer a U p - envCubeMuMinimizer a U q) / 2 / U.latticeVolume +
        |∑ i, q i * p i| / (U.toIntegerCube.size : ℝ) +
        (∑ i, |q i|) * cubeBoundaryError (openEdges a) U p (envCubeNuMaximizer a U p) /
          U.latticeVolume := by
  set u := envCubeMuMinimizer a U q with hu
  set v := envCubeNuMaximizer a U p with hv
  obtain ⟨huA, hvar_u⟩ := envCubeMuMinimizer_spec hd hP hU q
  obtain ⟨hvA, hvar_v⟩ := envCubeNuMaximizer_spec a U p
  obtain ⟨c, hc⟩ := exists_affine_boundary_of_envCubeNu_variation hd hP hU p hvar_v
  have hid := envCubeNu_sub_envCubeMu_eq hd hP hU p q huA hvar_u hvA hvar_v
  have hb := abs_cubeCoarsePairing_sub_le hd hP hU p q hc
  have hvol := U.latticeVolume_pos
  set L : ℝ := (U.toIntegerCube.size : ℝ) with hL
  have hL0 : 0 < L := by
    rw [hL, U.cast_size_toIntegerCube]
    positivity
  have hLvol : L ^ (d - 1) * L = U.latticeVolume := by
    rw [U.latticeVolume_eq_size_pow, ← hL, ← pow_succ, Nat.sub_add_cancel hd]
  set s := ∑ i, q i * p i
  set E := (∑ i, |q i|) * cubeBoundaryError (openEdges a) U p v
  set B := envForm a (crossingClusterVertices (openEdges a) U) (v - u) (v - u)
  have key : envCubeNu a U p - envCubeMu a U q - s - B / 2 / U.latticeVolume =
      ((cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1))) -
        s * L ^ (d - 1)) / U.latticeVolume := by
    rw [eq_div_iff hvol.ne']
    rw [← hLvol] at hid ⊢
    have hB : B / 2 / (L ^ (d - 1) * L) * (L ^ (d - 1) * L) = B / 2 :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [hB]
  have hLd : 0 < L ^ (d - 1) := by positivity
  have h1 : (cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1))) -
      s * L ^ (d - 1) ≤ E + |s| * L ^ (d - 1) := by
    have := le_abs_self (cubeCoarsePairing (openEdges a) U q v - s * (L ^ (d - 1) * (L - 1)))
    have := neg_abs_le s
    nlinarith
  have h2 : envCubeNu a U p - envCubeMu a U q - s - B / 2 / U.latticeVolume ≤
      |s| / L + E / U.latticeVolume := by
    rw [key]
    have e : |s| / L + E / U.latticeVolume = (E + |s| * L ^ (d - 1)) / U.latticeVolume := by
      rw [← hLvol]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right h1 hvol.le
  have e3 : E / U.latticeVolume =
      (∑ i, |q i|) * cubeBoundaryError (openEdges a) U p v / U.latticeVolume := rfl
  linarith

/-- The energy on one resolved subcube of the difference of the minimizers is at most twice the
weighted energy of the differences of Lemma 5.4. -/
theorem envForm_restrict_sub_le_envCubeMuDefect {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U V : TriadicCube d} {n : ℕ}
    (hU : PartitionResolved (openEdges a) U) (hVm : V ∈ U.resolvedSubcubesAt (openEdges a) n)
    (q : Fin d → ℝ) :
    envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
        (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q) ≤
      2 * envCubeMuDefect a U n q := by
  rw [envCubeMuDefect, if_pos ⟨hP, hU⟩]
  have h := Finset.single_le_sum
    (f := fun V' => envForm a (crossingClusterVertices (openEdges a) V')
      (cubeRestrictExt V' (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V' q)
      (cubeRestrictExt V' (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V' q) / 2)
    (fun V' _ => div_nonneg (envForm_self_nonneg _ _ _) (by norm_num)) hVm
  linarith

/-- The same for the maximizers of `ν`. -/
theorem envForm_restrict_sub_le_envCubeNuDefect {a : Environment d lam} {U V : TriadicCube d}
    {n : ℕ} (hVm : V ∈ U.resolvedSubcubesAt (openEdges a) n) (p : Fin d → ℝ) :
    envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V p)
        (cubeRestrictExt V (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V p) ≤
      2 * envCubeNuDefect a U n p := by
  rw [envCubeNuDefect]
  have h := Finset.single_le_sum
    (f := fun V' => envForm a (crossingClusterVertices (openEdges a) V')
      (cubeRestrictExt V' (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V' p)
      (cubeRestrictExt V' (envCubeNuMaximizer a U p) - envCubeNuMaximizer a V' p) / 2)
    (fun V' _ => div_nonneg (envForm_self_nonneg _ _ _) (by norm_num)) hVm
  linarith

/-- **The pointwise chain of the proof of Lemma 5.9 with conductances** (Armstrong and Dario,
(5.38)-(5.41), every dimension `d ≥ 1`): the coefficient `12 d` of the unit chain is divided
by `λ`. -/
theorem envCubeNu_sub_envCubeMu_chain (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {n : ℕ} (hn : 1 ≤ n)
    (hU : PartitionResolved (openEdges a) ⟨n + 1, 0⟩) (hV : PartitionResolved (openEdges a) ⟨n, 0⟩)
    (p q ξ : Fin d → ℝ) :
    envCubeNu a ⟨n, 0⟩ p - envCubeMu a ⟨n, 0⟩ q - ∑ i, q i * p i ≤
      |∑ i, q i * p i| / ((⟨n, 0⟩ : TriadicCube d).toIntegerCube.size : ℝ) +
      (∑ i, |q i|) * cubeBoundaryError (openEdges a) ⟨n, 0⟩ p (envCubeNuMaximizer a ⟨n, 0⟩ p) /
        (⟨n, 0⟩ : TriadicCube d).latticeVolume +
      3 * (envCubeNuDefect a ⟨n + 1, 0⟩ n p + envCubeMuDefect a ⟨n + 1, 0⟩ n q) /
        (⟨n, 0⟩ : TriadicCube d).latticeVolume +
      12 * d / (lam * ((3 : ℝ) ^ n - 1) ^ 2 * (⟨n, 0⟩ : TriadicCube d).latticeVolume) *
        (2 * cubeCoarseningError (openEdges a) ⟨n + 1, 0⟩
            (envCubeNuMaximizer a ⟨n + 1, 0⟩ p - envCubeMuMinimizer a ⟨n + 1, 0⟩ q) +
          4 * (⟨n + 1, 0⟩ : TriadicCube d).latticeVolume *
            (cubeFlatnessError ⟨n + 1, 0⟩ (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩
                (envCubeNuMaximizer a ⟨n + 1, 0⟩ p) (partitionAnchor (openEdges a) x)) ξ +
              cubeFlatnessError ⟨n + 1, 0⟩ (fun x => cubeExtend (openEdges a) ⟨n + 1, 0⟩
                (envCubeMuMinimizer a ⟨n + 1, 0⟩ q) (partitionAnchor (openEdges a) x)) ξ)) := by
  set V : TriadicCube d := ⟨n, 0⟩ with hVdef
  set U : TriadicCube d := ⟨n + 1, 0⟩ with hUdef
  set uU := envCubeMuMinimizer a U q
  set uV := envCubeMuMinimizer a V q
  set vU := envCubeNuMaximizer a U p
  set vV := envCubeNuMaximizer a V p
  have hVm : V ∈ U.resolvedSubcubesAt (openEdges a) n :=
    mem_resolvedSubcubesAt.2 ⟨originCube_mem_subcubesAt n, hV⟩
  have h1 := envCubeNu_sub_envCubeMu_sub_le_envForm hd hP hV p q
  -- the decomposition
  have hdec : vV - uV = (vV - cubeRestrictExt V vU) + cubeRestrictExt V (vU - uU) +
      (cubeRestrictExt V uU - uV) := by
    rw [cubeRestrictExt_sub]
    abel
  have hB3 := envForm_add_add_le a (S := crossingClusterVertices (openEdges a) V)
    (vV - cubeRestrictExt V vU) (cubeRestrictExt V (vU - uU)) (cubeRestrictExt V uU - uV)
  rw [← hdec] at hB3
  have hν : envForm a (crossingClusterVertices (openEdges a) V) (vV - cubeRestrictExt V vU)
      (vV - cubeRestrictExt V vU) ≤ 2 * envCubeNuDefect a U n p := by
    have h := envForm_restrict_sub_le_envCubeNuDefect (a := a) hVm p
    have e : vV - cubeRestrictExt V vU = -(cubeRestrictExt V vU - vV) := by abel
    have hneg : ∀ y : CubeFun (openEdges a) V,
        envForm a (crossingClusterVertices (openEdges a) V) (-y) (-y) =
          envForm a (crossingClusterVertices (openEdges a) V) y y := fun y => by
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [e, hneg]
    exact h
  have hμ := envForm_restrict_sub_le_envCubeMuDefect hP hU hVm q
  -- the Caccioppoli inequality
  set w := vU - uU with hw
  have hwA : w ∈ envCubeHarmonic a U :=
    sub_mem (envCubeNuMaximizer_spec a U p).1 (envCubeMuMinimizer_spec hd hP hU q).1
  set cv := finsetMean U.toIntegerCube.vertices (fun y =>
    cubeExtend (openEdges a) U vU (partitionAnchor (openEdges a) y) - affineFun ξ y) with hcv
  set cu := finsetMean U.toIntegerCube.vertices (fun y =>
    cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) y) - affineFun ξ y) with hcu
  have hcac := envForm_restrict_le_caccioppoli hd hP hn hV hwA (cv - cu)
  -- the coarsening and the flatness
  have hsplit : ∑ x ∈ crossingClusterVertices (openEdges a) U,
        (cubeExtend (openEdges a) U w x - (cv - cu)) ^ 2 ≤
      2 * cubeCoarseningError (openEdges a) U w + 4 * U.latticeVolume *
        (cubeFlatnessError U (fun x =>
            cubeExtend (openEdges a) U vU (partitionAnchor (openEdges a) x)) ξ +
          cubeFlatnessError U (fun x =>
            cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) ξ) := by
    have hpt : ∀ x ∈ crossingClusterVertices (openEdges a) U,
        (cubeExtend (openEdges a) U w x - (cv - cu)) ^ 2 ≤
        2 * (cubeExtend (openEdges a) U w x -
            cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x)) ^ 2 +
          2 * (cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x) -
            (cv - cu)) ^ 2 := fun x _ => by
      nlinarith [sq_nonneg ((cubeExtend (openEdges a) U w x -
        cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x)) -
        (cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x) - (cv - cu)))]
    have hsub : crossingClusterVertices (openEdges a) U ⊆ U.toIntegerCube.vertices :=
      Finset.filter_subset _ _
    have h2 : ∑ x ∈ crossingClusterVertices (openEdges a) U,
        (cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x) - (cv - cu)) ^ 2 ≤
        ∑ x ∈ U.toIntegerCube.vertices,
          (cubeExtend (openEdges a) U w (partitionAnchor (openEdges a) x) - (cv - cu)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have h3 := sum_sq_coarsen_sub_le_cubeFlatness (ω := openEdges a) U vU uU ξ
    rw [← hcv, ← hcu] at h3
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold cubeCoarseningError
    nlinarith
  have hvol := V.latticeVolume_pos
  have hlam : (0 : ℝ) < lam := lam.2.1
  have h3n : (1 : ℝ) < 3 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hr : (0 : ℝ) < ((3 : ℝ) ^ n - 1) ^ 2 := by
    have : (0 : ℝ) < 3 ^ n - 1 := by linarith
    positivity
  have hK0 : 0 ≤ 8 * (d : ℝ) / (lam * ((3 : ℝ) ^ n - 1) ^ 2) := by positivity
  have hcac' := hcac.trans (mul_le_mul_of_nonneg_left hsplit hK0)
  have hBV : envForm a (crossingClusterVertices (openEdges a) V) (vV - uV) (vV - uV) ≤
      3 * (2 * envCubeNuDefect a U n p + 8 * d / (lam * ((3 : ℝ) ^ n - 1) ^ 2) *
        (2 * cubeCoarseningError (openEdges a) U w + 4 * U.latticeVolume *
          (cubeFlatnessError U (fun x =>
              cubeExtend (openEdges a) U vU (partitionAnchor (openEdges a) x)) ξ +
            cubeFlatnessError U (fun x =>
              cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) ξ)) +
        2 * envCubeMuDefect a U n q) := by
    refine hB3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    linarith
  have e : envForm a (crossingClusterVertices (openEdges a) V) (vV - uV) (vV - uV) / 2 /
        V.latticeVolume ≤
      3 * (envCubeNuDefect a U n p + envCubeMuDefect a U n q) / V.latticeVolume +
      12 * d / (lam * ((3 : ℝ) ^ n - 1) ^ 2 * V.latticeVolume) *
        (2 * cubeCoarseningError (openEdges a) U w + 4 * U.latticeVolume *
          (cubeFlatnessError U (fun x =>
              cubeExtend (openEdges a) U vU (partitionAnchor (openEdges a) x)) ξ +
            cubeFlatnessError U (fun x =>
              cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) ξ)) := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have e2 : (3 * (envCubeNuDefect a U n p + envCubeMuDefect a U n q) / V.latticeVolume +
        12 * d / (lam * ((3 : ℝ) ^ n - 1) ^ 2 * V.latticeVolume) *
          (2 * cubeCoarseningError (openEdges a) U w + 4 * U.latticeVolume *
            (cubeFlatnessError U (fun x =>
                cubeExtend (openEdges a) U vU (partitionAnchor (openEdges a) x)) ξ +
              cubeFlatnessError U (fun x =>
                cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) ξ))) *
        (2 * V.latticeVolume) =
        3 * (2 * envCubeNuDefect a U n p + 8 * d / (lam * ((3 : ℝ) ^ n - 1) ^ 2) *
          (2 * cubeCoarseningError (openEdges a) U w + 4 * U.latticeVolume *
            (cubeFlatnessError U (fun x =>
                cubeExtend (openEdges a) U vU (partitionAnchor (openEdges a) x)) ξ +
              cubeFlatnessError U (fun x =>
                cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) ξ)) +
          2 * envCubeMuDefect a U n q) := by
      field_simp
      ring
    rw [e2]
    exact hBV
  linarith

end Rigidity.Conductance
