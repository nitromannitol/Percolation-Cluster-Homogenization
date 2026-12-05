import PercolationClusterHomogenization.Proofs.Conductance.RestrictOffBadEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictMajorantEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictField

/-!
# Lemma 5.5 for the pairings with a bounded field, with conductances: deterministic part

The weighted version of the deterministic part of `Proofs/Cluster/GeneralRestrictField.lean`, the
form of Lemma 5.5 used in Step 3 of the proof of Lemma 5.7 of Armstrong and Dario: the pairing of
the coarsened gradients with a bounded lattice field `g`, `|g| ≤ G`. Only the minimizers of `μ`
are used by the closure of Lemma 5.9 (`GeneralOneVarEst.lean`), so only `μ` is ported
(`envCubeMuRestrictFieldError`). The quantity `cubeRestrictFieldError` of the unit file, the
pairing `latticeEdgePairing`, the coarsening, the Cauchy–Schwarz inequality
(`cubeRestrictFieldError_le_energy`) and the nonnegativity do not involve the conductances and are
used as they are at `ω = openEdges a`.

* **Good event** (`cubeRestrictFieldError_le_of_good_env`): the unit bound with `Λ` replaced by
  `λ⁻¹ Λ` and the unit form by the weighted one (`cubeForm_le_inv_lam_mul_envForm`, through
  `latticeEdgePairing_cubeExtend_sq_le_envForm`).
* **Off the bad event** (`cubeRestrictFieldError_le_of_not_mem_cubeRestrictBad_env`,
  `envCubeMuRestrictFieldError_le_of_not_mem_cubeRestrictBad`): the bound
  `G² (λ⁻¹ Λ₀) D^env_n(U, q) / |U|`, the Meyers estimate being `EnvMeyersOn`.
* **Majorant** (`envCubeMuRestrictFieldError_le_sizeSum`): `G²` times the weighted majorant
  `16 d² (λ⁻² d² K²) K² |q|² S(U)² / |U|` of `envCubeMuRestrictError_le_sizeSum`.

**Constant changes:** `Λ₀` becomes `λ⁻¹ Λ₀` off the bad event and the majorant constant carries
`λ⁻²`, as in the weighted bounds for the directions `eᵢ`; `G²` replaces the number `d` of
directions as in the unit file.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
  Rigidity.Proofs.Cluster.GeneralDim
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The quantity of Lemma 5.5 for a field and the weighted minimizers of `μ`.** -/
noncomputable def envCubeMuRestrictFieldError (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (q : Fin d → ℝ) (g : Vertex d → Fin d → ℝ) : ℝ :=
  cubeRestrictFieldError (openEdges a) U n g (envCubeMuMinimizer a U q)
    fun V => envCubeMuMinimizer a V q

/-- **The quantity of Lemma 5.5 for a field on the good event** (deterministic part, every
dimension `d ≥ 1`, with conductances): the unit bound with `Λ` replaced by `λ⁻¹ Λ`. -/
theorem cubeRestrictFieldError_le_of_good_env (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d} {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n)
    (hn : n ≤ U.scale) (hres : ∀ x ∈ U.vertices, (partitionCube (openEdges a) x).scale < j)
    (uU : CubeFun (openEdges a) U) (uV : ∀ V : TriadicCube d, CubeFun (openEdges a) V)
    {g : Vertex d → Fin d → ℝ} {G : ℝ} (hg : ∀ x i, |g x i| ≤ G) {ε r CM A W : ℝ}
    (hpq : (1 + ε / 2).HolderConjugate r) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
    (Wt : Vertex d → ℝ) (hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z)
    (hW : ∀ z ∈ U.vertices, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W)
    (hA : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j,
      avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) ^ (1 / r) ≤ A)
    (hM : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j, avg (cube c.1 c.2) (fun x =>
        clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V uU - uV V)) x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 c.1 c.2) (clusterEnergy (openEdges a)
          (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V uU - uV V))) ^ (1 + ε / 2)) :
    cubeRestrictFieldError (openEdges a) U n g uU uV ≤
      2 * (((lam : ℝ)⁻¹ * restrictQuadConst d n j G A CM (1 + ε / 2) W) / ((3 : ℝ) ^ n) ^ d) *
        ((∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) /
            U.latticeVolume) := by
  set Λ := (lam : ℝ)⁻¹ * restrictQuadConst d n j G A CM (1 + ε / 2) W with hΛ
  have hN := card_subcubesAt_mul_general U hn
  have hvolU := U.latticeVolume_pos
  have hS : (0 : ℝ) < ((3 : ℝ) ^ n) ^ d := by positivity
  have hNpos : (0 : ℝ) < (U.subcubesAt n).card := by
    rcases (Nat.cast_nonneg (α := ℝ) (U.subcubesAt n).card).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_mul] at hN
      exact hvolU.ne' hN.symm
  have hterm : ∀ V ∈ U.subcubesAt n,
      ((latticeEdgePairing V.toIntegerCube.vertices g
          (fun x => cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) -
        latticeEdgePairing V.toIntegerCube.vertices g
          (fun x => cubeExtend (openEdges a) V (uV V) (partitionAnchor (openEdges a) x))) /
            V.latticeVolume) ^ 2 ≤
      (Λ / (((3 : ℝ) ^ n) ^ d) ^ 2) * envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) := by
    intro V hV
    have hVs : V.scale = n := TriadicCube.scale_of_mem_subcubesAt hV
    have hVU : V.vertices ⊆ U.vertices := TriadicCube.subset_of_mem_subcubesAt hn hV
    have hresV : ∀ x ∈ V.vertices, (partitionCube (openEdges a) x).scale < j :=
      fun x hx => hres x (hVU hx)
    have hVr : PartitionResolved (openEdges a) V := fun z hz => (hresV z hz).le.trans (by omega)
    have hWV : ∀ z ∈ crossingClusterVertices (openEdges a) V,
        (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W :=
      fun z hz => hW z (hVU ((V.mem_toIntegerCube_vertices z).1 (Finset.filter_subset _ _ hz)))
    have hvol : V.latticeVolume = ((3 : ℝ) ^ n) ^ d := by rw [TriadicCube.latticeVolume, hVs]
    have hcov : ∀ z ∈ partitionBoxCluster (openEdges a) (innerCube V j), ∃ c ∈ midCubeCells V j,
        z ∈ cube c.1 c.2 := fun z hz => midCubeCells_cover V j (mem_partitionBoxCluster.1 hz).1
    have hb := latticeEdgePairing_cubeExtend_sq_le_envForm hd hP hVr (by omega : j < V.scale)
      hresV (cubeRestrictExt V uU - uV V) hg Wt hWt hWV hpq hCM hA0 (midCubeCells V j)
      (N := 3 ^ d) hcov (fun c hc => midCubeCells_enl_subset hj1 (by omega) hc)
      (fun x => card_midCubeCells_filter_le V j x) (hA V hV) (hM V hV)
    rw [hVs] at hb
    rw [latticeEdgePairing_coarsen_sub_coarsen hd hP hVr uU (uV V) g, div_pow, hvol,
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    refine hb.trans (le_of_eq ?_)
    rw [hΛ, restrictQuadConst]
    ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hfinal : ((U.subcubesAt n).card : ℝ)⁻¹ * ((Λ / (((3 : ℝ) ^ n) ^ d) ^ 2) *
      ∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V)) =
      2 * (Λ / ((3 : ℝ) ^ n) ^ d) * ((∑ V ∈ U.subcubesAt n,
        envForm a (crossingClusterVertices (openEdges a) V) (cubeRestrictExt V uU - uV V)
          (cubeRestrictExt V uU - uV V) / 2) / U.latticeVolume) := by
    rw [← Finset.sum_div, ← hN]
    field_simp
  unfold cubeRestrictFieldError
  calc ((U.subcubesAt n).card : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n,
        ((latticeEdgePairing V.toIntegerCube.vertices g
            (fun x => cubeExtend (openEdges a) U uU (partitionAnchor (openEdges a) x)) -
          latticeEdgePairing V.toIntegerCube.vertices g
            (fun x => cubeExtend (openEdges a) V (uV V) (partitionAnchor (openEdges a) x))) /
              V.latticeVolume) ^ 2
      ≤ ((U.subcubesAt n).card : ℝ)⁻¹ * ((Λ / (((3 : ℝ) ^ n) ^ d) ^ 2) *
          ∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
            (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNpos.le)
    _ = _ := hfinal

/-- **Off the bad event, the quantity of Lemma 5.5 for a field is controlled by the weighted
energy of the differences** (every dimension `d ≥ 1`), above the partition `𝓡`, for functions
harmonic for the conductances: the unit bound with `Λ₀` replaced by `λ⁻¹ Λ₀`. -/
theorem cubeRestrictFieldError_le_of_not_mem_cubeRestrictBad_env (hd : 0 < d)
    {a : Environment d lam} {A₀ : ℝ} {s : Configuration d → Vertex d → ℕ}
    {ε t K CM r : ℝ} {τ : ℕ} {Aτ : ℝ}
    (hpq : (1 + ε / 2).HolderConjugate r) (hτr : ((2 * d - 1 : ℕ) : ℝ) * r ≤ τ) (hCM : 0 ≤ CM)
    (hAτ : 0 ≤ Aτ) (hMey : EnvMeyersOn a A₀ ε t K CM) (hP : PartitionEvent (openEdges a))
    (hs : (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
        s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a))
    {U : TriadicCube d} {n : ℕ} (hn : 2 * d ≤ n) (hnm : n < U.scale)
    (hgood : openEdges a ∉ cubeRestrictBad s t K τ Aτ U n) (uU : CubeFun (openEdges a) U)
    (huU : uU ∈ envCubeHarmonic a U) (uV : ∀ V : TriadicCube d, CubeFun (openEdges a) V)
    (huV : ∀ V ∈ U.subcubesAt n, uV V ∈ envCubeHarmonic a V) {g : Vertex d → Fin d → ℝ} {G : ℝ}
    (hg : ∀ x i, |g x i| ≤ G) :
    cubeRestrictFieldError (openEdges a) U n g uU uV ≤
      G ^ 2 * ((lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2)) *
        ((∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) /
            U.latticeVolume) := by
  obtain ⟨hcell, hnb, hRH⟩ := hs
  set j := n / (2 * d) with hj
  have hj1 : 1 ≤ j := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hjn : j < n := Nat.div_lt_self (by omega) (by omega)
  have h2dj : 2 * d * j ≤ n := Nat.mul_div_le n (2 * d)
  have hres : ∀ x ∈ U.vertices, (partitionCube (openEdges a) x).scale < j := fun x hx => by
    by_contra h
    exact hgood (Set.mem_union_left _
      ⟨hP, x, (U.mem_toIntegerCube_vertices x).2 hx, not_lt.1 h⟩)
  have hcells : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j,
      ∑ x ∈ cube c.1 c.2, ((3 : ℝ) ^ (partitionCube (openEdges a) x).scale) ^ τ ≤
        Aτ * (cube c.1 c.2).card ∧
      (∀ z ∈ enl 1 c.1 c.2, s (openEdges a) z ≤ c.1) ∧
      ∑ x ∈ cube c.1 c.2, ((3 : ℝ) ^ s (openEdges a) x) ^ t ≤ K * (cube c.1 c.2).card := by
    intro V hV c hc
    have hnot : openEdges a ∉ ({ω | Aτ * (cube c.1 c.2).card <
          ∑ x ∈ cube c.1 c.2, ((3 : ℝ) ^ (partitionCube ω x).scale) ^ τ} ∪
        {ω | (∃ z ∈ enl 1 c.1 c.2, c.1 < s ω z) ∨
          K * (cube c.1 c.2).card < ∑ x ∈ cube c.1 c.2, ((3 : ℝ) ^ s ω x) ^ t}) := fun h =>
      hgood (Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨V, hV, Set.mem_iUnion₂.2 ⟨c, hc, h⟩⟩))
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_exists, not_and] at hnot
    exact ⟨hnot.1, fun z hz => hnot.2.1 z hz, hnot.2.2⟩
  set Wt : Vertex d → ℝ := fun z => (3 : ℝ) ^ (partitionCube (openEdges a) z).scale with hWtdef
  have hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z := fun z => le_rfl
  have hW : ∀ z ∈ U.vertices, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ 3 ^ j :=
    fun z hz => pow_le_pow_right₀ (by norm_num) (hres z hz).le
  have hr0 : 0 < r := hpq.symm.pos
  have hA : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j,
      avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) ^ (1 / r) ≤ Aτ ^ (1 / r) := by
    intro V hV c hc
    have hsum := (hcells V hV c hc).1
    have hpt : ∀ x, (Wt x ^ (2 * d - 1)) ^ r ≤
        ((3 : ℝ) ^ (partitionCube (openEdges a) x).scale) ^ τ := by
      intro x
      have h1 : (1 : ℝ) ≤ Wt x := one_le_pow₀ (by norm_num)
      rw [← Real.rpow_natCast (Wt x) (2 * d - 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 hτr
    have hcpos := card_cube_pos c.1 c.2
    have havg : avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) ≤ Aτ := by
      rw [avg, div_le_iff₀ hcpos]
      exact (Finset.sum_le_sum fun x _ => hpt x).trans hsum
    have havg0 : 0 ≤ avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) :=
      div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (by positivity) _)
        (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow havg0 havg (by positivity)
  have hM : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j, avg (cube c.1 c.2) (fun x =>
        clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V uU - uV V)) x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 c.1 c.2) (clusterEnergy (openEdges a)
          (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V uU - uV V))) ^ (1 + ε / 2) := by
    intro V hV c hc
    have hVs : V.scale = n := TriadicCube.scale_of_mem_subcubesAt hV
    have hVU : V.vertices ⊆ U.vertices := TriadicCube.subset_of_mem_subcubesAt hnm.le hV
    have hVr : PartitionResolved (openEdges a) V := fun z hz =>
      (hres z (hVU hz)).le.trans (by omega)
    have hjV : j < V.scale := by omega
    have hw := sub_mem_envCubeHarmonic_of_mem_subcubesAt hd hP hnm.le hV hVr huU (huV V hV)
    obtain ⟨-, hsk, hmom⟩ := hcells V hV c hc
    refine hMey (crossingClusterVertices (openEdges a) V)
      (cubeExtend (openEdges a) V (cubeRestrictExt V uU - uV V)) c.1 c.2 (s (openEdges a))
      ?_ ?_ hcell hnb ?_ (fun k y hy _ => hRH k y hy) hmom
    · intro p hp b hadj hb
      have hbV : b ∈ V.vertices := (V.mem_toIntegerCube_vertices b).1
        (midCubeCells_enl_subset hj1 hjV hc hb)
      exact mem_crossingClusterVertices.2
        (mem_crossingCluster_of_adj (mem_crossingClusterVertices.1 hp) hbV hadj)
    · intro p hp hpE hall
      exact envLaplacian_cubeExtend_eq_zero hw hp
        (midCubeCells_isLatticeInterior hj1 hjV hc hpE) hall
    · intro z hz
      exact (cube_mono (hsk z hz) z).trans (cube_subset_enl_of_mem hz)
  have h := cubeRestrictFieldError_le_of_good_env hd hP hj1 hjn hnm.le hres uU uV hg hpq hCM
    (Real.rpow_nonneg hAτ _) Wt hWt hW hA hM
  have hD0 : 0 ≤ (∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
      (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) / U.latticeVolume :=
    div_nonneg (Finset.sum_nonneg fun V _ => div_nonneg (envForm_self_nonneg _ _ _)
      (by norm_num)) U.latticeVolume_pos.le
  have hconst := two_mul_restrictQuadConst_div_le hd h2dj (Real.rpow_nonneg hAτ (1 / r)) hCM
    (n := n) (j := j) (p := 1 + ε / 2)
  have hx0 : 0 ≤ restrictQuadConst d n j 1 (Aτ ^ (1 / r)) CM (1 + ε / 2) (3 ^ j) /
      ((3 : ℝ) ^ n) ^ d :=
    div_nonneg (restrictQuadConst_nonneg (Real.rpow_nonneg hAτ _) hCM (by positivity))
      (by positivity)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : (0 : ℝ) ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
  have h2 : 2 * (restrictQuadConst d n j 1 (Aτ ^ (1 / r)) CM (1 + ε / 2) (3 ^ j) /
      ((3 : ℝ) ^ n) ^ d) ≤ restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) := by
    refine le_trans ?_ hconst
    nlinarith
  have hle : 2 * (((lam : ℝ)⁻¹ * restrictQuadConst d n j G (Aτ ^ (1 / r)) CM (1 + ε / 2)
      (3 ^ j)) / ((3 : ℝ) ^ n) ^ d) ≤
      G ^ 2 * ((lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2)) := by
    rw [restrictQuadConst_eq_sq_mul]
    calc 2 * (((lam : ℝ)⁻¹ * (G ^ 2 * restrictQuadConst d n j 1 (Aτ ^ (1 / r)) CM (1 + ε / 2)
          (3 ^ j))) / ((3 : ℝ) ^ n) ^ d)
        = G ^ 2 * (lam : ℝ)⁻¹ * (2 * (restrictQuadConst d n j 1 (Aτ ^ (1 / r)) CM
            (1 + ε / 2) (3 ^ j) / ((3 : ℝ) ^ n) ^ d)) := by ring
      _ ≤ G ^ 2 * (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  exact h.trans (mul_le_mul_of_nonneg_right hle hD0)

/-- **Off the bad event, the quantity of Lemma 5.5 for a field and the weighted minimizers of `μ`
is controlled by Lemma 5.4 with conductances** (every dimension `d ≥ 1`), with `λ⁻¹ Λ₀`. -/
theorem envCubeMuRestrictFieldError_le_of_not_mem_cubeRestrictBad (hd : 0 < d)
    {a : Environment d lam} {A₀ : ℝ} {s : Configuration d → Vertex d → ℕ}
    {ε t K CM r : ℝ} {τ : ℕ} {Aτ : ℝ}
    (hpq : (1 + ε / 2).HolderConjugate r) (hτr : ((2 * d - 1 : ℕ) : ℝ) * r ≤ τ) (hCM : 0 ≤ CM)
    (hAτ : 0 ≤ Aτ) (hMey : EnvMeyersOn a A₀ ε t K CM) (hP : PartitionEvent (openEdges a))
    (hs : (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
        s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a))
    {U : TriadicCube d} {n : ℕ} (hn : 2 * d ≤ n) (hnm : n < U.scale)
    (hgood : openEdges a ∉ cubeRestrictBad s t K τ Aτ U n) (q : Fin d → ℝ)
    {g : Vertex d → Fin d → ℝ} {G : ℝ} (hg : ∀ x i, |g x i| ≤ G) :
    envCubeMuRestrictFieldError a U n q g ≤
      G ^ 2 * ((lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2)) *
        (envCubeMuDefect a U n q / U.latticeVolume) := by
  have hres := scale_lt_of_not_mem_cubeRestrictBad hP hgood
  have hjn : n / (2 * d) < n := Nat.div_lt_self (by omega) (by omega)
  have hU : PartitionResolved (openEdges a) U := fun z hz => (hres z hz).le.trans (by omega)
  have hVr : ∀ V ∈ U.subcubesAt n, PartitionResolved (openEdges a) V := fun V hV z hz => by
    rw [TriadicCube.scale_of_mem_subcubesAt hV]
    exact (hres z (TriadicCube.subset_of_mem_subcubesAt hnm.le hV hz)).le.trans hjn.le
  have h := cubeRestrictFieldError_le_of_not_mem_cubeRestrictBad_env hd hpq hτr hCM hAτ hMey hP
    hs hn hnm hgood (envCubeMuMinimizer a U q) (envCubeMuMinimizer_spec hd hP hU q).1
    (fun V => envCubeMuMinimizer a V q)
    (fun V hV => (envCubeMuMinimizer_spec hd hP (hVr V hV) q).1) hg
  rw [envCubeMuRestrictFieldError, envCubeMuDefect, if_pos ⟨hP, hU⟩,
    resolvedSubcubesAt_eq_of_lt hjn hnm.le hres]
  exact h

end Rigidity.Conductance
