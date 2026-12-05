import PercolationClusterHomogenization.Proofs.Conductance.RestrictErrorGoodEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHEventEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictOffBad

/-!
# Lemma 5.5 off the bad event above the partition `𝓡`, with conductances

The weighted version of `Proofs/Cluster/GeneralRestrictOffBad.lean`. The bad event
`cubeRestrictBad` (partition cubes of scale at least `⌊n/(2d)⌋`, partition size sums, scales of
the partition `s` of the reverse Hölder cubes, Definition 3.7) is a set of configurations defined
by the open edges only, so it is used as it is, at `ω = openEdges a`. Off it, the conductance-free
part of the proof of Lemma 5.5 is the unit one; the conductances enter through

* the Meyers estimate, in the form `EnvMeyersOn a A₀ ε t K CM` supplied by
  `meyers_rh_uniform_env`: the unit hypothesis with `envLaplacian a` for `openLaplacian` and the
  weighted event `rhGoodLam lam A₀ (openEdges a)` for `rhGood A₀ (openEdges a)`;
* the Dirichlet form of the differences of the harmonic functions
  (`cubeRestrictError_le_of_good_env`).

**The constant** `Λ₀ = restrictOffBadConst` of the unit file becomes `λ⁻¹ Λ₀`, the only change
(`λ B(w, w) ≤ B_a(w, w)`); the energy of the differences is the weighted one, `envForm`,
`envCubeMuDefect`, `envCubeNuDefect`.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
  Rigidity.Proofs.Cluster.GeneralDim
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The Meyers estimate of Proposition 3.8 with conductances** in the form of the consumer
(the conclusion of `meyers_rh_uniform_env` for the environment `a`): the reverse Hölder estimate
on the cell `cube n x₀` for the energy of a function harmonic for `envLaplacian a`, when the cells
of the partition `s` have comparable neighbours, tile `3□`, are good for `rhGoodLam lam A₀` and
have the moment bound `∑ (3^s)^t ≤ K |□|`. -/
def EnvMeyersOn (a : Environment d lam) (A₀ ε t K CM : ℝ) : Prop :=
  ∀ (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ) (x₀ : Vertex d) (s : Vertex d → ℕ),
    (∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 n x₀ → b ∈ U₀) →
    (∀ p ∈ U₀, p ∈ enl 1 n x₀ → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
      envLaplacian a u p = 0) →
    (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
    (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s y ≤ s x + 1) →
    (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
    (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
      (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) →
    ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ t ≤ K * (cube n x₀).card →
    avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2)

/-- **Off the bad event, the quantity of Lemma 5.5 is controlled by the weighted energy of the
differences** (every dimension `d ≥ 1`), above the partition `𝓡`, for functions `u_U` and `u_V`
harmonic for the conductances: the unit bound with `Λ₀` replaced by `λ⁻¹ Λ₀`. -/
theorem cubeRestrictError_le_of_not_mem_cubeRestrictBad_env (hd : 0 < d) {a : Environment d lam}
    {A₀ : ℝ} {s : Configuration d → Vertex d → ℕ} {ε t K CM r : ℝ} {τ : ℕ} {Aτ : ℝ}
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
    (huV : ∀ V ∈ U.subcubesAt n, uV V ∈ envCubeHarmonic a V) :
    cubeRestrictError (openEdges a) U n uU uV ≤
      (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) *
        ((∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) / U.latticeVolume) := by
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
  have h := cubeRestrictError_le_of_good_env hd hP hj1 hjn hnm.le hres uU uV hpq hCM
    (Real.rpow_nonneg hAτ _) Wt hWt hW hA hM
  have hD0 : 0 ≤ (∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
      (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) / U.latticeVolume :=
    div_nonneg (Finset.sum_nonneg fun V _ => div_nonneg (envForm_self_nonneg _ _ _)
      (by norm_num)) U.latticeVolume_pos.le
  have hc0 := two_mul_restrictQuadConst_div_le hd h2dj (Real.rpow_nonneg hAτ (1 / r)) hCM
    (p := 1 + ε / 2)
  have hconst : 2 * (d : ℝ) * (((lam : ℝ)⁻¹ *
      restrictQuadConst d n j 1 (Aτ ^ (1 / r)) CM (1 + ε / 2) (3 ^ j)) / ((3 : ℝ) ^ n) ^ d) ≤
      (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) := by
    calc _ = (lam : ℝ)⁻¹ * (2 * d * (restrictQuadConst d n j 1 (Aτ ^ (1 / r)) CM (1 + ε / 2)
          (3 ^ j) / ((3 : ℝ) ^ n) ^ d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc0 (inv_nonneg.2 lam.2.1.le)
  exact h.trans (mul_le_mul_of_nonneg_right hconst hD0)

/-- **Off the bad event, the quantity of Lemma 5.5 for `μ` is controlled by the weighted
Lemma 5.4** (every dimension `d ≥ 1`), above the partition `𝓡`, with `λ⁻¹ Λ₀`. -/
theorem envCubeMuRestrictError_le_of_not_mem_cubeRestrictBad (hd : 0 < d) {a : Environment d lam}
    {A₀ : ℝ} {s : Configuration d → Vertex d → ℕ} {ε t K CM r : ℝ} {τ : ℕ} {Aτ : ℝ}
    (hpq : (1 + ε / 2).HolderConjugate r) (hτr : ((2 * d - 1 : ℕ) : ℝ) * r ≤ τ) (hCM : 0 ≤ CM)
    (hAτ : 0 ≤ Aτ) (hMey : EnvMeyersOn a A₀ ε t K CM) (hP : PartitionEvent (openEdges a))
    (hs : (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
        s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a))
    {U : TriadicCube d} {n : ℕ} (hn : 2 * d ≤ n) (hnm : n < U.scale)
    (hgood : openEdges a ∉ cubeRestrictBad s t K τ Aτ U n) (q : Fin d → ℝ) :
    envCubeMuRestrictError a U n q ≤
      (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) *
        (envCubeMuDefect a U n q / U.latticeVolume) := by
  have hres := scale_lt_of_not_mem_cubeRestrictBad hP hgood
  have hjn : n / (2 * d) < n := Nat.div_lt_self (by omega) (by omega)
  have hU : PartitionResolved (openEdges a) U := fun z hz => (hres z hz).le.trans (by omega)
  have hVr : ∀ V ∈ U.subcubesAt n, PartitionResolved (openEdges a) V := fun V hV z hz => by
    rw [TriadicCube.scale_of_mem_subcubesAt hV]
    exact (hres z (TriadicCube.subset_of_mem_subcubesAt hnm.le hV hz)).le.trans hjn.le
  have h := cubeRestrictError_le_of_not_mem_cubeRestrictBad_env hd hpq hτr hCM hAτ hMey hP hs hn
    hnm hgood (envCubeMuMinimizer a U q) (envCubeMuMinimizer_spec hd hP hU q).1
    (fun V => envCubeMuMinimizer a V q)
    (fun V hV => (envCubeMuMinimizer_spec hd hP (hVr V hV) q).1)
  rw [envCubeMuRestrictError, envCubeMuDefect, if_pos ⟨hP, hU⟩,
    resolvedSubcubesAt_eq_of_lt hjn hnm.le hres]
  exact h

/-- **Off the bad event, the quantity of Lemma 5.5 for `ν` is controlled by the weighted
Lemma 5.4** (every dimension `d ≥ 1`), above the partition `𝓡`, with `λ⁻¹ Λ₀`. -/
theorem envCubeNuRestrictError_le_of_not_mem_cubeRestrictBad (hd : 0 < d) {a : Environment d lam}
    {A₀ : ℝ} {s : Configuration d → Vertex d → ℕ} {ε t K CM r : ℝ} {τ : ℕ} {Aτ : ℝ}
    (hpq : (1 + ε / 2).HolderConjugate r) (hτr : ((2 * d - 1 : ℕ) : ℝ) * r ≤ τ) (hCM : 0 ≤ CM)
    (hAτ : 0 ≤ Aτ) (hMey : EnvMeyersOn a A₀ ε t K CM) (hP : PartitionEvent (openEdges a))
    (hs : (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
      (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
        s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
      ∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
        (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a))
    {U : TriadicCube d} {n : ℕ} (hn : 2 * d ≤ n) (hnm : n < U.scale)
    (hgood : openEdges a ∉ cubeRestrictBad s t K τ Aτ U n) (ξ : Fin d → ℝ) :
    envCubeNuRestrictError a U n ξ ≤
      (lam : ℝ)⁻¹ * restrictOffBadConst d (Aτ ^ (1 / r)) CM (1 + ε / 2) *
        (envCubeNuDefect a U n ξ / U.latticeVolume) := by
  have hres := scale_lt_of_not_mem_cubeRestrictBad hP hgood
  have hjn : n / (2 * d) < n := Nat.div_lt_self (by omega) (by omega)
  have hU : PartitionResolved (openEdges a) U := fun z hz => (hres z hz).le.trans (by omega)
  have hVr : ∀ V ∈ U.subcubesAt n, PartitionResolved (openEdges a) V := fun V hV z hz => by
    rw [TriadicCube.scale_of_mem_subcubesAt hV]
    exact (hres z (TriadicCube.subset_of_mem_subcubesAt hnm.le hV hz)).le.trans hjn.le
  have h := cubeRestrictError_le_of_not_mem_cubeRestrictBad_env hd hpq hτr hCM hAτ hMey hP hs hn
    hnm hgood (envCubeNuMaximizer a U ξ) (envCubeNuMaximizer_spec a U ξ).1
    (fun V => envCubeNuMaximizer a V ξ) (fun V _ => (envCubeNuMaximizer_spec a V ξ).1)
  rw [envCubeNuRestrictError_eq hP hU hVr, envCubeNuDefect,
    resolvedSubcubesAt_eq_of_lt hjn hnm.le hres]
  exact h

end Rigidity.Conductance
