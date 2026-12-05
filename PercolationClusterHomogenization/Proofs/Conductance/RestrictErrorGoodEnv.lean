import PercolationClusterHomogenization.Proofs.Conductance.RestrictQuadEnv
import PercolationClusterHomogenization.Proofs.Conductance.CaccioppoliEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeSubadditive
import PercolationClusterHomogenization.Proofs.Conductance.CubeNuEnergyDefect
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictErrorGood

/-!
# The quantity of Lemma 5.5 of Armstrong and Dario on the good event, with conductances

The weighted version of `Proofs/Cluster/GeneralRestrictErrorGood.lean`. The quantity of display
(5.12) of Armstrong and Dario, `N⁻¹ ∑_V ∑ᵢ (|V|⁻¹ (⟨eᵢ, ∇[u_U]_𝒫⟩_V - ⟨eᵢ, ∇[u_V]_𝒫⟩_V))²`, only
involves the coarsening, the lattice edge pairing and the coarse pairing, which do not involve the
conductances; `cubeRestrictError (openEdges a) U n uU uV` is therefore used as it is, for the
weighted minimizers `envCubeMuMinimizer` and the weighted maximizers `envCubeNuMaximizer`
(`envCubeMuRestrictError`, `envCubeNuRestrictError`). The hypothesis of the good event is the
unit one at `ω = openEdges a`, including the Meyers estimate `hM` for the energy `clusterEnergy
(openEdges a)` of the difference `w_V = u_U|_V - u_V` (the conductance-free `clusterEnergy`).

* **The link from the weighted cube problem to the Laplacian with conductances.** A function of
  `envCubeHarmonic a V` extended by zero satisfies `envLaplacian a u x = 0` at the lattice-interior
  points of the cluster all of whose open neighbours lie in the cluster
  (`envLaplacian_cubeExtend_eq_zero`, the weighted `openLaplacian_cubeExtend_eq_zero`), and the
  difference of the restriction of a harmonic function on `U` and a harmonic function on a
  resolved subcube `V` is in `envCubeHarmonic a V`
  (`sub_mem_envCubeHarmonic_of_mem_subcubesAt`). These are the inputs of the weighted Meyers
  estimate (`partition_meyers_env`, `meyers_rh_uniform_env`) for `w_V`.
* **The deterministic bound on the good event** (`cubeRestrictError_le_of_good_env`,
  `envCubeMuRestrictError_le_of_good`, `envCubeNuRestrictError_le_of_good`). The statements are
  the unit ones with the weighted energies of the differences `envCubeMuDefect`,
  `envCubeNuDefect` (resp. `envForm`) and **the constant `Λ = restrictQuadConst` replaced by
  `λ⁻¹ Λ`**, which is the only constant change: the unit bound `cubeRestrictError_le_of_good`
  holds at `ω = openEdges a` with the unit form `B`, and `B(w, w) ≤ λ⁻¹ B_a(w, w)`
  (`cubeForm_le_inv_lam_mul_envForm`).
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Harmonic functions on the cluster have vanishing Laplacian with conductances** at the
lattice-interior points of the cluster all of whose open neighbours lie in the cluster: a function
of `envCubeHarmonic a V` extended by zero is `envLaplacian a`-harmonic there. -/
theorem envLaplacian_cubeExtend_eq_zero {a : Environment d lam} {V : TriadicCube d}
    {u : CubeFun (openEdges a) V} (hu : u ∈ envCubeHarmonic a V) {x : Vertex d}
    (hx : x ∈ crossingClusterVertices (openEdges a) V) (hint : V.IsLatticeInterior x)
    (hnb : ∀ y, (openGraph (openEdges a)).Adj x y → y ∈ crossingClusterVertices (openEdges a) V) :
    envLaplacian a (cubeExtend (openEdges a) V u) x = 0 := by
  have h0 := mem_envCubeHarmonic.1 hu ⟨x, hx⟩ hint
  rw [envOperatorAt_apply] at h0
  unfold envLaplacian
  have hset : (openGraph (openEdges a)).neighborFinset x =
      (crossingClusterVertices (openEdges a) V).filter
        fun y => (openGraph (openEdges a)).Adj x y := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => ⟨hnb y h, h⟩, fun h => h.2⟩
  rw [hset, Finset.sum_filter, ← Finset.sum_coe_sort (crossingClusterVertices (openEdges a) V)]
  have hneg : ∑ y : ↥(crossingClusterVertices (openEdges a) V),
      (if (openGraph (openEdges a)).Adj x y.1 then edgeConductance a x y.1 *
        (cubeExtend (openEdges a) V u y.1 - cubeExtend (openEdges a) V u x) else 0) =
      -∑ y : ↥(crossingClusterVertices (openEdges a) V),
        edgeConductance a x y.1 * (u ⟨x, hx⟩ - u y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cubeExtend_apply_of_mem u y.2, cubeExtend_apply_of_mem u hx]
    split_ifs with hadj
    · ring
    · rw [edgeConductance_eq_ite_openGraph, if_neg hadj]
      ring
  rw [hneg, h0, neg_zero]

/-- The difference of the restriction of a harmonic function on `U` and a harmonic function on a
resolved subcube `V` is in `envCubeHarmonic a V`. -/
theorem sub_mem_envCubeHarmonic_of_mem_subcubesAt (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U V : TriadicCube d} {n : ℕ} (hn : n ≤ U.scale)
    (hV : V ∈ U.subcubesAt n) (hVr : PartitionResolved (openEdges a) V)
    {uU : CubeFun (openEdges a) U} (huU : uU ∈ envCubeHarmonic a U)
    {uV : CubeFun (openEdges a) V} (huV : uV ∈ envCubeHarmonic a V) :
    cubeRestrictExt V uU - uV ∈ envCubeHarmonic a V :=
  sub_mem (cubeRestrictExt_mem_envCubeHarmonic (TriadicCube.subset_of_mem_subcubesAt hn hV)
    (crossingClusterVertices_subset_of_mem_resolvedSubcubesAt hd hP hn
      (mem_resolvedSubcubesAt.2 ⟨hV, hVr⟩)) huU) huV

/-- **The quantity of display (5.12) for `μ` with conductances** (Lemma 5.5 of Armstrong and Dario,
first term): the unit `cubeRestrictError` for the minimizers `envCubeMuMinimizer`. -/
noncomputable def envCubeMuRestrictError (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (q : Fin d → ℝ) : ℝ :=
  cubeRestrictError (openEdges a) U n (envCubeMuMinimizer a U q)
    fun V => envCubeMuMinimizer a V q

/-- The maximizer of `ν(U, p)` with conductances on the partition event and for a resolved cube,
and zero otherwise. -/
noncomputable def envCubeNuSolution (a : Environment d lam) (U : TriadicCube d)
    (p : Fin d → ℝ) : CubeFun (openEdges a) U :=
  if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) U then
    envCubeNuMaximizer a U p else 0

theorem envCubeNuSolution_eq {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    {U : TriadicCube d} (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) :
    envCubeNuSolution a U p = envCubeNuMaximizer a U p := by
  rw [envCubeNuSolution, if_pos ⟨hP, hU⟩]

/-- **The quantity of display (5.12) for `ν` with conductances** (Lemma 5.5 of Armstrong and
Dario, second term). -/
noncomputable def envCubeNuRestrictError (a : Environment d lam) (U : TriadicCube d) (n : ℕ)
    (p : Fin d → ℝ) : ℝ :=
  cubeRestrictError (openEdges a) U n (envCubeNuSolution a U p)
    fun V => envCubeNuSolution a V p

/-- With `U` and its subcubes resolved, the quantity of display (5.12) for `ν` is that of the
weighted maximizers. -/
theorem envCubeNuRestrictError_eq {a : Environment d lam} (hP : PartitionEvent (openEdges a))
    {U : TriadicCube d} {n : ℕ} (hU : PartitionResolved (openEdges a) U)
    (hV : ∀ V ∈ U.subcubesAt n, PartitionResolved (openEdges a) V) (p : Fin d → ℝ) :
    envCubeNuRestrictError a U n p =
      cubeRestrictError (openEdges a) U n (envCubeNuMaximizer a U p)
        fun V => envCubeNuMaximizer a V p := by
  unfold envCubeNuRestrictError cubeRestrictError
  rw [envCubeNuSolution_eq hP hU]
  congr 1
  exact Finset.sum_congr rfl fun V hVm => by
    simp only
    rw [envCubeNuSolution_eq hP (hV V hVm)]

/-- **The quantity of display (5.12) on the good event** (Armstrong and Dario, Lemma 5.5,
deterministic part, with conductances), for functions `u_U` and `u_V`: the unit bound
`cubeRestrictError_le_of_good` with `Λ` replaced by `λ⁻¹ Λ` and the unit Dirichlet form by the
weighted one. -/
theorem cubeRestrictError_le_of_good_env (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hn : n ≤ U.scale)
    (hres : ∀ x ∈ U.vertices, (partitionCube (openEdges a) x).scale < j)
    (uU : CubeFun (openEdges a) U) (uV : ∀ V : TriadicCube d, CubeFun (openEdges a) V)
    {ε r CM A W : ℝ} (hpq : (1 + ε / 2).HolderConjugate r) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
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
    cubeRestrictError (openEdges a) U n uU uV ≤
      2 * d * (((lam : ℝ)⁻¹ * restrictQuadConst d n j 1 A CM (1 + ε / 2) W) /
          ((3 : ℝ) ^ n) ^ d) *
        ((∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) /
            U.latticeVolume) := by
  have h := cubeRestrictError_le_of_good hd hP hj1 hjn hn hres uU uV hpq hCM hA0 Wt hWt hW hA hM
  set Λ := restrictQuadConst d n j 1 A CM (1 + ε / 2) W with hΛ
  have hW0 : 0 ≤ W := (by positivity : (0 : ℝ) ≤ 3 ^ _).trans (hW _ U.center_mem)
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛ, restrictQuadConst]
    have : 0 ≤ CM ^ (1 / (1 + ε / 2)) := Real.rpow_nonneg hCM _
    positivity
  have hvol := U.latticeVolume_pos
  have hsum : ∑ V ∈ U.subcubesAt n, cubeForm (openEdges a) V (cubeRestrictExt V uU - uV V)
      (cubeRestrictExt V uU - uV V) / 2 ≤
      (lam : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n, envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun V _ => ?_
    have := cubeForm_le_inv_lam_mul_envForm a V (cubeRestrictExt V uU - uV V)
    linarith
  have hfac : 0 ≤ 2 * (d : ℝ) * (Λ / ((3 : ℝ) ^ n) ^ d) := by positivity
  refine h.trans ?_
  calc 2 * (d : ℝ) * (Λ / ((3 : ℝ) ^ n) ^ d) * ((∑ V ∈ U.subcubesAt n,
          cubeForm (openEdges a) V (cubeRestrictExt V uU - uV V)
            (cubeRestrictExt V uU - uV V) / 2) / U.latticeVolume)
      ≤ 2 * (d : ℝ) * (Λ / ((3 : ℝ) ^ n) ^ d) * (((lam : ℝ)⁻¹ * ∑ V ∈ U.subcubesAt n,
          envForm a (crossingClusterVertices (openEdges a) V)
            (cubeRestrictExt V uU - uV V) (cubeRestrictExt V uU - uV V) / 2) /
            U.latticeVolume) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hvol.le) hfac
    _ = _ := by ring

/-- **The quantity of display (5.12) for `μ` on the good event** (Armstrong and Dario,
Lemma 5.5, deterministic part, with conductances): it is at most `2d λ⁻¹ Λ / 3^{dn}` times the
normalized weighted energy `D^env_n(U, q) / |U|` of the differences of Lemma 5.4. -/
theorem envCubeMuRestrictError_le_of_good (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hn : n ≤ U.scale)
    (hres : ∀ x ∈ U.vertices, (partitionCube (openEdges a) x).scale < j) (q : Fin d → ℝ)
    {ε r CM A W : ℝ} (hpq : (1 + ε / 2).HolderConjugate r) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
    (Wt : Vertex d → ℝ) (hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z)
    (hW : ∀ z ∈ U.vertices, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W)
    (hA : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j,
      avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) ^ (1 / r) ≤ A)
    (hM : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j, avg (cube c.1 c.2) (fun x =>
        clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V (envCubeMuMinimizer a U q) -
            envCubeMuMinimizer a V q)) x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 c.1 c.2) (clusterEnergy (openEdges a)
          (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V (envCubeMuMinimizer a U q) -
            envCubeMuMinimizer a V q))) ^ (1 + ε / 2)) :
    envCubeMuRestrictError a U n q ≤
      2 * d * (((lam : ℝ)⁻¹ * restrictQuadConst d n j 1 A CM (1 + ε / 2) W) /
          ((3 : ℝ) ^ n) ^ d) * (envCubeMuDefect a U n q / U.latticeVolume) := by
  have hU : PartitionResolved (openEdges a) U := fun z hz => (hres z hz).le.trans (by omega)
  have h := cubeRestrictError_le_of_good_env hd hP hj1 hjn hn hres (envCubeMuMinimizer a U q)
    (fun V => envCubeMuMinimizer a V q) hpq hCM hA0 Wt hWt hW hA hM
  rw [envCubeMuRestrictError, envCubeMuDefect, if_pos ⟨hP, hU⟩,
    resolvedSubcubesAt_eq_of_lt hjn hn hres]
  exact h

/-- **The quantity of display (5.12) for `ν` on the good event** (Armstrong and Dario,
Lemma 5.5, second term, deterministic part, with conductances). -/
theorem envCubeNuRestrictError_le_of_good (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hn : n ≤ U.scale)
    (hres : ∀ x ∈ U.vertices, (partitionCube (openEdges a) x).scale < j) (ξ : Fin d → ℝ)
    {ε r CM A W : ℝ} (hpq : (1 + ε / 2).HolderConjugate r) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
    (Wt : Vertex d → ℝ) (hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z)
    (hW : ∀ z ∈ U.vertices, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W)
    (hA : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j,
      avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) ^ (1 / r) ≤ A)
    (hM : ∀ V ∈ U.subcubesAt n, ∀ c ∈ midCubeCells V j, avg (cube c.1 c.2) (fun x =>
        clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V (envCubeNuMaximizer a U ξ) -
            envCubeNuMaximizer a V ξ)) x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 c.1 c.2) (clusterEnergy (openEdges a)
          (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V (cubeRestrictExt V (envCubeNuMaximizer a U ξ) -
            envCubeNuMaximizer a V ξ))) ^ (1 + ε / 2)) :
    envCubeNuRestrictError a U n ξ ≤
      2 * d * (((lam : ℝ)⁻¹ * restrictQuadConst d n j 1 A CM (1 + ε / 2) W) /
          ((3 : ℝ) ^ n) ^ d) * (envCubeNuDefect a U n ξ / U.latticeVolume) := by
  have hU : PartitionResolved (openEdges a) U := fun z hz => (hres z hz).le.trans (by omega)
  have hVr : ∀ V ∈ U.subcubesAt n, PartitionResolved (openEdges a) V := fun V hV z hz => by
    rw [TriadicCube.scale_of_mem_subcubesAt hV]
    exact (hres z (TriadicCube.subset_of_mem_subcubesAt hn hV hz)).le.trans hjn.le
  have h := cubeRestrictError_le_of_good_env hd hP hj1 hjn hn hres (envCubeNuMaximizer a U ξ)
    (fun V => envCubeNuMaximizer a V ξ) hpq hCM hA0 Wt hWt hW hA hM
  rw [envCubeNuRestrictError_eq hP hU hVr, envCubeNuDefect,
    resolvedSubcubesAt_eq_of_lt hjn hn hres]
  exact h

end Rigidity.Conductance
