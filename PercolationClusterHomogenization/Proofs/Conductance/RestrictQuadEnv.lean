import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefect
import PercolationClusterHomogenization.Proofs.Conductance.MuEnergyDefectUnifEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictDefect

/-!
# The coarsened gradient on a subcube through the Dirichlet form, with conductances

The weighted version of `Proofs/Cluster/GeneralRestrictQuad.lean` and of
`Proofs/Cluster/GeneralRestrictDefect.lean`: the deterministic part of Lemma 5.5 of Armstrong and
Dario for one subcube and summed over the subcubes. For an environment `a` the cube `V` and the
function `w` on its cluster are those of `openEdges a`. The coarsening, the coarse gradient, the
lattice edge pairing, the cells and the Meyers hypothesis `hM` (on `clusterEnergy (openEdges a)`)
do not involve the conductances, so the unit statements are applied at `ω = openEdges a`; the
conductances enter through the Dirichlet form only, by
`λ B(w, w) ≤ B_a(w, w)` (`lam_mul_cubeForm_le_envForm`, `cubeForm_le_inv_lam_mul_envForm`).

The unit bounds, stated with the unit form `B(w, w) = cubeForm`, therefore hold with
`B(w, w)` replaced by `λ⁻¹ B_a(w, w)`: **the only constant change is the factor `λ⁻¹`** in front of
the weighted form (`sum_gradNormIn_coarse_sq_le_envForm`,
`latticeEdgePairing_cubeExtend_sq_le_envForm`, `latticeEdgePairing_innerCubeCells_sq_le_env`), and
`Λ` becomes `λ⁻¹ Λ` in the bound by the weighted energy of the differences
(`sum_latticeEdgePairing_sq_le_envCubeMuDefect`):

`∑_V ⟨∇[w_V]_𝒫, g⟩_V² ≤ 2 λ⁻¹ Λ D^env_n(U, q)`, `w_V = u(·, U, q)|_V - u(·, V, q)`,

with `D^env_n = envCubeMuDefect` and `Λ = restrictQuadConst` the unit constant.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The unit Dirichlet form is at most `λ⁻¹` times the weighted one
(`lam_mul_cubeForm_le_envForm`). -/
theorem cubeForm_le_inv_lam_mul_envForm (a : Environment d lam) (U : TriadicCube d)
    (w : CubeFun (openEdges a) U) :
    cubeForm (openEdges a) U w w ≤
      (lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) U) w w := by
  have hl : (0 : ℝ) < lam := lam.2.1
  rw [← div_eq_inv_mul, le_div_iff₀ hl, mul_comm]
  exact lam_mul_cubeForm_le_envForm a U w

/-- On a resolved cube, a bound `W` of the sizes of the partition cubes on the cluster is
nonnegative. -/
theorem nonneg_of_forall_scale_le {a : Environment d lam} (hd : 0 < d)
    (hP : PartitionEvent (openEdges a)) {V : TriadicCube d}
    (hV : PartitionResolved (openEdges a) V) {W : ℝ}
    (hW : ∀ z ∈ crossingClusterVertices (openEdges a) V,
      (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W) : 0 ≤ W := by
  have hz : partitionAnchor (openEdges a) V.center ∈ crossingClusterVertices (openEdges a) V :=
    mem_crossingClusterVertices.2 (partitionAnchor_mem_crossingCluster_of_resolved hd hP hV
      V.center_mem)
  exact (by positivity : (0 : ℝ) ≤ 3 ^ _).trans (hW _ hz)

/-- **The energy of a coarsened function on a resolved cube**, with conductances: for
`W ≥ size(□_𝒫)` on the cluster of `V`,
`∑_{x ∈ V} |∇[w]_𝒫|²(x) ≤ K² W^{2d-1} λ⁻¹ B_a(w, w)`. -/
theorem sum_gradNormIn_coarse_sq_le_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {V : TriadicCube d}
    (hV : PartitionResolved (openEdges a) V) (w : CubeFun (openEdges a) V) {W : ℝ}
    (hW : ∀ z ∈ crossingClusterVertices (openEdges a) V,
      (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W) :
    ∑ x ∈ V.toIntegerCube.vertices, gradNormIn (nearestNeighborGraph d)
        V.toIntegerCube.vertices (fun x => cubeExtend (openEdges a) V w
          (partitionAnchor (openEdges a) x)) x ^ 2 ≤
      coarseGradConstant d ^ 2 * (W ^ (2 * d - 1) *
        ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) V) w w)) := by
  have hW0 := nonneg_of_forall_scale_le hd hP hV hW
  refine (sum_gradNormIn_coarse_sq_le_cubeForm hd hP hV w hW).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cubeForm_le_inv_lam_mul_envForm a V w) (pow_nonneg hW0 _)) (sq_nonneg _)

/-- **The pairing of the coarsened gradient with a bounded field, by the weighted Dirichlet
form** (Armstrong and Dario, proof of Lemma 5.5, Steps 2 and 3, deterministic part, with
conductances): the unit bound `latticeEdgePairing_cubeExtend_sq_le_cubeForm` with
`B(w, w)` replaced by `λ⁻¹ B_a(w, w)`. -/
theorem latticeEdgePairing_cubeExtend_sq_le_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {V : TriadicCube d}
    (hVr : PartitionResolved (openEdges a) V) {j : ℕ} (hj : j < V.scale)
    (hres : ∀ x ∈ V.vertices, (partitionCube (openEdges a) x).scale < j)
    (w : CubeFun (openEdges a) V) {g : Vertex d → Fin d → ℝ} {G : ℝ}
    (hg : ∀ x i, |g x i| ≤ G) (Wt : Vertex d → ℝ)
    (hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z) {W : ℝ}
    (hW : ∀ z ∈ crossingClusterVertices (openEdges a) V,
      (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W)
    {p q CM A : ℝ} (hpq : p.HolderConjugate q) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
    (I : Finset (ℕ × Vertex d)) {N : ℕ}
    (hcov : ∀ z ∈ partitionBoxCluster (openEdges a) (innerCube V j), ∃ c ∈ I, z ∈ cube c.1 c.2)
    (hV : ∀ c ∈ I, enl 1 c.1 c.2 ⊆ V.toIntegerCube.vertices)
    (hN : ∀ x, (I.filter fun c => x ∈ enl 1 c.1 c.2).card ≤ N)
    (hA : ∀ c ∈ I, avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ q) ^ (1 / q) ≤ A)
    (hM : ∀ c ∈ I, avg (cube c.1 c.2) (fun x =>
        clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V w) x ^ p) ≤
      CM * avg (enl 1 c.1 c.2)
        (clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V w)) ^ p) :
    latticeEdgePairing V.toIntegerCube.vertices g
        (fun x => cubeExtend (openEdges a) V w (partitionAnchor (openEdges a) x)) ^ 2 ≤
      (4 * d * G ^ 2 * ((3 : ℝ) ^ V.scale) ^ d *
          (coarseGradConstant d ^ 2 * (A * (CM ^ (1 / p) * (N : ℝ)))) +
        16 * d ^ 2 * G ^ 2 * ((3 : ℝ) ^ V.scale) ^ (d - 1) * 3 ^ j *
          (coarseGradConstant d ^ 2 * W ^ (2 * d - 1))) *
        ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) V) w w) := by
  have h := latticeEdgePairing_cubeExtend_sq_le_cubeForm hd hP hVr hj hres w hg Wt hWt hW hpq
    hCM hA0 I hcov hV hN hA hM
  have hW0 := nonneg_of_forall_scale_le hd hP hVr hW
  refine h.trans (mul_le_mul_of_nonneg_left (cubeForm_le_inv_lam_mul_envForm a V w) ?_)
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg 0 ⟨0, hd⟩)
  have hCM' : 0 ≤ CM ^ (1 / p) := Real.rpow_nonneg hCM _
  positivity

/-- **The pairing with the cells of the inner cube**, with conductances: the bound
`latticeEdgePairing_cubeExtend_sq_le_envForm` with the cells of scale `j` of the inner cube,
whose triples lie in `V` and overlap at most `3^d` times. -/
theorem latticeEdgePairing_innerCubeCells_sq_le_env (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {V : TriadicCube d}
    (hVr : PartitionResolved (openEdges a) V) {j : ℕ} (hj : j < V.scale)
    (hres : ∀ x ∈ V.vertices, (partitionCube (openEdges a) x).scale < j)
    (w : CubeFun (openEdges a) V) {g : Vertex d → Fin d → ℝ} {G : ℝ}
    (hg : ∀ x i, |g x i| ≤ G) (Wt : Vertex d → ℝ)
    (hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z) {W : ℝ}
    (hW : ∀ z ∈ crossingClusterVertices (openEdges a) V,
      (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W)
    {p q CM A : ℝ} (hpq : p.HolderConjugate q) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
    (hA : ∀ c ∈ innerCubeCells V j,
      avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ q) ^ (1 / q) ≤ A)
    (hM : ∀ c ∈ innerCubeCells V j, avg (cube c.1 c.2) (fun x =>
        clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V w) x ^ p) ≤
      CM * avg (enl 1 c.1 c.2)
        (clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
          (cubeExtend (openEdges a) V w)) ^ p) :
    latticeEdgePairing V.toIntegerCube.vertices g
        (fun x => cubeExtend (openEdges a) V w (partitionAnchor (openEdges a) x)) ^ 2 ≤
      (4 * d * G ^ 2 * ((3 : ℝ) ^ V.scale) ^ d *
          (coarseGradConstant d ^ 2 * (A * (CM ^ (1 / p) * ((3 ^ d : ℕ) : ℝ)))) +
        16 * d ^ 2 * G ^ 2 * ((3 : ℝ) ^ V.scale) ^ (d - 1) * 3 ^ j *
          (coarseGradConstant d ^ 2 * W ^ (2 * d - 1))) *
        ((lam : ℝ)⁻¹ * envForm a (crossingClusterVertices (openEdges a) V) w w) :=
  latticeEdgePairing_cubeExtend_sq_le_envForm hd hP hVr hj hres w hg Wt hWt hW hpq hCM hA0
    (innerCubeCells V j) (fun _ hz => innerCubeCells_cover V j (mem_partitionBoxCluster.1 hz).1)
    (fun _ hc => innerCubeCells_enl_subset hj hc) (fun x => card_innerCubeCells_filter_le V j x)
    hA hM

/-- **The coarsened gradients of the differences of the minimizers, by the weighted energy
defect** (Armstrong and Dario, Lemma 5.5, deterministic part, with conductances): the unit bound
`sum_latticeEdgePairing_sq_le_cubeMuDefect` with `Λ` replaced by `λ⁻¹ Λ` and the unit defect by
`envCubeMuDefect`. -/
theorem sum_latticeEdgePairing_sq_le_envCubeMuDefect (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) {n j : ℕ} (hj : j < n) (q : Fin d → ℝ)
    {g : Vertex d → Fin d → ℝ} {G : ℝ} (hg : ∀ x i, |g x i| ≤ G) (Wt : Vertex d → ℝ)
    (hWt : ∀ z, (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ Wt z) {W : ℝ}
    {p r CM A : ℝ} (hpr : p.HolderConjugate r) (hCM : 0 ≤ CM) (hA0 : 0 ≤ A)
    (hV : ∀ V ∈ U.resolvedSubcubesAt (openEdges a) n,
      (∀ x ∈ V.vertices, (partitionCube (openEdges a) x).scale < j) ∧
      (∀ z ∈ crossingClusterVertices (openEdges a) V,
        (3 : ℝ) ^ (partitionCube (openEdges a) z).scale ≤ W) ∧
      (∀ c ∈ innerCubeCells V j,
        avg (cube c.1 c.2) (fun x => (Wt x ^ (2 * d - 1)) ^ r) ^ (1 / r) ≤ A) ∧
      (∀ c ∈ innerCubeCells V j, avg (cube c.1 c.2) (fun x =>
          clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
            (cubeExtend (openEdges a) V (cubeRestrictExt V (envCubeMuMinimizer a U q) -
              envCubeMuMinimizer a V q)) x ^ p) ≤
        CM * avg (enl 1 c.1 c.2)
          (clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V)
            (cubeExtend (openEdges a) V (cubeRestrictExt V (envCubeMuMinimizer a U q) -
              envCubeMuMinimizer a V q))) ^ p)) :
    ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
        latticeEdgePairing V.toIntegerCube.vertices g (fun x => cubeExtend (openEdges a) V
          (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
            (partitionAnchor (openEdges a) x)) ^ 2 ≤
      2 * (((lam : ℝ)⁻¹ * restrictQuadConst d n j G A CM p W) * envCubeMuDefect a U n q) := by
  set Λ := restrictQuadConst d n j G A CM p W with hΛ
  have hterm : ∀ V ∈ U.resolvedSubcubesAt (openEdges a) n,
      latticeEdgePairing V.toIntegerCube.vertices g (fun x => cubeExtend (openEdges a) V
          (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
            (partitionAnchor (openEdges a) x)) ^ 2 ≤
        2 * (((lam : ℝ)⁻¹ * Λ) * (envForm a (crossingClusterVertices (openEdges a) V)
          (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
          (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q) / 2)) := by
    intro V hVf
    have hVr : PartitionResolved (openEdges a) V := (mem_resolvedSubcubesAt.1 hVf).2
    have hVs : V.scale = n :=
      TriadicCube.scale_of_mem_subcubesAt (mem_resolvedSubcubesAt.1 hVf).1
    obtain ⟨hres, hW, hA, hM⟩ := hV V hVf
    have h := latticeEdgePairing_innerCubeCells_sq_le_env hd hP hVr (by omega : j < V.scale) hres
      (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q) hg Wt hWt hW
      hpr hCM hA0 hA hM
    rw [hVs] at h
    refine h.trans (le_of_eq ?_)
    rw [hΛ, restrictQuadConst]
    ring
  have hdef : envCubeMuDefect a U n q = ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
      envForm a (crossingClusterVertices (openEdges a) V)
        (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
        (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q) / 2 := by
    rw [envCubeMuDefect, if_pos ⟨hP, hU⟩]
  calc ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
        latticeEdgePairing V.toIntegerCube.vertices g (fun x => cubeExtend (openEdges a) V
          (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
            (partitionAnchor (openEdges a) x)) ^ 2
      ≤ ∑ V ∈ U.resolvedSubcubesAt (openEdges a) n,
          2 * (((lam : ℝ)⁻¹ * Λ) * (envForm a (crossingClusterVertices (openEdges a) V)
            (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q)
            (cubeRestrictExt V (envCubeMuMinimizer a U q) - envCubeMuMinimizer a V q) / 2)) :=
        Finset.sum_le_sum hterm
    _ = 2 * (((lam : ℝ)⁻¹ * Λ) * envCubeMuDefect a U n q) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hdef]

end Rigidity.Conductance
