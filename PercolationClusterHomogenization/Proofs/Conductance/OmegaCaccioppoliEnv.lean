import PercolationClusterHomogenization.Proofs.Conductance.CaccioppoliEnv
import PercolationClusterHomogenization.Proofs.Conductance.RestrictErrorGoodEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Cluster.GeneralOmegaCaccioppoli

/-!
# The Caccioppoli inequality from `□_{n+1}` to `□_n` with conductances

The weighted version of `Proofs/Cluster/GeneralOmegaCaccioppoli.lean`, second inequality of display
(5.39) of Armstrong and Dario. The geometric statements of the unit file (`interiorCluster`,
`caccioppoli_dist_general`, `isLatticeInterior_of_mem_central`) do not involve the conductances and
are reused as they are with `ω = openEdges a`. The two weighted inputs are `caccioppoli_env`
(constant `8d/(λ r²)` instead of `8d/r²`) and the comparison `B_a(w, w) ≤ B(w, w)` of the weighted
energy with the unit one (the conductances are at most one, `envForm_le_cubeForm`).

For a resolved cube `□_n`, `n ≥ 1`, a function `w ∈ A_*(□_{n+1})` and any constant `c`,

`B_a(w|_{□_n}, w|_{□_n}) ≤ 8d (λ (3ⁿ - 1)²)⁻¹ ∑_{x ∈ C_*(□_{n+1})} (w(x) - c)²`

(`envForm_restrict_le_caccioppoli`): the constant of the unit statement is divided by `λ`.
-/

open LatticeProb LatticeProb.Network LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted energy is at most the unit one: the conductances are at most one. -/
theorem envForm_le_cubeForm (a : Environment d lam) (U : TriadicCube d)
    (w : CubeFun (openEdges a) U) :
    envForm a (crossingClusterVertices (openEdges a) U) w w ≤
      cubeForm (openEdges a) U w w := by
  rw [cubeForm_apply, envForm_apply]
  have hpt : ∀ x y : ↥(crossingClusterVertices (openEdges a) U),
      (w x - w y) * edgeConductance a x.1 y.1 * (w x - w y) ≤
        cubeFormTerm (openEdges a) w w x y := by
    intro x y
    unfold cubeFormTerm
    split_ifs with hadj
    · have hc := (edgeConductance_mem_Icc a x.1 y.1).2
      nlinarith [mul_nonneg (sq_nonneg (w x - w y)) (sub_nonneg.2 hc)]
    · have h0 : edgeConductance a x.1 y.1 = 0 := by
        rw [edgeConductance_eq_ite_openGraph a x.1 y.1, if_neg hadj]
      rw [h0]
      simp
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt x y
  linarith

/-- Harmonicity at the interior vertices, in the form of the Caccioppoli inequality with
conductances. -/
theorem caccioppoli_harm_env {a : Environment d lam} {U : TriadicCube d}
    {w : CubeFun (openEdges a) U} (hw : w ∈ envCubeHarmonic a U) (c : ℝ) :
    ∀ x ∈ interiorCluster (openEdges a) U,
      (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ interiorCluster (openEdges a) U) →
      envLaplacian a (fun y => cubeExtend (openEdges a) U w y - c) x = 0 := by
  intro x hx _
  obtain ⟨hxC, hxint⟩ := Finset.mem_filter.1 hx
  rw [envLaplacian_sub_const]
  refine envLaplacian_cubeExtend_eq_zero hw hxC hxint fun y hy => ?_
  exact mem_crossingClusterVertices.2 (mem_crossingCluster_of_adj
    (mem_crossingClusterVertices.1 hxC) (hxint y (openGraph_le _ hy)) hy)

/-- **The Caccioppoli inequality from `□_{n+1}` to `□_n` with conductances** (Armstrong and Dario,
Lemma 3.5, as in display (5.39), every dimension): the constant `8d/(3ⁿ - 1)²` of the unit
statement is divided by `λ`. -/
theorem envForm_restrict_le_caccioppoli (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {n : ℕ} (hn : 1 ≤ n)
    (hV : PartitionResolved (openEdges a) ⟨n, 0⟩) {w : CubeFun (openEdges a) ⟨n + 1, 0⟩}
    (hw : w ∈ envCubeHarmonic a ⟨n + 1, 0⟩) (c : ℝ) :
    envForm a (crossingClusterVertices (openEdges a) ⟨n, 0⟩)
        (cubeRestrictExt ⟨n, 0⟩ w) (cubeRestrictExt ⟨n, 0⟩ w) ≤
      8 * d / (lam * ((3 : ℝ) ^ n - 1) ^ 2) *
        ∑ x ∈ crossingClusterVertices (openEdges a) ⟨n + 1, 0⟩,
          (cubeExtend (openEdges a) ⟨n + 1, 0⟩ w x - c) ^ 2 := by
  have hVU : (⟨n, 0⟩ : TriadicCube d).vertices ⊆ (⟨n + 1, 0⟩ : TriadicCube d).vertices := by
    intro x hx
    rw [mem_vertices_originCube_iff] at hx ⊢
    intro i
    have h1 := hx i
    have h2 : (3 : ℤ) ^ n ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    linarith
  have hV'U' : crossingClusterVertices (openEdges a) ⟨n, 0⟩ ⊆
      interiorCluster (openEdges a) ⟨n + 1, 0⟩ := fun x hx =>
    Finset.mem_filter.2 ⟨crossingClusterVertices_subset_of_resolved hd hP hV hVU (Nat.le_succ n) hx,
      isLatticeInterior_of_mem_central
        ((TriadicCube.mem_toIntegerCube_vertices _ x).1 (Finset.filter_subset _ _ hx))⟩
  have h3n : (1 : ℝ) < 3 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hr : (0 : ℝ) < 3 ^ n - 1 := by linarith
  have hcac := caccioppoli_env a _ _ hV'U' hr caccioppoli_dist_general
    (fun y => cubeExtend (openEdges a) ⟨n + 1, 0⟩ w y - c) (caccioppoli_harm_env hw c)
  have hlam : (0 : ℝ) < lam := lam.2.1
  have hR : ∑ x ∈ (interiorCluster (openEdges a) ⟨n + 1, 0⟩).filter
        (fun x => ¬ (x ∈ crossingClusterVertices (openEdges a) ⟨n, 0⟩ ∧
          ∀ y, (nearestNeighborGraph d).Adj x y →
            y ∈ crossingClusterVertices (openEdges a) ⟨n, 0⟩)),
        (cubeExtend (openEdges a) (⟨n + 1, 0⟩ : TriadicCube d) w x - c) ^ 2 ≤
      ∑ x ∈ crossingClusterVertices (openEdges a) ⟨n + 1, 0⟩,
        (cubeExtend (openEdges a) (⟨n + 1, 0⟩ : TriadicCube d) w x - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _)) fun x _ _ => sq_nonneg _
  exact (envForm_le_cubeForm a _ _).trans
    ((cubeForm_restrict_le_sum_clusterGradSq hV'U' w c).trans
      (hcac.trans (mul_le_mul_of_nonneg_left hR (by positivity))))

end Rigidity.Conductance
