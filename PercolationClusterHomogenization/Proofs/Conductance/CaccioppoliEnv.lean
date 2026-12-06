import PercolationClusterHomogenization.Proofs.Conductance.Form
import PercolationClusterHomogenization.Proofs.Cluster.Caccioppoli

/-!
# The Caccioppoli inequality on clusters with conductances

The weighted version of `caccioppoli_cluster` (`Proofs/Cluster/Caccioppoli.lean`), Lemma 3.5 of
Armstrong and Dario. The conductances are those of an environment `a` with values in
`{0} ∪ [λ, 1]`; harmonicity is for the operator
`envLaplacian a u x = ∑_{y ∼ x open} a({x, y}) (u(y) - u(x))`, the network Laplacian of the open
graph with the conductances `edgeConductance a` (for `λ = 1` and `a` valued in `{0, 1}` it is
`openLaplacian`, `envLaplacian_one`).

The proof of the unit statement goes through `caccioppoli_of_distance`, which takes conductances
in `[λ, 1]` along the edges of the graph; it is repeated with the conductance of the open graph
restricted to `U`. The only change is the factor `λ`: the conclusion is
`∑_{x ∈ V} |∇u 1_{𝐚 ≠ 0}|² ≤ (8d/(λ r²)) ∑_{x ∈ U ∖ int V} u(x)²` (`caccioppoli_env`), the constant
`8d` of the unit statement being divided by `λ`.
-/

open LatticeProb LatticeProb.Network LatticeProb.Percolation Rigidity.Percolation
  Rigidity.Proofs.Cluster
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The operator of the open graph with the conductances of the environment:
`∑_{y ∼ x open} a({x, y}) (u(y) - u(x))` (the sign of `openLaplacian`). -/
noncomputable def envLaplacian (a : Environment d lam) (u : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  ∑ y ∈ (openGraph (openEdges a)).neighborFinset x, edgeConductance a x y * (u y - u x)

/-- The weighted Laplacian is the net Laplacian of the open graph with the edge conductances. -/
theorem envLaplacian_eq_netLaplacian (a : Environment d lam) (u : Vertex d → ℝ) (x : Vertex d) :
    envLaplacian a u x = netLaplacian (openGraph (openEdges a)) (edgeConductance a) u x := rfl

/-- The operator is unchanged by adding a constant. -/
theorem envLaplacian_sub_const (a : Environment d lam) (u : Vertex d → ℝ) (m : ℝ)
    (x : Vertex d) : envLaplacian a (fun y => u y - m) x = envLaplacian a u x := by
  unfold envLaplacian
  exact Finset.sum_congr rfl fun y _ => by ring

/-- With all conductances equal to one the operator is `openLaplacian`. -/
theorem envLaplacian_one (a : Environment d 1) (u : Vertex d → ℝ) (x : Vertex d) :
    envLaplacian a u x = openLaplacian (openEdges a) u x := by
  unfold envLaplacian openLaplacian
  refine Finset.sum_congr rfl fun y hy => ?_
  have h := lam_le_edgeConductance a ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)
  have h1 := (edgeConductance_mem_Icc a x y).2
  have : edgeConductance a x y = 1 := le_antisymm h1 (by simpa using h)
  rw [this, one_mul]

/-- The conductance of the open graph restricted to `U`: that of the environment along its edges,
zero elsewhere. -/
noncomputable def clusterCond (a : Environment d lam) (U : Finset (Vertex d)) :
    Vertex d → Vertex d → ℝ :=
  fun x y => if (clusterGraph (openEdges a) U).Adj x y then edgeConductance a x y else 0

/-- The cluster conductance of a finite set is a conductance on its cluster graph. -/
theorem isCond_clusterCond (a : Environment d lam) (U : Finset (Vertex d)) :
    IsCond (clusterGraph (openEdges a) U) (clusterCond a U) := by
  refine ⟨fun x y => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · by_cases h : (clusterGraph (openEdges a) U).Adj x y
    · simp [clusterCond, h, h.symm, edgeConductance_symm a x y]
    · rw [clusterCond, clusterCond, if_neg h, if_neg fun hc => h hc.symm]
  · rw [clusterCond, if_pos h]
    exact lt_of_lt_of_le lam.2.1 (lam_le_edgeConductance a h.1)
  · rw [clusterCond, if_neg h]

/-- **Caccioppoli inequality on a cluster with conductances** (Armstrong–Dario, Lemma 3.5). Let `U`
be a finite set of lattice points, `V ⊆ U`, and let every point of `U` with an open edge leaving
`U` be at sup-norm distance at least `r > 0` from `V`. If `u` is harmonic for the open edges with
the conductances `a` at every point of `U` all of whose open edges stay in `U`, then
`∑_{x ∈ V} |∇u 1_{𝐚 ≠ 0}|²(x) ≤ (8d/(λ r²)) ∑_{x ∈ U ∖ int V} u(x)²`: the constant of
`caccioppoli_cluster` divided by `λ`. -/
theorem caccioppoli_env (a : Environment d lam) (U V : Finset (Vertex d)) (hVU : V ⊆ U)
    {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x ∈ V, ∀ z ∈ U, (∃ y, (openGraph (openEdges a)).Adj z y ∧ y ∉ U) →
      r ≤ supDist x z)
    (u : Vertex d → ℝ)
    (hu : ∀ x ∈ U, (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U) → envLaplacian a u x = 0) :
    ∑ x ∈ V, clusterGradSq (openEdges a) U u x ≤
      8 * d / (lam * r ^ 2) *
        ∑ x ∈ U.filter (fun x => ¬ (x ∈ V ∧ ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ V)),
          u x ^ 2 := by
  have hlam0 : (0 : ℝ) < lam := lam.2.1
  rcases V.eq_empty_or_nonempty with hV | hV
  · subst hV
    simp only [Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
  set ρ : Vertex d → ℝ := fun x => V.inf' hV fun w => (supDist x w : ℝ) with hρ
  have hρlip : ∀ x y, (clusterGraph (openEdges a) U).Adj x y → |ρ x - ρ y| ≤ 1 := by
    intro x y hadj
    have hxy : ∀ p q : Vertex d, (openGraph (openEdges a)).Adj p q → ρ p ≤ ρ q + 1 := by
      intro p q hpq
      obtain ⟨w, hw, hwb⟩ := Finset.exists_mem_eq_inf' hV fun w => (supDist q w : ℝ)
      have h1 : ρ p ≤ supDist p w := Finset.inf'_le _ hw
      have h2 : (supDist p w : ℝ) ≤ supDist q w + 1 := by
        exact_mod_cast supDist_le_supDist_add_one hpq w
      have h3 : ρ q = supDist q w := hwb
      linarith
    rw [abs_le]
    constructor
    · linarith [hxy y x hadj.1.symm]
    · linarith [hxy x y hadj.1]
  have hρW : ∀ x ∈ V, ρ x = 0 := by
    intro x hx
    refine le_antisymm ?_ ?_
    · have h1 : ρ x ≤ supDist x x := Finset.inf'_le _ hx
      rwa [supDist_self, Nat.cast_zero] at h1
    · exact Finset.le_inf' hV _ fun w _ => Nat.cast_nonneg _
  have hdeg : ∀ x, (clusterGraph (openEdges a) U).degree x ≤ 2 * d := fun x =>
    (SimpleGraph.degree_le_of_le (restrictGraph_le _ _)).trans (openGraph_degree_le _ x)
  have hint : ∀ x ∈ U, ρ x < r → ∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U := by
    intro x hx hρx y hy
    by_contra hyU
    obtain ⟨w, hw, hwx⟩ := Finset.exists_mem_eq_inf' hV fun w => (supDist x w : ℝ)
    have h1 := hdist w hw x hx ⟨y, hy, hyU⟩
    rw [supDist_comm] at h1
    have h2 : ρ x = supDist x w := hwx
    linarith
  have hu' : ∀ x ∈ U, ρ x < r →
      netLaplacian (clusterGraph (openEdges a) U) (clusterCond a U) u x = 0 := by
    intro x hx hρx
    have hall := hint x hx hρx
    have h0 := hu x hx hall
    unfold envLaplacian at h0
    unfold netLaplacian
    rw [clusterGraph_neighborFinset (openEdges a) U hx,
      Finset.filter_true_of_mem fun y hy => hall y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)]
    rw [← h0]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hadj : (clusterGraph (openEdges a) U).Adj x y :=
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).1 hy, hx,
        hall y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)⟩
    rw [clusterCond, if_pos hadj]
  have hlam : ∀ x y, (clusterGraph (openEdges a) U).Adj x y → (lam : ℝ) ≤ clusterCond a U x y := by
    intro x y hadj
    rw [clusterCond, if_pos hadj]
    exact lam_le_edgeConductance a hadj.1
  have hc1 : ∀ x y, clusterCond a U x y ≤ 1 := by
    intro x y
    by_cases h : (clusterGraph (openEdges a) U).Adj x y
    · rw [clusterCond, if_pos h]
      exact (edgeConductance_mem_Icc a x y).2
    · rw [clusterCond, if_neg h]
      norm_num
  have hmain := caccioppoli_of_distance (G := clusterGraph (openEdges a) U) (isCond_clusterCond a U)
    hlam hc1 hr hdeg U V u ρ hρlip hρW hVU hu' (fun x _ _ y hadj => hadj.2.2)
  have hleft : ∑ x ∈ V, clusterGradSq (openEdges a) U u x =
      (1 / 2) * ∑ x ∈ V, ∑ y ∈ (clusterGraph (openEdges a) U).neighborFinset x,
        (u x - u y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [clusterGradSq, clusterGraph_neighborFinset (openEdges a) U (hVU hx)]
  have hd : (0 : ℝ) ≤ 8 * ((2 * d : ℕ) : ℝ) / r ^ 2 := by positivity
  have hmain' : (lam : ℝ) * ∑ x ∈ V, ∑ y ∈ (clusterGraph (openEdges a) U).neighborFinset x,
      (u x - u y) ^ 2 ≤ 8 * ((2 * d : ℕ) : ℝ) / r ^ 2 *
        ∑ x ∈ U.filter (fun x => ¬ (x ∈ V ∧ ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ V)),
          u x ^ 2 := by
    refine hmain.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => sq_nonneg _) hd)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun hlat => hx.2 ⟨hlat.1, fun y hadj =>
      hlat.2 y (openGraph_le (openEdges a) hadj.1)⟩⟩
  rw [hleft]
  push_cast at hmain'
  calc (1 / 2 : ℝ) * ∑ x ∈ V, ∑ y ∈ (clusterGraph (openEdges a) U).neighborFinset x,
        (u x - u y) ^ 2
      = (1 / (2 * lam)) * ((lam : ℝ) * ∑ x ∈ V,
          ∑ y ∈ (clusterGraph (openEdges a) U).neighborFinset x, (u x - u y) ^ 2) := by
        field_simp
    _ ≤ (1 / (2 * lam)) * (8 * (2 * d) / r ^ 2 *
        ∑ x ∈ U.filter (fun x => ¬ (x ∈ V ∧ ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ V)),
          u x ^ 2) := mul_le_mul_of_nonneg_left hmain' (by positivity)
    _ = 8 * d / (lam * r ^ 2) *
        ∑ x ∈ U.filter (fun x => ¬ (x ∈ V ∧ ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ V)),
          u x ^ 2 := by
        field_simp

end Rigidity.Conductance
