import PercolationClusterHomogenization.Proofs.Conductance.MeyersClusterEnv
import PercolationClusterHomogenization.Proofs.Cluster.MeyersUniform

/-!
# The Meyers estimate with conductances, the moment exponent chosen first

The weighted versions of `meyers_cluster_of_local_uniform` and `partition_meyers_uniform`
(`Proofs/Cluster/MeyersUniform.lean`): the exponents `ε` and `t` are chosen before the bound `K`
of the moment of the cell sizes, and only the final constant `C` depends on `K`, exactly as in the
unit statements. The open edges are those of an environment `a` with conductances in
`{0} ∪ [λ, 1]` and `u` is harmonic for `envLaplacian a`.

The statements `meyers_triadic_uniform` (the Gehring part, where `t = (2+ε)(1+ε)(d+1)/ε`) and
`exists_partitionBox_meyers_cube` (the cluster of the triple `3□'` with its Sobolev weight) do not
involve the conductances and are used as they are. The conductances enter only through the
constant of the reverse Hölder inequality, `A₀ = max 1 (8d C_S C_G^{2/((d+2) 2_*)} 3^{d+2} / λ)`
(`reverse_holder_clusterEnergy_env`): the exponents `ε`, `t` depend on `(d, λ, C_S, C_G)`, not
on `K`, and the constant `C` on `(d, λ, C_S, C_G, K)`, as in the unit statements without `λ`.
-/

namespace Rigidity.Conductance

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The Meyers estimate on a cluster with a weight for each cube, with `ε` and `t` chosen before
the moment bound** (Armstrong–Dario, Proposition 3.8, deterministic part). As
`meyers_cluster_env`, with `ε` and `t` independent of `K`. -/
theorem meyers_cluster_env_uniform (hd : 1 ≤ d) {CS CG : ℝ} (hCS : 0 ≤ CS)
    (hCG : 0 ≤ CG) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℝ, 0 < t ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (n : ℕ) (x₀ : Vertex d) (U₀ : Finset (Vertex d))
        (u : Vertex d → ℝ) (s : Vertex d → ℕ),
        (∀ x ∈ U₀, x ∈ enl 1 n x₀ → (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U₀) →
          envLaplacian a u x = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          ∃ (U' : Finset (Vertex d)) (size : Vertex d → ℝ), (∀ x, 0 ≤ size x) ∧
            U' ⊆ enl 1 k y ∧ U' ⊆ U₀ ∧
            (∀ z ∈ U', ∀ w, (openGraph (openEdges a)).Adj z w → w ∈ enl 1 k y → w ∈ U') ∧
            (∀ x ∈ U₀, x ∈ cube k y → x ∈ U') ∧ ClusterSobolevTwo (openEdges a) U' size CS ∧
            ∑ x ∈ U', size x ^ (2 * (d : ℝ) * (d + 2)) ≤ CG * (3 : ℝ) ^ ((k + 1) * d)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ t ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2) := by
  set A₀ : ℝ := max 1 (8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) /
    (lam : ℝ) * (3 : ℝ) ^ (d + 2)) with hA₀
  obtain ⟨ε, hε, t, ht, hM⟩ := meyers_triadic_uniform (d := d) hd (le_max_left 1 _) (A₀ := A₀)
  refine ⟨ε, hε, t, ht, fun K hK => ?_⟩
  obtain ⟨C, hC, hMK⟩ := hM K hK
  refine ⟨C, hC, ?_⟩
  intro a n x₀ U₀ u s hu hcell hnb hΩ hcubes hmom
  refine hMK n x₀ (clusterEnergy (openEdges a) U₀ u) s (clusterEnergy_nonneg (openEdges a) U₀ u)
      hcell hnb hΩ ?_ hmom
  intro k y hk hsub
  obtain ⟨U', size, hsize, h1, h2, h3, h4, h5, h6⟩ := hcubes k y hk hsub
  have hrh := reverse_holder_clusterEnergy_env a (by omega) U₀ u k y
    (fun x hx hxe hall => hu x hx (hsub hxe) hall) U' h1 h2 h3 h4 size hsize hCS hCG h5 h6
  refine hrh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ?_ _))
  exact div_nonneg (Finset.sum_nonneg fun x _ =>
    Real.rpow_nonneg (clusterEnergy_nonneg (openEdges a) U₀ u x) _) (Nat.cast_nonneg _)

/-- **The Meyers estimate on the crossing clusters of the partition into good cubes, with `ε` and
`t` chosen before the moment bound** (Armstrong–Dario, Proposition 3.8, deterministic part, in
every dimension `d ≥ 2`). As `partition_meyers_env`, with `ε` and `t` independent of `K`. -/
theorem partition_meyers_env_uniform (hd : 2 ≤ d) {CG : ℝ} (hCG : 0 ≤ CG) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℝ, 0 < t ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (_ : PartitionEvent (openEdges a)) (V : TriadicCube d)
        (_ : PartitionResolved (openEdges a) V) (n : ℕ) (x₀ : Vertex d) (u : Vertex d → ℝ)
        (s : Vertex d → ℕ),
        (↑(enl 1 n x₀) : Set (Vertex d)) ⊆ V.vertices →
        (∀ x ∈ crossingClusterVertices (openEdges a) V, x ∈ enl 1 n x₀ →
          (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ crossingClusterVertices (openEdges a) V) →
            envLaplacian a u x = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (∀ z ∈ enl 1 k y, (partitionCube (openEdges a) z).scale + 1 ≤ k) ∧
            ∑ z ∈ enl 1 k y, partitionReach (openEdges a) z ^ (2 * d * (d + 2)) ≤
              ENNReal.ofReal CG * 3 ^ ((k + 1) * d)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ t ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x =>
            clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V) u x ^ (1 + ε /
                2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a)
              V) u) ^ (1 + ε / 2) := by
  obtain ⟨CS, hCS, hcube⟩ := exists_partitionBox_meyers_cube hd
  obtain ⟨ε, hε, t, ht, hM⟩ := meyers_cluster_env_uniform (d := d) (by omega) hCS hCG
  refine ⟨ε, hε, t, ht, fun K hK => ?_⟩
  obtain ⟨C, hC, hMK⟩ := hM K hK
  refine ⟨C, hC, ?_⟩
  intro a hP V hV n x₀ u s hVsub hu hcell hnb hΩ hcubes hmom
  refine hMK a n x₀ (crossingClusterVertices (openEdges a) V) u s hu hcell hnb hΩ
    (fun k y hk hsub => ?_) hmom
  obtain ⟨hres, hreach⟩ := hcubes k y hk hsub
  exact hcube hCG (openEdges a) hP V hV k y
    (fun x hx => hVsub (Finset.mem_coe.2 (hsub (Finset.mem_coe.1 hx)))) hres hreach

end Rigidity.Conductance
