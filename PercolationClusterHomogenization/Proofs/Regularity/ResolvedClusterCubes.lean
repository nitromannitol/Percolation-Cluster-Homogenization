import PercolationClusterHomogenization.Proofs.Regularity.GeneralCoarseComparison

/-!
# Geometry of resolved crossing clusters at the origin
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- A small partition cap and density give resolution, inclusion in the infinite
component, and nested crossing clusters at all larger origin scales. -/
theorem origin_cluster_inclusions_of_cap (hd : 0 < d) (hP : PartitionEvent ω)
    (C : OpenComponent ω) (hinf : C.supp.Infinite) {j : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hcube : ClusterCubeDensity C 0 (Real.sqrt d) ((3 : ℝ) ^ j) κ)
    (hcap : ∀ m, j ≤ m → ∀ x ∈ triadicCubeFinset d m 0, (partitionCube ω x).scale + 2 ≤ m) :
    (∀ m, j ≤ m → PartitionResolved ω ⟨m, 0⟩) ∧
    (∀ m, j ≤ m → ∀ x ∈ crossingClusterVertices ω ⟨m, 0⟩, x ∈ C.supp) ∧
    (∀ m, j ≤ m → ∀ x ∈ triadicCubeFinset d m 0, x ∈ C.supp →
      x ∈ crossingClusterVertices ω ⟨m + 1, 0⟩) ∧
    (∀ m n, j ≤ m → m ≤ n → crossingClusterVertices ω ⟨m, 0⟩ ⊆
      crossingClusterVertices ω ⟨n, 0⟩) := by
  have hres (m : ℕ) (hm : j ≤ m) : PartitionResolved ω ⟨m, 0⟩ := by
    intro x hx
    have hs := hcap m hm x (mem_cubeFinset_iff_vertices.2 hx)
    show (partitionCube ω x).scale ≤ m
    omega
  have hsub (m : ℕ) (hm : j ≤ m) : ∀ x ∈ crossingClusterVertices ω ⟨m, 0⟩, x ∈ C.supp := by
    intro x hx
    have h3 : (3 : ℝ) ^ j ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
    obtain ⟨z, hz⟩ := exists_mem_cubeFinset_of_clusterCubeDensity hd C hκ hcube h3
    exact mem_supp_of_mem_crossingClusterVertices hd hP (hres m hm) C hinf
      (mem_cubeFinset_iff_vertices.1 hz) z.2 hx
  have hsucc (m : ℕ) (hm : j ≤ m) : ∀ x ∈ triadicCubeFinset d m 0, x ∈ C.supp →
      x ∈ crossingClusterVertices ω ⟨m + 1, 0⟩ :=
    fun _ hx hxC => mem_crossingClusterVertices_succ hd hP C hinf (hcap m hm) hx hxC
  refine ⟨hres, hsub, hsucc, ?_⟩
  intro m n hjm hmn x hx
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hx
  · have hxm := mem_cubeFinset_of_mem_crossingClusterVertices hx
    have h := hsucc (n - 1) (by omega) x (mem_cubeFinset_mono (by omega) hxm) (hsub m hjm x hx)
    rwa [show n - 1 + 1 = n by omega] at h

/-- The density lower bound on one origin cube transfers to the crossing
cluster in the next cube when the infinite component embeds there. -/
theorem crossingClusterVertices_card_lower_of_origin_density (hd : 0 < d)
    (C : OpenComponent ω) {κ ℓ : ℝ} (hcube : ClusterCubeDensity C 0 (Real.sqrt d) ℓ κ)
    {m : ℕ} (hm : ℓ ≤ 3 ^ m)
    (hinc : ∀ x ∈ triadicCubeFinset d m 0, x ∈ C.supp → x ∈ crossingClusterVertices ω ⟨m + 1, 0⟩) :
    κ * (3 : ℝ) ^ (d * m) ≤ (crossingClusterVertices ω ⟨m + 1, 0⟩).card := by
  have hinside : ∀ y ∈ triadicCube d m 0,
      dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding (0 : Vertex d)) <
        Real.sqrt d * 3 ^ m := by
    intro y hy
    rw [← coe_triadicCubeFinset] at hy
    exact dist_lt_of_mem_cubeFinset_of_le hd le_rfl y hy
  let S := clusterCubePoints C 0 (Real.sqrt d * 3 ^ m) m 0
  have hsize : S.card ≤ (crossingClusterVertices ω ⟨m + 1, 0⟩).card := by
    rw [← Finset.card_image_of_injective S Subtype.val_injective]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hz' : z.val ∈ triadicCubeFinset d m 0 := by
      simp only [S, clusterCubePoints, mem_filter] at hz
      rw [mem_cubeFinset_iff]
      intro i
      simpa using hz.2 i
    exact hinc _ hz' z.2
  have hsizeR : (S.card : ℝ) ≤ (crossingClusterVertices ω ⟨m + 1, 0⟩).card := by
    exact_mod_cast hsize
  exact (hcube m 0 hm hinside).trans hsizeR

end Rigidity.Proofs.Regularity
