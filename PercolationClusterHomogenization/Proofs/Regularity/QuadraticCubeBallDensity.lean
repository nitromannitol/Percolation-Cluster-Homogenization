import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroInput

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- A quadratic locality bound gives fixed-multiple locality after enlarging the
minimum cube side to that multiple. -/
theorem clusterCubeDensity_of_quadratic_locality (C : OpenComponent ω) (z : Vertex d)
    {Λ M κ : ℝ}
    (h : ∀ (m : ℕ) (j : Vertex d), M ≤ (3 : ℝ) ^ m →
      (∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
        (latticeEuclideanEmbedding z) < ((3 : ℝ) ^ m) ^ 2) →
      κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C z (((3 : ℝ) ^ m) ^ 2) m j).card) :
    ClusterCubeDensity C z Λ (max M Λ) κ := by
  intro m j hm hcube
  have h₃ : 0 ≤ (3 : ℝ) ^ m := by positivity
  have hΛ := (le_max_right M Λ).trans hm
  have hR : Λ * (3 : ℝ) ^ m ≤ ((3 : ℝ) ^ m) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hΛ h₃
  have hcube' (y : Vertex d) (hy : y ∈ triadicCube d m j) :
      dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding z) < ((3 : ℝ) ^ m) ^ 2 :=
    (hcube y hy).trans_le hR
  have hs : clusterCubePoints C z (Λ * (3 : ℝ) ^ m) m j =
      clusterCubePoints C z (((3 : ℝ) ^ m) ^ 2) m j := by
    ext x
    simp only [clusterCubePoints, Finset.mem_filter, mem_componentEuclideanBall]
    exact ⟨fun hx => ⟨hcube' x.val hx.2, hx.2⟩, fun hx => ⟨hcube x.val hx.2, hx.2⟩⟩
  rw [hs]
  exact h m j ((le_max_left M Λ).trans hm) hcube'

end Rigidity.Proofs.Regularity
