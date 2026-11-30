import PercolationClusterHomogenization.Proofs.Regularity.LatticeHarmonicExcessTwo
import PercolationClusterHomogenization.Proofs.Regularity.GeneralOrderZeroInput
import PercolationClusterHomogenization.Proofs.Regularity.PlanarCorrectorConstruction
import PercolationClusterHomogenization.Proofs.Lattice.Divergence
import LatticeProb.Prob.Percolation.LatticeUniqueCluster

/-!
# Harmonicity on the fully open lattice

The unique infinite component of the fully open configuration is the lattice component. A function
harmonic on a component ball is lattice harmonic on its concentric half ball. The full lattice also
satisfies the cube and ball density bounds used in polynomial comparison.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

variable {d : ℕ} [NeZero d]

/-- The unique infinite component of the fully open configuration is the lattice component. -/
theorem uniqueInfiniteComponent_allOpen_eq_latticeComponent
    (h : HasUniqueInfiniteOpenComponent (allOpen d)) :
    uniqueInfiniteComponent h = latticeComponent d := by
  symm
  apply (eq_uniqueInfiniteComponent_iff h _).2
  exact allOpen_mem_infiniteComponentEvent 0

/-- The component Laplacian of a function on the full lattice is the lattice Laplacian of
its extension. -/
theorem componentLaplacian_latticeComponent_eq_latticeLaplacian
    (u : latticeComponent d → ℝ) (x : Vertex d) :
    componentLaplacian (latticeComponent d) u ⟨x, mem_latticeComponent_supp x⟩ =
      latticeLaplacian (latticeExt u) x := by
  classical
  have hext : Rigidity.Section3.extend (latticeComponent d) u = latticeExt u := by
    funext y
    simp only [Rigidity.Section3.extend, dif_pos (mem_latticeComponent_supp y), latticeExt]
  rw [Rigidity.Proofs.S3.componentLaplacian_eq_sum_lattice, ← netLaplacian_lattice,
    Network.netLaplacian_unitCond, Graph.laplacian, hext]
  apply Finset.sum_congr rfl
  intro y hy
  have hy' : (openGraph (allOpen d)).Adj x y := by
    rw [openGraph_allOpen]
    exact ((lattice d).mem_neighborFinset x y).mp hy
  rw [if_pos hy']

/-- Component harmonicity on `B_R` gives lattice harmonicity on the concentric half ball. -/
theorem IsHarmonicInBall.mem_latticeHarmonicClass {R : ℝ} (hR : 2 ≤ R)
    {u : latticeComponent d → ℝ} (hu : IsHarmonicInBall (latticeComponent d) R u) :
    u ∈ latticeHarmonicClass 0 (R / 2) := by
  refine ⟨latticeExt u, fun x => ?_, fun x hx => ?_⟩
  · simp [latticeExt]
  · let z : latticeComponent d := ⟨x, mem_latticeComponent_supp x⟩
    have hz : z ∈ componentEuclideanBall (latticeComponent d) 0 R := by
      apply (mem_componentEuclideanBall _ _ _ _).2
      change dist (latticeEuclideanEmbedding x) (latticeEuclideanEmbedding 0) < R
      linarith
    have hn (y : latticeComponent d) (hy : (componentGraph (latticeComponent d)).Adj z y) :
        y ∈ componentEuclideanBall (latticeComponent d) 0 R := by
      apply (mem_componentEuclideanBall _ _ _ _).2
      have ha : (nearestNeighborGraph d).Adj x y.val := openGraph_le (allOpen d) hy
      have he := dist_le_one_of_lattice_adj_general ha
      have ht := dist_triangle (latticeEuclideanEmbedding y.val) (latticeEuclideanEmbedding x)
        (latticeEuclideanEmbedding (0 : Vertex d))
      linarith
    have h := hu z hz hn
    rw [componentLaplacian_latticeComponent_eq_latticeLaplacian] at h
    exact h

/-- A fully open lattice cube contained in the quadratic locality ball has full density. -/
theorem latticeComponent_clusterCubePoints_card_ge (m : ℕ) (j : Vertex d)
    (hin : ∀ y ∈ triadicCube d m j, dist (latticeEuclideanEmbedding y)
      (latticeEuclideanEmbedding 0) < ((3 : ℝ) ^ m) ^ 2) :
    (3 : ℝ) ^ (d * m) ≤
      (clusterCubePoints (latticeComponent d) 0 (((3 : ℝ) ^ m) ^ 2) m j).card := by
  have h := clusterCubeDensity_latticeComponent (d := d) 0 ((3 : ℝ) ^ m) 1 m j
    (one_le_pow₀ (by norm_num)) (by simpa only [pow_two] using hin)
  simpa only [one_mul, pow_two] using h

/-- The cardinality of a sufficiently large fully open lattice ball has a deterministic
positive density lower bound. -/
theorem latticeComponent_ball_card_ge {R : ℝ}
    (hR : 6 * Real.sqrt d + 6 ≤ R) :
    (2 / (6 * Real.sqrt d + 6)) ^ d * R ^ d ≤
      (componentEuclideanBall (latticeComponent d) 0 R).card := by
  have h := card_ball_ge_of_clusterCubeDensity_pow (latticeComponent d)
    (ℓ := 1) (κ := 1) (by norm_num)
    (clusterCubeDensity_latticeComponent 0 (3 * Real.sqrt d + 3) 1)
    (by simpa using hR)
  simpa only [one_mul] using h

end Rigidity.Proofs.Regularity
