import PercolationClusterHomogenization.Proofs.Regularity.GeneralAffineFromNu
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDist
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationCubes
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPropSixOne

/-!
# Restriction of cluster-cube harmonic functions to a ball

On a sufficiently well-resolved centered cube, the infinite cluster in the central ball lies
in the crossing cluster. A cube-harmonic function therefore restricts to a ball-harmonic
function. A density bound compares the counting-normalized ball norm with the volume-normalized
crossing-cluster cube norm.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- Points of the central ball belong to the crossing cluster and to the lattice interior
of the larger cube. -/
theorem componentBall_mem_crossingCluster_and_interior (hd : 0 < d) (hP : PartitionEvent ω)
    (C : OpenComponent ω) (hinf : C.supp.Infinite) {j : ℕ}
    (hsc : ∀ x ∈ triadicCubeFinset d (j + 3) 0, (partitionCube ω x).scale ≤ j)
    {r : ℝ} (hr : r ≤ (3 : ℝ) ^ j) (x : C) (hx : x ∈ componentEuclideanBall C 0 r) :
    x.val ∈ crossingClusterVertices ω ⟨j + 3, 0⟩ ∧
      (⟨j + 3, 0⟩ : TriadicCube d).IsLatticeInterior x.val := by
  have hdist := (mem_componentEuclideanBall C 0 r x).1 hx
  have h3 : (0 : ℝ) < 3 ^ j := by positivity
  have hcoord (i : Fin d) : |(x.val i : ℝ)| < (3 : ℝ) ^ j := by
    have h := abs_sub_le_dist_latticeEuclideanEmbedding x.val 0 i
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h
    exact h.trans_lt (hdist.trans_le hr)
  constructor
  · apply mem_crossingClusterVertices_inner_cube hd hP C hinf hsc x.property
    intro i
    have hreal : ((2 * |x.val i| : ℤ) : ℝ) < ((17 * 3 ^ j : ℤ) : ℝ) := by
      push_cast
      nlinarith [hcoord i]
    exact_mod_cast hreal
  · apply TriadicCube.isLatticeInterior_of_mem_cubeInterior
    apply mem_cubeInterior_of_mem_cubeFinset
    apply mem_cubeFinset_of_dist_lt
    have hpow : (3 : ℝ) ^ (j + 2) = 9 * (3 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    rw [hpow]
    nlinarith [hdist]

/-- A cube-harmonic function, extended by zero and restricted to the infinite component,
is harmonic on the central ball. -/
theorem cubeExtend_isHarmonicInBall (hd : 0 < d) (hP : PartitionEvent ω)
    (C : OpenComponent ω) (hinf : C.supp.Infinite) {j : ℕ}
    (hsc : ∀ x ∈ triadicCubeFinset d (j + 3) 0, (partitionCube ω x).scale ≤ j)
    {r : ℝ} (hr : r ≤ (3 : ℝ) ^ j) {v : CubeFun ω ⟨j + 3, 0⟩}
    (hv : v ∈ cubeHarmonic ω ⟨j + 3, 0⟩) :
    IsHarmonicInBall C r (fun x => cubeExtend ω ⟨j + 3, 0⟩ v x.val) := by
  have h := GeneralDim.harmonicOnBall_of_cubeHarmonic C hv 0
    (componentBall_mem_crossingCluster_and_interior hd hP C hinf hsc hr)
  intro x hx hy
  simpa only [sub_zero] using h x hx hy

/-- A density lower bound converts the cube-volume normalization to the ball's actual
cardinality normalization. -/
theorem componentBallL2_le_clusterCubeL2_of_subset (C : OpenComponent ω)
    {j : ℕ} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hin : ∀ x : C, x ∈ componentEuclideanBall C 0 r →
      x.val ∈ crossingClusterVertices ω ⟨j, 0⟩)
    (hcard : κ * r ^ d ≤ ((componentEuclideanBall C 0 r).card : ℝ))
    (g : Vertex d → ℝ) :
    componentBallL2 C 0 r (fun x => g x.val) ≤
      Real.sqrt (((3 : ℝ) ^ j / r) ^ d / κ) * clusterCubeL2 ω j g := by
  classical
  have hden : 0 < κ * r ^ d := mul_pos hκ (pow_pos hr d)
  have hN : 0 < ((componentEuclideanBall C 0 r).card : ℝ) := hden.trans_le hcard
  have hsum : ∑ x ∈ componentEuclideanBall C 0 r, g x.val ^ 2 ≤
      ∑ y ∈ crossingClusterVertices ω ⟨j, 0⟩, g y ^ 2 := by
    have he : ∑ x ∈ componentEuclideanBall C 0 r, g x.val ^ 2 =
        ∑ y ∈ (componentEuclideanBall C 0 r).image Subtype.val, g y ^ 2 := by
      rw [Finset.sum_image fun _ _ _ _ h => Subtype.val_injective h]
    rw [he]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hin x hx
  unfold componentBallL2 clusterCubeL2
  rw [← Real.sqrt_mul (by positivity : 0 ≤ ((3 : ℝ) ^ j / r) ^ d / κ)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ (∑ y ∈ crossingClusterVertices ω ⟨j, 0⟩, g y ^ 2) /
        ((componentEuclideanBall C 0 r).card : ℝ) :=
      div_le_div_of_nonneg_right hsum hN.le
    _ ≤ (∑ y ∈ crossingClusterVertices ω ⟨j, 0⟩, g y ^ 2) / (κ * r ^ d) :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hden hcard
    _ = _ := by
      have hpow : (3 : ℝ) ^ j ≠ 0 := by positivity
      rw [div_pow]
      field_simp [hr.ne', hκ.ne', hpow]

/-- The normalized error of the restricted cube function on the central ball is controlled by
its crossing-cluster cube error. -/
theorem componentBallL2_cubeExtend_sub_le (hd : 0 < d) (hP : PartitionEvent ω)
    (C : OpenComponent ω) (hinf : C.supp.Infinite) {j : ℕ}
    (hsc : ∀ x ∈ triadicCubeFinset d (j + 3) 0, (partitionCube ω x).scale ≤ j)
    {r κ : ℝ} (hr : 0 < r) (hrj : r ≤ (3 : ℝ) ^ j) (hκ : 0 < κ)
    (hcard : κ * r ^ d ≤ ((componentEuclideanBall C 0 r).card : ℝ))
    (v : CubeFun ω ⟨j + 3, 0⟩) (f : Vertex d → ℝ) :
    componentBallL2 C 0 r (fun x => cubeExtend ω ⟨j + 3, 0⟩ v x.val - f x.val) ≤
      Real.sqrt (((3 : ℝ) ^ (j + 3) / r) ^ d / κ) *
        clusterCubeL2 ω (j + 3) (fun x => cubeExtend ω ⟨j + 3, 0⟩ v x - f x) := by
  apply componentBallL2_le_clusterCubeL2_of_subset C hr hκ _ hcard
    (fun x => cubeExtend ω ⟨j + 3, 0⟩ v x - f x)
  intro x hx
  exact (componentBall_mem_crossingCluster_and_interior hd hP C hinf hsc hrj x hx).1

end Rigidity.Proofs.Regularity
