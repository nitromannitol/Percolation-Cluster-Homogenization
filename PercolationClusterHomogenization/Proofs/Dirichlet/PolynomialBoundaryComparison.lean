import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeBoundaryMass
import PercolationClusterHomogenization.Proofs.Dirichlet.HomogenizedSolution
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralLemmaSixTwo
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPoincareZero
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNablaAffine

/-!
# Comparison of lattice harmonic functions with the homogenized Dirichlet solution

Boundary differences are controlled by partition-cube variations and the Lipschitz constant
of the prescribed datum. The boundary mass estimate then controls the full lattice cube.
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

theorem mem_cubeInterior_of_isLatticeInterior {U : TriadicCube d} {x : Vertex d}
    (hx : x ∈ U.vertices) (hi : U.IsLatticeInterior x) : x ∈ cubeInterior U.toIntegerCube := by
  refine Finset.mem_filter.2 ⟨(U.mem_toIntegerCube_vertices x).2 hx, fun i => ?_⟩
  obtain ⟨hplus, hminus⟩ := TriadicCube.add_sub_unit_mem_of_isLatticeInterior hi i
  rw [← U.mem_toIntegerCube_vertices, IntegerCube.mem_vertices] at hplus hminus
  have hp := hplus i
  have hm := hminus i
  simp only [Pi.add_apply, Pi.sub_apply, unit, Pi.single_eq_same] at hp hm
  omega

/-- Membership in a lattice face excludes membership in the interior. -/
theorem not_mem_cubeInterior_of_mem_face (Q : IntegerCube d) {i : Fin d} {x : Vertex d}
    (hx : x ∈ Q.lowerFace i ∨ x ∈ Q.upperFace i) : x ∉ cubeInterior Q := by
  intro h
  have hi := (Finset.mem_filter.1 h).2 i
  rcases hx with hx | hx
  · have he := (IntegerCube.mem_lowerFace Q i x).1 hx
    omega
  · have he := (IntegerCube.mem_upperFace Q i x).1 hx
    omega

end Rigidity.Dirichlet

namespace Rigidity.Percolation

open Finset LatticeProb LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}
/-- A boundary value of the coarsening differs from Lipschitz Dirichlet data by the
partition-cube variation and the variation of the data across that cube. -/
theorem abs_cubeCoarsen_sub_le_of_lipschitz (hd : 0 < d) (hP : PartitionEvent ω)
    {U : TriadicCube d} (hU : PartitionResolved ω U) (f : Vertex d → ℝ)
    {v : CubeFun ω U} {L : ℝ} (hL : 0 ≤ L)
    (htrace : ∀ x : ↥(crossingClusterVertices ω U), ¬ U.IsLatticeInterior x.val → v x = f x.val)
    (hLip : ∀ x y : Vertex d, x ∈ U.vertices → y ∈ U.vertices →
      |f x - f y| ≤ L * ∑ j, |(x j : ℝ) - (y j : ℝ)|)
    {i : Fin d} {x : Vertex d}
    (hx : x ∈ U.toIntegerCube.lowerFace i ∨ x ∈ U.toIntegerCube.upperFace i) :
    |cubeCoarsen ω U v x - f x| ≤
      partitionCubeVariation ω (cubeExtend ω U v) x + (d : ℝ) * L * 3 ^ (partitionCube ω x).scale := by
  have hxU : x ∈ U.vertices := by
    rcases hx with hx | hx
    · exact (U.mem_toIntegerCube_vertices x).1 (Finset.mem_filter.1 hx).1
    · exact (U.mem_toIntegerCube_vertices x).1 (Finset.mem_filter.1 hx).1
  obtain ⟨y, hyQ, hyC, hyb⟩ := exists_boundary_vertex_crossingCluster_partitionCube hd hP hU hx
  have hyCV : y ∈ crossingClusterVertices ω U := mem_crossingClusterVertices.2 hyC
  have hvy : cubeExtend ω U v y = f y := by
    rw [cubeExtend_apply_of_mem v hyCV]
    exact htrace ⟨y, hyCV⟩ hyb
  have hj := joinedWithin_crossingClusterVertices_of_mem_goodCubes hd
    (partitionCube_mem_goodCubes hP x) (partitionAnchor_mem_crossingCluster hP x) hyQ
  have hvar := abs_sub_le_sum_vertexVariation _ (cubeExtend ω U v) hj
  rw [hvy] at hvar
  have hqx := mem_partitionCube hP x
  have hqy := (partitionCube ω x).crossingCluster_subset ω hyQ
  have hcoord (j : Fin d) : |(y j : ℝ) - (x j : ℝ)| ≤ (3 : ℝ) ^ (partitionCube ω x).scale := by
    have h₁ := TriadicCube.coord_bounds_of_mem hqx j
    have h₂ := TriadicCube.coord_bounds_of_mem hqy j
    have h : |y j - x j| ≤ 3 ^ (partitionCube ω x).scale := by
      rw [abs_le]
      constructor <;> omega
    exact_mod_cast h
  have hsum : (∑ j : Fin d, |(y j : ℝ) - (x j : ℝ)|) ≤
      (d : ℝ) * 3 ^ (partitionCube ω x).scale := by
    calc
      _ ≤ ∑ _j : Fin d, (3 : ℝ) ^ (partitionCube ω x).scale := sum_le_sum fun j _ => hcoord j
      _ = _ := by simp
  have hfy := hLip y x (U.crossingCluster_subset ω hyC) hxU
  have hf : |f y - f x| ≤ (d : ℝ) * L * 3 ^ (partitionCube ω x).scale := by
    exact (hfy.trans (mul_le_mul_of_nonneg_left hsum hL)).trans_eq (by ring)
  have hvar' : |cubeCoarsen ω U v x - f y| ≤ partitionCubeVariation ω (cubeExtend ω U v) x := hvar
  exact (abs_sub_le (cubeCoarsen ω U v x) (f y) (f x)).trans (add_le_add hvar' hf)

end Rigidity.Percolation

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- At each lattice face, a Lipschitz prescribed datum differs from the homogenized datum
by at most the partition-cube variation and the variation of the prescribed datum on one cell. -/
theorem abs_cubeDatum_sub_le_of_lipschitz (hd : 0 < d) (hP : PartitionEvent ω)
    (m : ℕ) (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d))
    (f : Vertex d → ℝ) (v : CubeFun ω (⟨m, 0⟩ : TriadicCube d)) {L : ℝ} (hL : 0 ≤ L)
    (htrace : ∀ x : ↥(crossingClusterVertices ω ⟨m, 0⟩),
      ¬ (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x.val → v x = f x.val)
    (hLip : ∀ x y : Vertex d, x ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
      y ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
        |f x - f y| ≤ L * ∑ j, |(x j : ℝ) - (y j : ℝ)|) {i : Fin d} {x : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.lowerFace i ∨
      x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.upperFace i) :
    |cubeDatum hd hP m hU (cubeExtend ω ⟨m, 0⟩ v) x - f x| ≤
      partitionCubeVariation ω (cubeExtend ω ⟨m, 0⟩ v) x + (d : ℝ) * L * 3 ^ (partitionCube ω x).scale := by
  classical
  let U : TriadicCube d := ⟨m, 0⟩
  let w := cubeExtend ω U v
  have hface : x ∈ U.toIntegerCube.vertices := by
    rcases hx with h | h
    · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 h).1
  have hxi : x ∉ cubeInterior U.toIntegerCube := not_mem_cubeInterior_of_mem_face _ hx
  by_cases h : x ∈ cubeClusterBoundary ω m
  · have hC : x ∈ crossingClusterVertices ω U := cubeClusterBoundary_subset _ _ h
    have hxI : ¬ U.IsLatticeInterior x := fun hi => hxi
      (mem_cubeInterior_of_isLatticeInterior ((U.mem_toIntegerCube_vertices x).1 hface) hi)
    have hw : w x = f x := by rw [show w x = v ⟨x, hC⟩ from cubeExtend_apply_of_mem v hC]; exact htrace _ hxI
    change |cubeDatum hd hP m hU w x - f x| ≤ _
    rw [cubeDatum, boundaryInterpolation_of_mem _ _ h, hw, sub_self, abs_zero]
    exact add_nonneg (partitionCubeVariation_nonneg _ _ _) (by positivity)
  · change |cubeDatum hd hP m hU w x - f x| ≤ _
    rw [cubeDatum, boundaryInterpolation_of_not_mem _ _ h]
    exact abs_cubeCoarsen_sub_le_of_lipschitz hd hP hU f hL htrace hLip hx


/-- A nonnegative boundary sum is bounded by its face sums, counted with multiplicity. -/
theorem sum_boundary_le_sum_faces (Q : IntegerCube d) (hQ : 2 ≤ Q.size)
    (g : Vertex d → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ Q.vertices \ cubeInterior Q, g x ≤
      ∑ i : Fin d, ((∑ x ∈ Q.upperFace i, g x) + ∑ x ∈ Q.lowerFace i, g x) := by
  classical
  let b : Vertex d → ℝ := fun x => Real.sqrt (g x)
  have hle (i : Fin d) (x : Vertex d) : cubeFaceSquareData Q b i x ≤ g x := by
    simp only [cubeFaceSquareData]
    split_ifs <;> simp [b, Real.sq_sqrt (hg x), hg x]
  have hsub (i : Fin d) : Q.upperFace i ∪ Q.lowerFace i ⊆ Q.vertices \ cubeInterior Q := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_sdiff.mpr ⟨((Q.mem_upperFace i x).mp h).1,
        not_mem_cubeInterior_of_mem_face Q (Or.inr h)⟩
    · exact Finset.mem_sdiff.mpr ⟨((Q.mem_lowerFace i x).mp h).1,
        not_mem_cubeInterior_of_mem_face Q (Or.inl h)⟩
  have hdisj (i : Fin d) : Disjoint (Q.upperFace i) (Q.lowerFace i) := by
    refine Finset.disjoint_left.mpr fun x hupper hlower => ?_
    have hu := ((Q.mem_upperFace i x).mp hupper).2
    have hl := ((Q.mem_lowerFace i x).mp hlower).2
    have hs : (2 : ℤ) ≤ (Q.size : ℤ) := by exact_mod_cast hQ
    omega
  calc
    ∑ x ∈ Q.vertices \ cubeInterior Q, g x =
        ∑ x ∈ Q.vertices \ cubeInterior Q, ∑ i : Fin d, cubeFaceSquareData Q b i x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [sum_cubeFaceSquareData Q b x (exists_face_of_mem_boundary Q hx)]
      exact (Real.sq_sqrt (hg x)).symm
    _ = ∑ i : Fin d, ∑ x ∈ Q.vertices \ cubeInterior Q, cubeFaceSquareData Q b i x :=
      Finset.sum_comm
    _ ≤ ∑ i : Fin d, ((∑ x ∈ Q.upperFace i, g x) + ∑ x ∈ Q.lowerFace i, g x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        ∑ x ∈ Q.vertices \ cubeInterior Q, cubeFaceSquareData Q b i x =
            ∑ x ∈ Q.upperFace i ∪ Q.lowerFace i, cubeFaceSquareData Q b i x := by
          symm
          apply Finset.sum_subset (hsub i)
          intro x hx hnot
          by_contra hne
          have hfaces := cubeFaceSquareData_mem_faces Q b i x hne
          exact hnot (Finset.mem_union.mpr (hfaces.elim Or.inr Or.inl))
        _ ≤ ∑ x ∈ Q.upperFace i ∪ Q.lowerFace i, g x :=
          Finset.sum_le_sum fun x _ => hle i x
        _ = _ := Finset.sum_union (hdisj i)

/-- A bounded cluster function gives bounded homogenized boundary data. -/
theorem abs_cubeDatum_le_of_abs_le (hd : 0 < d) (hP : PartitionEvent ω) (m : ℕ)
    (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d))
    (v : CubeFun ω (⟨m, 0⟩ : TriadicCube d)) {M : ℝ}
    (hv : ∀ x, |v x| ≤ M) {x : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices) :
    |cubeDatum hd hP m hU (cubeExtend ω ⟨m, 0⟩ v) x| ≤ M := by
  classical
  let U : TriadicCube d := ⟨m, 0⟩
  have hxU : x ∈ U.vertices := (U.mem_toIntegerCube_vertices x).1 hx
  by_cases hb : x ∈ cubeClusterBoundary ω m
  · have hC := cubeClusterBoundary_subset ω m hb
    rw [cubeDatum, boundaryInterpolation_of_mem _ _ hb, cubeExtend_apply_of_mem v hC]
    exact hv ⟨x, hC⟩
  · have hC : partitionAnchor ω x ∈ crossingClusterVertices ω U :=
      mem_crossingClusterVertices.2 (partitionAnchor_mem_crossingCluster_of_resolved hd hP hU hxU)
    rw [cubeDatum, boundaryInterpolation_of_not_mem _ _ hb]
    change |cubeExtend ω U v (partitionAnchor ω x)| ≤ M
    rw [cubeExtend_apply_of_mem v hC]
    exact hv ⟨_, hC⟩

/-- The `L¹` discrepancy of the homogenized datum on the lattice boundary is bounded by the
partition boundary error with the constant slope vector equal to the Lipschitz constant. -/
theorem sum_abs_cubeDatum_sub_le_boundaryError (hd : 0 < d) (hP : PartitionEvent ω)
    (m : ℕ) (hm : 2 ≤ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size)
    (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d))
    (f : Vertex d → ℝ) (v : CubeFun ω (⟨m, 0⟩ : TriadicCube d)) {L : ℝ} (hL : 0 ≤ L)
    (htrace : ∀ x : ↥(crossingClusterVertices ω ⟨m, 0⟩),
      ¬ (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x.val → v x = f x.val)
    (hLip : ∀ x y : Vertex d, x ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
      y ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
        |f x - f y| ≤ L * ∑ j, |(x j : ℝ) - (y j : ℝ)|) :
    ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices \
        cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
      |cubeDatum hd hP m hU (cubeExtend ω ⟨m, 0⟩ v) x - f x| ≤
      cubeBoundaryError ω ⟨m, 0⟩ (fun _ => L) v := by
  classical
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := U.toIntegerCube
  let g : Vertex d → ℝ := fun x => |cubeDatum hd hP m hU (cubeExtend ω U v) x - f x|
  have hface := sum_boundary_le_sum_faces Q hm g (fun x => abs_nonneg _)
  refine hface.trans ?_
  unfold cubeBoundaryError
  refine Finset.sum_le_sum fun i _ => ?_
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro x hx
  · have h := abs_cubeDatum_sub_le_of_lipschitz hd hP m hU f v hL htrace hLip (Or.inr hx)
    simpa [g, U, Finset.sum_const, hL, abs_of_nonneg, mul_assoc] using h
  · have h := abs_cubeDatum_sub_le_of_lipschitz hd hP m hU f v hL htrace hLip (Or.inl hx)
    simpa [g, U, Finset.sum_const, hL, abs_of_nonneg, mul_assoc] using h

/-- Boundedness turns the boundary `L¹` discrepancy into a square-sum estimate. -/
theorem sum_sq_cubeDatum_sub_le_boundaryError (hd : 0 < d) (hP : PartitionEvent ω)
    (m : ℕ) (hm : 2 ≤ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size)
    (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d))
    (f : Vertex d → ℝ) (v : CubeFun ω (⟨m, 0⟩ : TriadicCube d))
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hv : ∀ x, |v x| ≤ M)
    (hf : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, |f x| ≤ M)
    (htrace : ∀ x : ↥(crossingClusterVertices ω ⟨m, 0⟩),
      ¬ (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x.val → v x = f x.val)
    (hLip : ∀ x y : Vertex d, x ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
      y ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
        |f x - f y| ≤ L * ∑ j, |(x j : ℝ) - (y j : ℝ)|) :
    ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices \
        cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
      (cubeDatum hd hP m hU (cubeExtend ω ⟨m, 0⟩ v) x - f x) ^ 2 ≤
      2 * M * cubeBoundaryError ω ⟨m, 0⟩ (fun _ => L) v := by
  classical
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := U.toIntegerCube
  let D := cubeDatum hd hP m hU (cubeExtend ω U v)
  have hbound (x : Vertex d) (hx : x ∈ Q.vertices \ cubeInterior Q) :
      (D x - f x) ^ 2 ≤ 2 * M * |D x - f x| := by
    have hxQ := (Finset.mem_sdiff.mp hx).1
    have hdM : |D x| ≤ M := abs_cubeDatum_le_of_abs_le hd hP m hU v hv hxQ
    have hfM := hf x hxQ
    have habs : |D x - f x| ≤ 2 * M := by
      have := abs_sub (D x) (f x)
      linarith
    have hmul := mul_le_mul_of_nonneg_right habs (abs_nonneg (D x - f x))
    nlinarith [sq_abs (D x - f x)]
  calc
    ∑ x ∈ Q.vertices \ cubeInterior Q, (D x - f x) ^ 2 ≤
        ∑ x ∈ Q.vertices \ cubeInterior Q, 2 * M * |D x - f x| :=
      Finset.sum_le_sum hbound
    _ = 2 * M * ∑ x ∈ Q.vertices \ cubeInterior Q, |D x - f x| := by
      rw [Finset.mul_sum]
    _ ≤ 2 * M * cubeBoundaryError ω U (fun _ => L) v :=
      mul_le_mul_of_nonneg_left
        (sum_abs_cubeDatum_sub_le_boundaryError hd hP m hm hU f v hL htrace hLip)
        (by positivity)

/-- Full-cube comparison with the canonical constant-conductance Dirichlet solution.
The sums are unnormalized lattice counting sums, and the boundary error counts face vertices
with multiplicity. -/
theorem sum_sq_dirichletSolution_sub_le_boundaryError (hd : 0 < d) (hP : PartitionEvent ω)
    (m : ℕ) (hm : 3 ≤ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size)
    (hU : PartitionResolved ω (⟨m, 0⟩ : TriadicCube d))
    (f : Vertex d → ℝ) (v : CubeFun ω (⟨m, 0⟩ : TriadicCube d))
    {L M σ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hσ : 0 < σ)
    (hv : ∀ x, |v x| ≤ M)
    (hf : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, |f x| ≤ M)
    (htrace : ∀ x : ↥(crossingClusterVertices ω ⟨m, 0⟩),
      ¬ (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x.val → v x = f x.val)
    (hLip : ∀ x y : Vertex d, x ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
      y ∈ (⟨m, 0⟩ : TriadicCube d).vertices →
        |f x - f y| ≤ L * ∑ j, |(x j : ℝ) - (y j : ℝ)|)
    (hharm : ∀ x ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
      condLaplacian (constCond fun _ => (1 : ℝ)) f x = 0) :
    ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      (dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
        (cubeDatum hd hP m hU (cubeExtend ω ⟨m, 0⟩ v)) x - f x) ^ 2 ≤
      ((d : ℝ) ^ 2 + 1) * ((⟨m, 0⟩ : TriadicCube d).toIntegerCube.size : ℝ) *
        (2 * M * cubeBoundaryError ω ⟨m, 0⟩ (fun _ => L) v) := by
  classical
  let U : TriadicCube d := ⟨m, 0⟩
  let Q := U.toIntegerCube
  let D := cubeDatum hd hP m hU (cubeExtend ω U v)
  let w := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) D
  have hw : ∀ x ∈ cubeInterior Q,
      condLaplacian (constCond fun _ => (1 : ℝ)) w x = 0 := by
    intro x hx
    exact condLaplacian_constCond_one_eq_zero hd hσ Q D hx
  have hdiff : ∀ x ∈ cubeInterior Q,
      condLaplacian (constCond fun _ => (1 : ℝ)) (w - f) x = 0 := by
    intro x hx
    rw [condLaplacian_sub, hw x hx, hharm x hx, sub_self]
  have hmass := sum_sq_cube_le_boundary hd Q hm (w - f) hdiff
  have hboundary : ∑ x ∈ Q.vertices \ cubeInterior Q, ((w - f) x) ^ 2 =
      ∑ x ∈ Q.vertices \ cubeInterior Q, (D x - f x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    have hnot := (Finset.mem_sdiff.mp hx).2
    simp [w, dirichletSolution_eq_of_not_mem _ _ _ hnot]
  have hsquare := sum_sq_cubeDatum_sub_le_boundaryError hd hP m (by omega) hU f v
    hL hM hv hf htrace hLip
  rw [hboundary] at hmass
  exact hmass.trans (mul_le_mul_of_nonneg_left hsquare (by positivity))

end Rigidity.Dirichlet
