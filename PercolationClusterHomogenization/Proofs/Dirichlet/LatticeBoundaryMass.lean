import PercolationClusterHomogenization.Proofs.Dirichlet.BoundaryData
import PercolationClusterHomogenization.Proofs.Dirichlet.LayerEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.SecondDifferences
import PercolationClusterHomogenization.Proofs.Dirichlet.LemmaSixTwoInner
import LatticeProb.Walk.Harmonic

/-!
# Boundary mass for lattice Dirichlet problems

The conductance Laplacian is the negative of the usual discrete Laplacian.
-/

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Matrix

namespace Rigidity.Dirichlet

variable {d : ℕ}

/-- A subharmonic function for unit conductance is bounded by its exterior values. -/
theorem le_of_unit_condLaplacian_nonpos (hd : 1 ≤ d) (U : Finset (Site d))
    (u : Site d → ℝ) (M : ℝ)
    (hu : ∀ x ∈ U, condLaplacian (constCond fun _ => (1 : ℝ)) u x ≤ 0)
    (hM : ∀ x ∈ U, ∀ j : Fin d, (x + unit j ∉ U → u (x + unit j) ≤ M) ∧
      (x - unit j ∉ U → u (x - unit j) ≤ M)) :
    ∀ x ∈ U, u x ≤ M := by
  classical
  let v : U → ℝ := fun x => u x - M
  let z : Site d → ℝ := extendZero U v
  have hz (y : Site d) (hy : y ∈ U) : z y = u y - M := by
    simp [z, extendZero, hy, v]
  have hn (x : Site d) (hx : x ∈ U) (j : Fin d) :
      u (x + unit j) - M ≤ z (x + unit j) ∧
      u (x - unit j) - M ≤ z (x - unit j) := by
    constructor
    · by_cases h : x + unit j ∈ U
      · rw [hz _ h]
      · rw [show z (x + unit j) = 0 from extendZero_of_notMem U v h]
        linarith [(hM x hx j).1 h]
    · by_cases h : x - unit j ∈ U
      · rw [hz _ h]
      · rw [show z (x - unit j) = 0 from extendZero_of_notMem U v h]
        linarith [(hM x hx j).2 h]
  have hL (x : Site d) (hx : x ∈ U) :
      condLaplacian (constCond fun _ => (1 : ℝ)) z x ≤
        condLaplacian (constCond fun _ => (1 : ℝ)) u x := by
    simp only [condLaplacian, constCond, one_mul]
    apply Finset.sum_le_sum
    intro j _
    have h := hn x hx j
    rw [hz x hx]
    linarith
  have heq (x : U) : (dirichletLaplacian U *ᵥ v) x =
      -condLaplacian (constCond fun _ => (1 : ℝ)) z x := by
    rw [dirichletLaplacian_mulVec_apply, ← nbrSum_eq_sum_dir]
    simp only [nbrSum, condLaplacian, constCond, one_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hx : z x = v x := by simp [z, v, extendZero_coe]
    rw [hx]
    ring
  have hmax := LatticeProb.maximum_principle hd U v (fun x => by
    rw [heq]
    have := (hL x x.property).trans (hu x x.property)
    linarith)
  intro x hx
  have h := hmax ⟨x, hx⟩
  dsimp [v] at h
  linarith

/-- The square of a unit-conductance harmonic function is subharmonic. -/
theorem condLaplacian_sq_nonpos_of_eq_zero (v : Site d → ℝ) {x : Site d}
    (hv : condLaplacian (constCond fun _ => (1 : ℝ)) v x = 0) :
    condLaplacian (constCond fun _ => (1 : ℝ)) (fun y => v y ^ 2) x ≤ 0 := by
  have hid : condLaplacian (constCond fun _ => (1 : ℝ)) (fun y => v y ^ 2) x =
      2 * v x * condLaplacian (constCond fun _ => (1 : ℝ)) v x -
        ∑ i : Fin d, ((v x - v (x + unit i)) ^ 2 + (v x - v (x - unit i)) ^ 2) := by
    simp only [condLaplacian, constCond, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hid, hv]
  simp only [mul_zero, zero_sub, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A harmonic extension of the squared exterior values dominates the squared function. -/
theorem sq_le_dirichletSolution_sq (hd : 1 ≤ d) (U : Finset (Site d)) (v : Site d → ℝ)
    (hv : ∀ x ∈ U, condLaplacian (constCond fun _ => (1 : ℝ)) v x = 0)
    {x : Site d} (hx : x ∈ U) :
    v x ^ 2 ≤ dirichletSolution (constCond fun _ => (1 : ℝ)) U (fun y => v y ^ 2) x := by
  let c : Edge d → ℝ := constCond fun _ => 1
  let w := dirichletSolution c U (fun y => v y ^ 2)
  have hc : ∀ e, 0 < c e := by intro e; simp [c, constCond]
  have hw : ∀ y ∈ U, condLaplacian c w y = 0 := condLaplacian_dirichletSolution hd c hc U _
  have h := le_of_unit_condLaplacian_nonpos hd U ((fun y => v y ^ 2) - w) 0
    (fun y hy => by
      rw [condLaplacian_sub, hw y hy, sub_zero]
      exact condLaplacian_sq_nonpos_of_eq_zero v (hv y hy))
    (fun y hy j => ⟨fun h => by simp [w, dirichletSolution_eq_of_not_mem c U _ h],
      fun h => by simp [w, dirichletSolution_eq_of_not_mem c U _ h]⟩) x hx
  simpa [w] using h

/-- The Dirichlet solution of nonnegative data is nonnegative on its interior. -/
theorem dirichletSolution_nonneg (hd : 1 ≤ d) (U : Finset (Site d)) (f : Site d → ℝ)
    (hf : ∀ x, x ∉ U → 0 ≤ f x) {x : Site d} (hx : x ∈ U) :
    0 ≤ dirichletSolution (constCond fun _ => (1 : ℝ)) U f x := by
  let c : Edge d → ℝ := constCond fun _ => 1
  have hc : ∀ e, 0 < c e := by intro e; simp [c, constCond]
  apply le_of_condLaplacian_eq_zero' hd c hc U _ 0
    (condLaplacian_dirichletSolution hd c hc U f) _ x hx
  intro y hy j
  exact ⟨fun h => by rw [dirichletSolution_eq_of_not_mem c U f h]; exact hf _ h,
    fun h => by rw [dirichletSolution_eq_of_not_mem c U f h]; exact hf _ h⟩

/-- The conductance Laplacian is symmetric on functions supported in a finite set. -/
theorem sum_mul_condLaplacian_swap (c : Edge d → ℝ) (U : Finset (Site d))
    (f g : Site d → ℝ) (hf : ∀ x, x ∉ U → f x = 0)
    (hg : ∀ x, x ∉ U → g x = 0) :
    ∑ x ∈ U, f x * condLaplacian c g x = ∑ x ∈ U, g x * condLaplacian c f x := by
  obtain ⟨S, hS⟩ := exists_coversEdges U
  rw [sum_mul_condLaplacian_eq_sum_gradient_mul c U S f g hf hS,
    sum_mul_condLaplacian_eq_sum_gradient_mul c U S g f hg hS]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring

/-- The quadratic profile vanishing on the two extreme slices of a cube. -/
def cubeFaceParabola (Q : IntegerCube d) (i : Fin d) (x : Vertex d) : ℝ :=
  ((x i : ℝ) - (Q.corner i : ℝ)) *
    ((Q.corner i : ℝ) + (Q.size : ℝ) - 1 - (x i : ℝ))

/-- The quadratic profile is nonnegative on the cube. -/
theorem cubeFaceParabola_nonneg (Q : IntegerCube d) (i : Fin d) {x : Vertex d}
    (hx : x ∈ Q.vertices) : 0 ≤ cubeFaceParabola Q i x := by
  have h := (Q.mem_vertices x).mp hx i
  have hlo : (Q.corner i : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h.1
  have hhi : (x i : ℝ) + 1 ≤ (Q.corner i : ℝ) + (Q.size : ℝ) := by
    exact_mod_cast (show x i + 1 ≤ Q.corner i + (Q.size : ℤ) by omega)
  unfold cubeFaceParabola
  exact mul_nonneg (by linarith) (by linarith)

/-- The negative lattice Laplacian of the quadratic profile is two. -/
theorem condLaplacian_cubeFaceParabola (Q : IntegerCube d) (i : Fin d) (x : Vertex d) :
    condLaplacian (constCond fun _ => (1 : ℝ)) (cubeFaceParabola Q i) x = 2 := by
  classical
  simp only [condLaplacian, constCond, one_mul]
  rw [Finset.sum_eq_single i]
  · simp [cubeFaceParabola, unit]
    ring
  · intro j _ hji
    simp [cubeFaceParabola, unit, Ne.symm hji]
  · simp

/-- The quadratic profile, extended by zero off the interior. -/
noncomputable def cubeFaceBarrier (Q : IntegerCube d) (i : Fin d) (x : Vertex d) : ℝ :=
  if x ∈ cubeInterior Q then cubeFaceParabola Q i x else 0

/-- The truncated quadratic barrier has negative lattice Laplacian at least two. -/
theorem two_le_condLaplacian_cubeFaceBarrier (Q : IntegerCube d) (i : Fin d)
    {x : Vertex d} (hx : x ∈ cubeInterior Q) :
    2 ≤ condLaplacian (constCond fun _ => (1 : ℝ)) (cubeFaceBarrier Q i) x := by
  classical
  rw [← condLaplacian_cubeFaceParabola Q i x]
  have hcenter : cubeFaceBarrier Q i x = cubeFaceParabola Q i x := by
    simp [cubeFaceBarrier, hx]
  have hle (y : Vertex d) (hy : y ∈ Q.vertices) :
      cubeFaceBarrier Q i y ≤ cubeFaceParabola Q i y := by
    by_cases hy' : y ∈ cubeInterior Q
    · simp [cubeFaceBarrier, hy']
    · simpa [cubeFaceBarrier, hy'] using cubeFaceParabola_nonneg Q i hy
  simp only [condLaplacian, constCond, one_mul]
  apply Finset.sum_le_sum
  intro j _
  have hj := add_unit_mem_of_mem_cubeInterior Q hx j
  have hplus := hle (x + unit j) hj.1
  have hminus := hle (x - unit j) hj.2
  rw [hcenter]
  linarith

/-- The restriction of a lattice function to the cube interior, extended by zero. -/
noncomputable def cubeInteriorRestriction (Q : IntegerCube d) (w : Vertex d → ℝ)
    (x : Vertex d) : ℝ := if x ∈ cubeInterior Q then w x else 0

/-- The interior mass of a nonnegative function is controlled by its Laplacian paired with
an interior quadratic barrier. -/
theorem two_mul_sum_le_cubeFaceBarrier_laplacian (Q : IntegerCube d) (i : Fin d)
    (w : Vertex d → ℝ) (hw : ∀ x ∈ cubeInterior Q, 0 ≤ w x) :
    2 * ∑ x ∈ cubeInterior Q, w x ≤
      ∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
        condLaplacian (constCond fun _ => (1 : ℝ)) (cubeInteriorRestriction Q w) x := by
  classical
  let U := cubeInterior Q
  let v := cubeInteriorRestriction Q w
  let b := cubeFaceBarrier Q i
  have hv : ∀ x, x ∉ U → v x = 0 := by
    intro x hx
    simp [v, cubeInteriorRestriction, U, hx]
  have hb : ∀ x, x ∉ U → b x = 0 := by
    intro x hx
    simp [b, cubeFaceBarrier, U, hx]
  calc
    2 * ∑ x ∈ U, w x = ∑ x ∈ U, w x * 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ ≤ ∑ x ∈ U, v x * condLaplacian (constCond fun _ => (1 : ℝ)) b x := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h := mul_le_mul_of_nonneg_left (two_le_condLaplacian_cubeFaceBarrier Q i hx) (hw x hx)
      simpa [v, b, cubeInteriorRestriction, U, hx] using h
    _ = ∑ x ∈ U, b x * condLaplacian (constCond fun _ => (1 : ℝ)) v x :=
      sum_mul_condLaplacian_swap _ U v b hv hb

/-- On the interior, the Laplacian of a zero-restricted harmonic function is the sum of
its exterior neighboring values. -/
theorem condLaplacian_cubeInteriorRestriction (Q : IntegerCube d) (w : Vertex d → ℝ)
    (hw : ∀ x ∈ cubeInterior Q,
      condLaplacian (constCond fun _ => (1 : ℝ)) w x = 0)
    {x : Vertex d} (hx : x ∈ cubeInterior Q) :
    condLaplacian (constCond fun _ => (1 : ℝ)) (cubeInteriorRestriction Q w) x =
      ∑ j : Fin d, ((if x + unit j ∈ cubeInterior Q then 0 else w (x + unit j)) +
        (if x - unit j ∈ cubeInterior Q then 0 else w (x - unit j))) := by
  classical
  have h : condLaplacian (constCond fun _ => (1 : ℝ)) (cubeInteriorRestriction Q w) x -
      condLaplacian (constCond fun _ => (1 : ℝ)) w x =
      ∑ j : Fin d, ((if x + unit j ∈ cubeInterior Q then 0 else w (x + unit j)) +
        (if x - unit j ∈ cubeInterior Q then 0 else w (x - unit j))) := by
    simp only [condLaplacian, constCond, one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cubeInteriorRestriction, if_pos hx]
    split_ifs <;> ring
  rwa [hw x hx, sub_zero] at h

/-- The barrier is at most the side length at an interior site neighboring either face. -/
theorem cubeFaceBarrier_le_size_of_near_face (Q : IntegerCube d) (i : Fin d)
    {x y : Vertex d} (hx : x ∈ cubeInterior Q)
    (hface : y ∈ Q.lowerFace i ∨ y ∈ Q.upperFace i)
    (hnear : x i - 1 ≤ y i ∧ y i ≤ x i + 1) :
    cubeFaceBarrier Q i x ≤ (Q.size : ℝ) := by
  classical
  have hint := (Finset.mem_filter.mp hx).2 i
  have hpos : x i = Q.corner i + 1 ∨ x i + 2 = Q.corner i + Q.size := by
    rcases hface with hface | hface
    · have h := ((Q.mem_lowerFace i y).mp hface).2
      left
      omega
    · have h := ((Q.mem_upperFace i y).mp hface).2
      right
      omega
  have hlo : (Q.corner i : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast hint.1
  have hhi : (x i : ℝ) + 2 ≤ (Q.corner i : ℝ) + (Q.size : ℝ) := by
    exact_mod_cast hint.2
  have hs : 0 ≤ (Q.size : ℝ) := by positivity
  rw [cubeFaceBarrier, if_pos hx, cubeFaceParabola]
  rcases hpos with h | h
  · have hh : (x i : ℝ) = (Q.corner i : ℝ) + 1 := by exact_mod_cast h
    nlinarith
  · have hh : (x i : ℝ) + 2 = (Q.corner i : ℝ) + (Q.size : ℝ) := by exact_mod_cast h
    nlinarith

/-- A translated interior boundary trace has total mass at most the boundary mass. -/
theorem sum_cubeInterior_boundaryNeighbor_le (Q : IntegerCube d) (w : Vertex d → ℝ)
    (t : Vertex d) (ht : ∀ x ∈ cubeInterior Q, x + t ∈ Q.vertices)
    (hw : ∀ y ∈ Q.vertices \ cubeInterior Q, 0 ≤ w y) :
    ∑ x ∈ cubeInterior Q, (if x + t ∈ cubeInterior Q then 0 else w (x + t)) ≤
      ∑ y ∈ Q.vertices \ cubeInterior Q, w y := by
  classical
  let T := (cubeInterior Q).filter fun x => x + t ∉ cubeInterior Q
  have hsub : T.map (addRightEmbedding t) ⊆ Q.vertices \ cubeInterior Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨ht x hx'.1, hx'.2⟩
  calc
    ∑ x ∈ cubeInterior Q, (if x + t ∈ cubeInterior Q then 0 else w (x + t)) =
        ∑ x ∈ T, w (x + t) := by
      simp [T, Finset.sum_filter]
    _ = ∑ y ∈ T.map (addRightEmbedding t), w y := by simp only [Finset.sum_map, addRightEmbedding_apply]
    _ ≤ ∑ y ∈ Q.vertices \ cubeInterior Q, w y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => hw y hy)

/-- Boundary mass controls the barrier-weighted trace in one lattice direction. -/
theorem sum_cubeFaceBarrier_boundaryNeighbor_le (Q : IntegerCube d) (i : Fin d)
    (w : Vertex d → ℝ) (t : Vertex d)
    (ht : ∀ x ∈ cubeInterior Q, x + t ∈ Q.vertices)
    (htnear : ∀ x : Vertex d, x i - 1 ≤ (x + t) i ∧ (x + t) i ≤ x i + 1)
    (hw : ∀ y ∈ Q.vertices \ cubeInterior Q, 0 ≤ w y)
    (hface : ∀ y ∈ Q.vertices \ cubeInterior Q, w y ≠ 0 →
      y ∈ Q.lowerFace i ∨ y ∈ Q.upperFace i) :
    ∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
        (if x + t ∈ cubeInterior Q then 0 else w (x + t)) ≤
      (Q.size : ℝ) * ∑ y ∈ Q.vertices \ cubeInterior Q, w y := by
  classical
  calc
    ∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
        (if x + t ∈ cubeInterior Q then 0 else w (x + t)) ≤
        ∑ x ∈ cubeInterior Q, (Q.size : ℝ) *
          (if x + t ∈ cubeInterior Q then 0 else w (x + t)) := by
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases h : x + t ∈ cubeInterior Q
      · simp [h]
      · have hy : x + t ∈ Q.vertices \ cubeInterior Q := Finset.mem_sdiff.mpr ⟨ht x hx, h⟩
        by_cases hz : w (x + t) = 0
        · simp [h, hz]
        · simp only [h, if_false]
          exact mul_le_mul_of_nonneg_right
            (cubeFaceBarrier_le_size_of_near_face Q i hx (hface _ hy hz) (htnear x)) (hw _ hy)
    _ = (Q.size : ℝ) *
        ∑ x ∈ cubeInterior Q, (if x + t ∈ cubeInterior Q then 0 else w (x + t)) := by
      rw [Finset.mul_sum]
    _ ≤ (Q.size : ℝ) * ∑ y ∈ Q.vertices \ cubeInterior Q, w y :=
      mul_le_mul_of_nonneg_left (sum_cubeInterior_boundaryNeighbor_le Q w t ht hw) (by positivity)

/-- A nonnegative harmonic function with boundary data on one face pair has interior mass
at most `d * Q.size` times its boundary mass. -/
theorem sum_cubeInterior_le_of_harmonic_on_faces (Q : IntegerCube d) (i : Fin d)
    (w : Vertex d → ℝ)
    (hharm : ∀ x ∈ cubeInterior Q,
      condLaplacian (constCond fun _ => (1 : ℝ)) w x = 0)
    (hint : ∀ x ∈ cubeInterior Q, 0 ≤ w x)
    (hboundary : ∀ y ∈ Q.vertices \ cubeInterior Q, 0 ≤ w y)
    (hface : ∀ y ∈ Q.vertices \ cubeInterior Q, w y ≠ 0 →
      y ∈ Q.lowerFace i ∨ y ∈ Q.upperFace i) :
    ∑ x ∈ cubeInterior Q, w x ≤
      (d : ℝ) * (Q.size : ℝ) * ∑ y ∈ Q.vertices \ cubeInterior Q, w y := by
  classical
  let B : ℝ := (Q.size : ℝ) * ∑ y ∈ Q.vertices \ cubeInterior Q, w y
  have hp (j : Fin d) :
      ∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
        (if x + unit j ∈ cubeInterior Q then 0 else w (x + unit j)) ≤ B := by
    apply sum_cubeFaceBarrier_boundaryNeighbor_le Q i w (unit j)
    · intro x hx
      exact (add_unit_mem_of_mem_cubeInterior Q hx j).1
    · intro x
      rw [add_unit_apply]
      split_ifs <;> omega
    · exact hboundary
    · exact hface
  have hm (j : Fin d) :
      ∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
        (if x - unit j ∈ cubeInterior Q then 0 else w (x - unit j)) ≤ B := by
    have h := sum_cubeFaceBarrier_boundaryNeighbor_le Q i w (-unit j)
      (fun x hx => by simpa [sub_eq_add_neg] using (add_unit_mem_of_mem_cubeInterior Q hx j).2)
      (fun x => by
        simp only [← sub_eq_add_neg, sub_unit_apply]
        split_ifs <;> omega) hboundary hface
    simpa [B, sub_eq_add_neg] using h
  have hpair : ∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
        condLaplacian (constCond fun _ => (1 : ℝ)) (cubeInteriorRestriction Q w) x ≤
      2 * (d : ℝ) * B := by
    calc
      _ = ∑ x ∈ cubeInterior Q, ∑ j : Fin d, cubeFaceBarrier Q i x *
          ((if x + unit j ∈ cubeInterior Q then 0 else w (x + unit j)) +
            (if x - unit j ∈ cubeInterior Q then 0 else w (x - unit j))) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [condLaplacian_cubeInteriorRestriction Q w hharm hx, Finset.mul_sum]
      _ = ∑ j : Fin d, ((∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
            (if x + unit j ∈ cubeInterior Q then 0 else w (x + unit j))) +
          (∑ x ∈ cubeInterior Q, cubeFaceBarrier Q i x *
            (if x - unit j ∈ cubeInterior Q then 0 else w (x - unit j)))) := by
        rw [Finset.sum_comm]
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ ∑ _j : Fin d, (B + B) :=
        Finset.sum_le_sum fun j _ => add_le_add (hp j) (hm j)
      _ = _ := by simp; ring
  have hmass := two_mul_sum_le_cubeFaceBarrier_laplacian Q i w hint
  dsimp [B] at hpair
  nlinarith

/-- Every vertex outside the interior belongs to a coordinate face. -/
theorem exists_face_of_mem_boundary (Q : IntegerCube d) {x : Vertex d}
    (hx : x ∈ Q.vertices \ cubeInterior Q) :
    ∃ i : Fin d, x ∈ Q.lowerFace i ∨ x ∈ Q.upperFace i := by
  classical
  obtain ⟨hxQ, hxI⟩ := Finset.mem_sdiff.mp hx
  have hn : ¬ ∀ i, Q.corner i + 1 ≤ x i ∧ x i + 2 ≤ Q.corner i + Q.size := by
    intro h
    exact hxI (Finset.mem_filter.mpr ⟨hxQ, h⟩)
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hQ := (Q.mem_vertices x).mp hxQ i
  refine ⟨i, ?_⟩
  by_cases hlo : x i = Q.corner i
  · exact Or.inl ((Q.mem_lowerFace i x).mpr ⟨hxQ, hlo⟩)
  · right
    apply (Q.mem_upperFace i x).mpr
    constructor
    · exact hxQ
    · omega

/-- Boundary square data assigned to one of the coordinate face pairs containing the point. -/
noncomputable def cubeFaceSquareData (Q : IntegerCube d) (v : Vertex d → ℝ)
    (i : Fin d) (x : Vertex d) : ℝ := by
  classical
  exact if h : ∃ j : Fin d, x ∈ Q.lowerFace j ∨ x ∈ Q.upperFace j then
    if i = Classical.choose h then v x ^ 2 else 0
  else 0

/-- Nonzero assigned data lie on the corresponding pair of faces. -/
theorem cubeFaceSquareData_mem_faces (Q : IntegerCube d) (v : Vertex d → ℝ)
    (i : Fin d) (x : Vertex d) (hdata : cubeFaceSquareData Q v i x ≠ 0) :
    x ∈ Q.lowerFace i ∨ x ∈ Q.upperFace i := by
  classical
  by_cases h : ∃ j : Fin d, x ∈ Q.lowerFace j ∨ x ∈ Q.upperFace j
  · have hi : i = Classical.choose h := by
      by_contra hi
      simp [cubeFaceSquareData, h, hi] at hdata
    rw [hi]
    exact Classical.choose_spec h
  · simp [cubeFaceSquareData, h] at hdata

/-- The assigned face data add up to the squared datum at every boundary point. -/
theorem sum_cubeFaceSquareData (Q : IntegerCube d) (v : Vertex d → ℝ)
    (x : Vertex d) (hx : ∃ i : Fin d, x ∈ Q.lowerFace i ∨ x ∈ Q.upperFace i) :
    ∑ i : Fin d, cubeFaceSquareData Q v i x = v x ^ 2 := by
  classical
  simp [cubeFaceSquareData, hx]

/-- The harmonic extension of the squared data on a pair of cube faces. -/
noncomputable def cubeFaceSquareSolution (Q : IntegerCube d) (v : Vertex d → ℝ)
    (i : Fin d) : Vertex d → ℝ :=
  dirichletSolution (constCond fun _ => (1 : ℝ)) (cubeInterior Q) (cubeFaceSquareData Q v i)

/-- Each face solution is nonnegative on the cube. -/
theorem cubeFaceSquareSolution_nonneg (hd : 1 ≤ d) (Q : IntegerCube d)
    (v : Vertex d → ℝ) (i : Fin d) (x : Vertex d) :
    0 ≤ cubeFaceSquareSolution Q v i x := by
  classical
  have hdata (y : Vertex d) : 0 ≤ cubeFaceSquareData Q v i y := by
    simp only [cubeFaceSquareData]
    split_ifs <;> positivity
  by_cases hx : x ∈ cubeInterior Q
  · exact dirichletSolution_nonneg hd _ _ (fun y _ => hdata y) hx
  · rw [cubeFaceSquareSolution, dirichletSolution_eq_of_not_mem _ _ _ hx]
    exact hdata x

/-- The face solution is harmonic on the cube interior. -/
theorem cubeFaceSquareSolution_harmonic (hd : 1 ≤ d) (Q : IntegerCube d)
    (v : Vertex d → ℝ) (i : Fin d) : ∀ x ∈ cubeInterior Q,
    condLaplacian (constCond fun _ => (1 : ℝ)) (cubeFaceSquareSolution Q v i) x = 0 := by
  exact condLaplacian_dirichletSolution hd _ (fun _ => by simp [constCond]) _ _

/-- Its interior mass is bounded by the squared boundary data on the face pair. -/
theorem sum_cubeFaceSquareSolution_le (hd : 1 ≤ d) (Q : IntegerCube d)
    (v : Vertex d → ℝ) (i : Fin d) :
    ∑ x ∈ cubeInterior Q, cubeFaceSquareSolution Q v i x ≤
      (d : ℝ) * (Q.size : ℝ) * ∑ y ∈ Q.vertices \ cubeInterior Q, v y ^ 2 := by
  classical
  have h := sum_cubeInterior_le_of_harmonic_on_faces Q i (cubeFaceSquareSolution Q v i)
    (cubeFaceSquareSolution_harmonic hd Q v i)
    (fun x _ => cubeFaceSquareSolution_nonneg hd Q v i x)
    (fun y _ => cubeFaceSquareSolution_nonneg hd Q v i y)
    (fun y hy hne => by
      have hy' := (Finset.mem_sdiff.mp hy).2
      rw [cubeFaceSquareSolution, dirichletSolution_eq_of_not_mem _ _ _ hy'] at hne
      exact cubeFaceSquareData_mem_faces Q v i y hne)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Finset.sum_le_sum
  intro y hy
  have hy' := (Finset.mem_sdiff.mp hy).2
  rw [cubeFaceSquareSolution, dirichletSolution_eq_of_not_mem _ _ _ hy']
  simp only [cubeFaceSquareData]
  split_ifs <;> first | exact le_rfl | exact sq_nonneg _

/-- The unit-conductance Laplacian commutes with finite sums. -/
theorem unit_condLaplacian_sum {α : Type*} (s : Finset α) (f : α → Vertex d → ℝ)
    (x : Vertex d) :
    condLaplacian (constCond fun _ => (1 : ℝ)) (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, condLaplacian (constCond fun _ => (1 : ℝ)) (f a) x := by
  simp only [condLaplacian, constCond, one_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- The squared value of a harmonic function is bounded by the sum of the harmonic
extensions of its squared data on the coordinate face pairs. -/
theorem sq_le_sum_cubeFaceSquareSolution (hd : 1 ≤ d) (Q : IntegerCube d)
    (v : Vertex d → ℝ)
    (hv : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => (1 : ℝ)) v x = 0)
    {x : Vertex d} (hx : x ∈ cubeInterior Q) :
    v x ^ 2 ≤ ∑ i : Fin d, cubeFaceSquareSolution Q v i x := by
  classical
  let W : Vertex d → ℝ := fun y => ∑ i : Fin d, cubeFaceSquareSolution Q v i y
  have hW (y : Vertex d) (hy : y ∈ cubeInterior Q) :
      condLaplacian (constCond fun _ => (1 : ℝ)) W y = 0 := by
    rw [show W = fun z => ∑ i ∈ (Finset.univ : Finset (Fin d)),
      cubeFaceSquareSolution Q v i z from rfl, unit_condLaplacian_sum]
    exact Finset.sum_eq_zero fun i _ => cubeFaceSquareSolution_harmonic hd Q v i y hy
  let f : Vertex d → ℝ := fun y => if y ∈ Q.vertices then v y ^ 2 else 0
  have hdata (y : Vertex d) (hy : y ∉ cubeInterior Q) : W y = f y := by
    have heq : W y = ∑ i : Fin d, cubeFaceSquareData Q v i y := by
      dsimp [W]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact dirichletSolution_eq_of_not_mem _ _ _ hy
    rw [heq]
    by_cases hyQ : y ∈ Q.vertices
    · have hfaces := exists_face_of_mem_boundary Q (Finset.mem_sdiff.mpr ⟨hyQ, hy⟩)
      simpa [f, hyQ] using sum_cubeFaceSquareData Q v y hfaces
    · have hfaces (i : Fin d) : ¬ (y ∈ Q.lowerFace i ∨ y ∈ Q.upperFace i) := by
        intro hi
        rcases hi with hi | hi
        · exact hyQ ((Q.mem_lowerFace i y).mp hi).1
        · exact hyQ ((Q.mem_upperFace i y).mp hi).1
      simp only [f, if_neg hyQ]
      apply Finset.sum_eq_zero
      intro i _
      by_contra hne
      exact hfaces i (cubeFaceSquareData_mem_faces Q v i y hne)
  have hWsol : W = dirichletSolution (constCond fun _ => (1 : ℝ)) (cubeInterior Q) f :=
    eq_dirichletSolution hd _ (fun _ => by simp [constCond]) _ f W hdata hW
  have hw (y : Vertex d) (hy : y ∈ cubeInterior Q) :
      condLaplacian (constCond fun _ => (1 : ℝ))
        (dirichletSolution (constCond fun _ => (1 : ℝ)) (cubeInterior Q) f) y = 0 := by
    rw [← hWsol]
    exact hW y hy
  have h := le_of_unit_condLaplacian_nonpos hd (cubeInterior Q)
    ((fun y => v y ^ 2) - dirichletSolution (constCond fun _ => (1 : ℝ)) (cubeInterior Q) f) 0
    (fun y hy => by
      rw [condLaplacian_sub, hw y hy, sub_zero]
      exact condLaplacian_sq_nonpos_of_eq_zero v (hv y hy))
    (fun y hy j => by
      have hj := add_unit_mem_of_mem_cubeInterior Q hy j
      constructor
      · intro hnot
        simp [dirichletSolution_eq_of_not_mem _ _ _ hnot, f, hj.1]
      · intro hnot
        simp [dirichletSolution_eq_of_not_mem _ _ _ hnot, f, hj.2]) x hx
  rw [← hWsol] at h
  simpa [W] using h

/-- Boundary `L²` propagation for a unit-conductance harmonic function on an integer cube.
Both sides are unnormalized counting sums. The cube has `Q.size` lattice points per side;
`cubeInterior Q` omits the two extreme coordinate slices. -/
theorem sum_sq_cube_le_boundary (hd : 1 ≤ d) (Q : IntegerCube d) (hQ : 3 ≤ Q.size)
    (v : Vertex d → ℝ)
    (hv : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => (1 : ℝ)) v x = 0) :
    ∑ x ∈ Q.vertices, v x ^ 2 ≤
      ((d : ℝ) ^ 2 + 1) * (Q.size : ℝ) *
        ∑ x ∈ Q.vertices \ cubeInterior Q, v x ^ 2 := by
  classical
  let S : ℝ := ∑ x ∈ Q.vertices \ cubeInterior Q, v x ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hsize : (1 : ℝ) ≤ Q.size := by exact_mod_cast (show 1 ≤ Q.size by omega)
  have hint : ∑ x ∈ cubeInterior Q, v x ^ 2 ≤
      (d : ℝ) * ((d : ℝ) * (Q.size : ℝ) * S) := by
    calc
      _ ≤ ∑ x ∈ cubeInterior Q, ∑ i : Fin d, cubeFaceSquareSolution Q v i x :=
        Finset.sum_le_sum fun x hx => sq_le_sum_cubeFaceSquareSolution hd Q v hv hx
      _ = ∑ i : Fin d, ∑ x ∈ cubeInterior Q, cubeFaceSquareSolution Q v i x :=
        Finset.sum_comm
      _ ≤ ∑ _i : Fin d, ((d : ℝ) * (Q.size : ℝ) * S) :=
        Finset.sum_le_sum fun i _ => sum_cubeFaceSquareSolution_le hd Q v i
      _ = _ := by simp
  have hsub : cubeInterior Q ⊆ Q.vertices := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub]
  change S + ∑ x ∈ cubeInterior Q, v x ^ 2 ≤ _
  have hSsize : S ≤ (Q.size : ℝ) * S := by
    nlinarith [mul_nonneg hS (sub_nonneg.mpr hsize)]
  nlinarith

end Rigidity.Dirichlet
