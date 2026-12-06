import PercolationClusterHomogenization.Proofs.Conductance.Ahom
import PercolationClusterHomogenization.Proofs.Percolation.PlanarCriticalBound
import PercolationClusterHomogenization.Proofs.Partition.IntegerCubeLatticeConnected

/-!
# The normalization of the flux pairing and the homogenized matrix at the fully open lattice

This file pins the normalization of the flux pairing of Armstrong and Dario under the corrected
convention (erratum E2): `⟨F, G⟩_U = (1/2) Σ` over ordered pairs, that is, each edge once
(AD18.tex:311–320, consistent with 1798–1805, 1851–1860 and 2684–2694). The library's
`envFlux` and `cubeFluxPairing` use this convention. With it the fully open lattice has `ā = I`
(the flux pairing of line 311, without the factor `1/2`, with the Dirichlet form of line 320
would give `4 I`).

* `envFlux_eq_sum_edges`: the weighted flux counts every edge of `S` once.
* `cubeNu_allOpen`: the exact value of `ν(□_m, ξ)` at the fully open configuration.
* `cubeAhom_one`: the homogenized matrix of the unit library at density one is the identity.
* `envAhom_unitLaw_one`: the same for the weighted library at `λ = 1` and `P₀ = unitLaw 1`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The coordinate of a unit vector. -/
private theorem unit_apply_eq_ite (i j : Fin d) :
    (LatticeProb.unit i : Vertex d) j = if j = i then 1 else 0 := by
  simp only [LatticeProb.unit, Pi.single_apply]

/-- A step of one unit in direction `i` changes `Σ_j p_j z_j` by `p_i`. -/
theorem sum_mul_unit_step (p : Fin d → ℝ) (z : Vertex d) (i : Fin d) :
    ∑ j, p j * ((((z + LatticeProb.unit i) j : ℤ) : ℝ) - ((z j : ℤ) : ℝ)) = p i := by
  have h : ∀ j, ((((z + LatticeProb.unit i) j : ℤ) : ℝ) - ((z j : ℤ) : ℝ)) =
      if j = i then 1 else 0 := by
    intro j
    simp only [Pi.add_apply, unit_apply_eq_ite]
    split_ifs <;> simp
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A sum over the lattice neighbours of `x` in a finite set `S` is the sum over the directions
`i` of the contributions of `x + e_i` and `x - e_i`. -/
theorem sum_adj_eq_sum_unit (S : Finset (Vertex d)) (x : Vertex d) (g : Vertex d → ℝ) :
    ∑ y ∈ S, (if (nearestNeighborGraph d).Adj x y then g y else 0) =
      ∑ i : Fin d, ((if x + LatticeProb.unit i ∈ S then g (x + LatticeProb.unit i) else 0) +
        (if x - LatticeProb.unit i ∈ S then g (x - LatticeProb.unit i) else 0)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin d × Bool → Vertex d, ∀ q, φ q =
      if q.2 then x + LatticeProb.unit q.1 else x - LatticeProb.unit q.1 := ⟨_, fun _ => rfl⟩
  have hR : ∑ i : Fin d, ((if x + LatticeProb.unit i ∈ S then g (x + LatticeProb.unit i) else 0) +
        (if x - LatticeProb.unit i ∈ S then g (x - LatticeProb.unit i) else 0)) =
      ∑ q : Fin d × Bool, if φ q ∈ S then g (φ q) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [hφ, if_true, Bool.false_eq_true, if_false]
  rw [hR, ← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun q _ => φ q) ?_ ?_ ?_ ?_
  · rintro ⟨i, b⟩ hq
    obtain ⟨-, hqS⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_filter.2 ⟨hqS, ?_⟩
    cases b
    · exact ⟨i, Or.inr (by simp [hφ])⟩
    · exact ⟨i, Or.inl (by simp [hφ])⟩
  · rintro ⟨i, b⟩ - ⟨j, c⟩ - h
    have hi := congrFun h i
    have hj := congrFun h j
    simp only [hφ] at hi hj
    cases b <;> cases c <;> simp [unit_apply_eq_ite] at hi hj
    · rw [hi]
    · split_ifs at hi <;> omega
    · split_ifs at hi <;> omega
    · rw [hi]
  · intro y hy
    obtain ⟨hyS, i, hi | hi⟩ := Finset.mem_filter.1 hy
    · subst hi
      exact ⟨(i, true), Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hφ]; exact hyS⟩,
        by simp [hφ]⟩
    · have hy' : y = x - LatticeProb.unit i := eq_sub_of_add_eq hi.symm
      subst hy'
      exact ⟨(i, false), Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hφ]; exact hyS⟩,
        by simp [hφ]⟩
  · intro q _
    rfl

/-- Shifting the summation variable by a lattice vector. -/
private theorem sum_ite_sub_mem_eq (S : Finset (Vertex d)) (e : Vertex d) (K : Vertex d → ℝ) :
    ∑ x ∈ S, (if x - e ∈ S then K x else 0) = ∑ z ∈ S, (if z + e ∈ S then K (z + e) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun z => z + e) (fun x => x - e) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hz2, by simpa using hz1⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hx2, by simpa using hx1⟩
  · intro z _
    simp
  · intro x _
    simp
  · intro z _
    rfl

/-- **The flux counts every edge once** (erratum E2; AD18.tex:311–320 with the factor `1/2` of the
corrected convention, 1798–1805, 1851–1860). The flux pairing `envFlux`, which sums over ordered
pairs with the factor `1/2`, is the sum over the edges `{x, x + e_i}` of `S`, each counted once, of
`p_i a({x, x + e_i}) (v(x + e_i) - v(x))`. -/
theorem envFlux_eq_sum_edges (a : Environment d lam) (S : Finset (Vertex d)) (p : Fin d → ℝ)
    (v : FiniteClusterFun S) :
    envFlux a S p v = ∑ x : ↥S, ∑ i : Fin d,
      (if h : x.1 + LatticeProb.unit i ∈ S then
        p i * edgeConductance a x.1 (x.1 + LatticeProb.unit i) * (v ⟨_, h⟩ - v x) else 0) := by
  obtain ⟨w, hw⟩ : ∃ w : Vertex d → ℝ, ∀ y, w y = if h : y ∈ S then v ⟨y, h⟩ else 0 :=
    ⟨_, fun _ => rfl⟩
  have hvw : ∀ x : ↥S, v x = w x.1 := fun x => by rw [hw, dif_pos x.2]
  -- the right-hand side as a sum over `S`
  have hR : (∑ x : ↥S, ∑ i : Fin d,
      (if h : x.1 + LatticeProb.unit i ∈ S then
        p i * edgeConductance a x.1 (x.1 + LatticeProb.unit i) * (v ⟨_, h⟩ - v x) else 0)) =
      ∑ x ∈ S, ∑ i : Fin d, (if x + LatticeProb.unit i ∈ S then
        p i * edgeConductance a x (x + LatticeProb.unit i) *
          (w (x + LatticeProb.unit i) - w x) else 0) := by
    rw [← Finset.sum_coe_sort S (fun x => ∑ i : Fin d, (if x + LatticeProb.unit i ∈ S then
        p i * edgeConductance a x (x + LatticeProb.unit i) *
          (w (x + LatticeProb.unit i) - w x) else 0))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x.1 + LatticeProb.unit i ∈ S
    · rw [dif_pos h, if_pos h, hvw x, hw (x.1 + LatticeProb.unit i), dif_pos h]
    · rw [dif_neg h, if_neg h]
  -- the pair summand
  obtain ⟨F, hF⟩ : ∃ F : Vertex d → Vertex d → ℝ, ∀ x y, F x y =
      (∑ j, p j * ((x j : ℝ) - (y j : ℝ))) * edgeConductance a x y * (w x - w y) :=
    ⟨_, fun _ _ => rfl⟩
  have hL : envFlux a S p v = (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, F x y := by
    rw [envFlux_apply]
    congr 1
    calc ∑ x : ↥S, ∑ y : ↥S, (∑ j, p j * ((x.1 j : ℝ) - (y.1 j : ℝ))) *
          edgeConductance a x.1 y.1 * (v x - v y)
        = ∑ x : ↥S, ∑ y : ↥S, F x.1 y.1 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hF, hvw x, hvw y]
      _ = ∑ x : ↥S, ∑ y ∈ S, F x.1 y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort S (F x.1)
      _ = ∑ x ∈ S, ∑ y ∈ S, F x y := Finset.sum_coe_sort S (fun x => ∑ y ∈ S, F x y)
  -- the contribution of the two orientations of an edge
  have hF1 : ∀ x i, F x (x + LatticeProb.unit i) =
      p i * edgeConductance a x (x + LatticeProb.unit i) * (w (x + LatticeProb.unit i) - w x) := by
    intro x i
    have e : ∑ j, p j * ((x j : ℝ) - (((x + LatticeProb.unit i) j : ℤ) : ℝ)) = -p i := by
      rw [← sum_mul_unit_step p x i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hF, e]
    ring
  have hF2 : ∀ x i, F (x + LatticeProb.unit i) x =
      p i * edgeConductance a x (x + LatticeProb.unit i) * (w (x + LatticeProb.unit i) - w x) := by
    intro x i
    rw [hF, sum_mul_unit_step p x i, edgeConductance_symm a (x + LatticeProb.unit i) x]
  have hrow : ∀ x : Vertex d, ∑ y ∈ S, F x y =
      ∑ i : Fin d, ((if x + LatticeProb.unit i ∈ S then
        p i * edgeConductance a x (x + LatticeProb.unit i) *
          (w (x + LatticeProb.unit i) - w x) else 0) +
        (if x - LatticeProb.unit i ∈ S then F x (x - LatticeProb.unit i) else 0)) := by
    intro x
    have h1 : ∑ y ∈ S, F x y =
        ∑ y ∈ S, (if (nearestNeighborGraph d).Adj x y then F x y else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : (nearestNeighborGraph d).Adj x y
      · rw [if_pos h]
      · rw [if_neg h, hF, edgeConductance_eq_zero_of_not_adj a h]
        ring
    rw [h1, sum_adj_eq_sum_unit S x (F x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF1]
  have hshift : ∀ i : Fin d, ∑ x ∈ S, (if x - LatticeProb.unit i ∈ S then
      F x (x - LatticeProb.unit i) else 0) = ∑ x ∈ S, (if x + LatticeProb.unit i ∈ S then
        p i * edgeConductance a x (x + LatticeProb.unit i) *
          (w (x + LatticeProb.unit i) - w x) else 0) := by
    intro i
    rw [sum_ite_sub_mem_eq S (LatticeProb.unit i) (fun x => F x (x - LatticeProb.unit i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [add_sub_cancel_right]
    rw [hF2]
  rw [hL, hR]
  simp only [hrow, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x i => if x - LatticeProb.unit i ∈ S then
    F x (x - LatticeProb.unit i) else 0)]
  simp only [hshift]
  rw [Finset.sum_comm (f := fun i x => if x + LatticeProb.unit i ∈ S then
    p i * edgeConductance a x (x + LatticeProb.unit i) *
      (w (x + LatticeProb.unit i) - w x) else 0)]
  ring

/-- At the fully open configuration the crossing cluster of a triadic cube is the whole cube. -/
theorem crossingClusterVertices_allOpen (U : TriadicCube d) :
    crossingClusterVertices (allOpen d) U = U.toIntegerCube.vertices := by
  ext x
  rw [mem_crossingClusterVertices]
  constructor
  · intro hx
    exact (U.mem_toIntegerCube_vertices x).2 (U.crossingCluster_subset _ hx)
  · intro hx
    have hxB : x ∈ U.vertices := (U.mem_toIntegerCube_vertices x).1 hx
    have hsize : (0 : ℤ) < (U.toIntegerCube.size : ℤ) := by
      change (0 : ℤ) < ((3 ^ U.scale : ℕ) : ℤ)
      positivity
    have hset : ∀ z, z ∈ U.vertices ↔ z ∈ latticeRectangle U.toIntegerCube.corner
        (fun i => U.toIntegerCube.corner i + (U.toIntegerCube.size : ℤ)) := fun z => by
      rw [← U.mem_toIntegerCube_vertices z, IntegerCube.mem_vertices]
      rfl
    have hreach : ∀ y ∈ U.vertices, (openIn (allOpen d) U.vertices).Reachable x y := by
      intro y hy
      have h := reachable_allOpen_latticeRectangle U.toIntegerCube.corner
        (fun i => U.toIntegerCube.corner i + (U.toIntegerCube.size : ℤ))
        ((hset x).1 hxB) ((hset y).1 hy)
      have hU : U.vertices = latticeRectangle U.toIntegerCube.corner
          (fun i => U.toIntegerCube.corner i + (U.toIntegerCube.size : ℤ)) :=
        Set.ext hset
      rwa [hU]
    have hc : U.toIntegerCube.corner ∈ U.toIntegerCube.vertices :=
      (IntegerCube.mem_vertices _ _).2 fun i => ⟨le_rfl, by omega⟩
    have ht : (fun i => U.toIntegerCube.corner i + (U.toIntegerCube.size : ℤ) - 1) ∈
        U.toIntegerCube.vertices :=
      (IntegerCube.mem_vertices _ _).2 fun i => ⟨by omega, by omega⟩
    refine ⟨x, ⟨hxB, fun i => ⟨⟨U.toIntegerCube.corner, (U.mem_toIntegerCube_vertices _).1 hc,
      Finset.mem_coe.2 ((IntegerCube.mem_lowerFace _ _ _).2 ⟨hc, rfl⟩),
      hreach _ ((U.mem_toIntegerCube_vertices _).1 hc)⟩,
      ⟨_, (U.mem_toIntegerCube_vertices _).1 ht,
      Finset.mem_coe.2 ((IntegerCube.mem_upperFace _ _ _).2 ⟨ht, by omega⟩),
      hreach _ ((U.mem_toIntegerCube_vertices _).1 ht)⟩⟩⟩, SimpleGraph.Reachable.refl _⟩

/-- A unit step in direction `i` changes the affine function `x ↦ ξ · x` by `ξ_i`. -/
theorem sum_mul_add_unit (ξ : Fin d → ℝ) (z : Vertex d) (i : Fin d) :
    ∑ j, ξ j * (((z + LatticeProb.unit i) j : ℤ) : ℝ) = ∑ j, ξ j * ((z j : ℤ) : ℝ) + ξ i := by
  have h := sum_mul_unit_step ξ z i
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  linarith

/-- At the fully open configuration the affine function `x ↦ ξ · x` is harmonic at every vertex
of the lattice interior of the cube. -/
theorem cubeClusterAffine_mem_cubeHarmonic_allOpen (U : TriadicCube d) (ξ : Fin d → ℝ) :
    cubeClusterAffine (allOpen d) U ξ ∈ cubeHarmonic (allOpen d) U := by
  rw [mem_cubeHarmonic]
  intro x hx
  have hC : ∀ y, y ∈ crossingClusterVertices (allOpen d) U ↔ y ∈ U.vertices := fun y => by
    rw [crossingClusterVertices_allOpen, U.mem_toIntegerCube_vertices]
  rw [cubeLaplacianAt_apply, openGraph_allOpen]
  have h1 : ∑ y : ↥(crossingClusterVertices (allOpen d) U),
      (if (nearestNeighborGraph d).Adj x.1 y.1 then
        cubeClusterAffine (allOpen d) U ξ y - cubeClusterAffine (allOpen d) U ξ x else 0) =
      ∑ y ∈ crossingClusterVertices (allOpen d) U,
      (if (nearestNeighborGraph d).Adj x.1 y then
        (∑ j, ξ j * ((y j : ℤ) : ℝ)) - ∑ j, ξ j * ((x.1 j : ℤ) : ℝ) else 0) :=
    Finset.sum_coe_sort (crossingClusterVertices (allOpen d) U) (fun y =>
      if (nearestNeighborGraph d).Adj x.1 y then
        (∑ j, ξ j * ((y j : ℤ) : ℝ)) - ∑ j, ξ j * ((x.1 j : ℤ) : ℝ) else 0)
  rw [h1, sum_adj_eq_sum_unit]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp : x.1 + LatticeProb.unit i ∈ crossingClusterVertices (allOpen d) U :=
    (hC _).2 (hx _ ⟨i, Or.inl rfl⟩)
  have hm : x.1 - LatticeProb.unit i ∈ crossingClusterVertices (allOpen d) U :=
    (hC _).2 (hx _ ⟨i, Or.inr (sub_add_cancel _ _).symm⟩)
  rw [if_pos hp, if_pos hm, sum_mul_add_unit]
  have h2 := sum_mul_add_unit ξ (x.1 - LatticeProb.unit i) i
  rw [sub_add_cancel] at h2
  linarith

/-- The number of vertices `x` of an integer cube such that `x + e_i` also lies in it. -/
theorem card_filter_add_unit_mem (Q : IntegerCube d) (i : Fin d) :
    (Q.vertices.filter fun x => x + LatticeProb.unit i ∈ Q.vertices).card =
      (Q.size - 1) * Q.size ^ (d - 1) := by
  have hset : Q.vertices.filter (fun x => x + LatticeProb.unit i ∈ Q.vertices) =
      Fintype.piFinset fun j => Finset.Ico (Q.corner j)
        (Q.corner j + (Q.size : ℤ) - if j = i then 1 else 0) := by
    ext x
    simp only [Finset.mem_filter, IntegerCube.mem_vertices, Fintype.mem_piFinset, Finset.mem_Ico,
      Pi.add_apply, unit_apply_eq_ite]
    constructor
    · rintro ⟨h1, h2⟩ j
      have a := h1 j
      have b := h2 j
      split_ifs at b ⊢ <;> omega
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> have a := h j <;> split_ifs at a ⊢ <;> omega
  rw [hset, Fintype.card_piFinset]
  have hprod : ∀ j : Fin d, (Finset.Ico (Q.corner j)
      (Q.corner j + (Q.size : ℤ) - if j = i then 1 else 0)).card =
      if j = i then Q.size - 1 else Q.size := by
    intro j
    rw [Int.card_Ico]
    split_ifs <;> omega
  rw [Finset.prod_congr rfl fun j _ => hprod j,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl,
    Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- The energy of the affine function `x ↦ ξ · x` on the cube at the fully open configuration:
`Σ_i ξ_i² #{x ∈ □ : x + e_i ∈ □}`, each edge of the cube counted once. -/
theorem cubeForm_cubeClusterAffine_allOpen (U : TriadicCube d) (ξ : Fin d → ℝ) :
    cubeForm (allOpen d) U (cubeClusterAffine (allOpen d) U ξ) (cubeClusterAffine (allOpen d) U ξ) =
      ∑ i, ξ i ^ 2 * ((U.toIntegerCube.size - 1) * U.toIntegerCube.size ^ (d - 1) : ℕ) := by
  obtain ⟨V, hV⟩ : ∃ V, V = U.toIntegerCube.vertices := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Vertex d → ℝ, ∀ y, ℓ y = ∑ j, ξ j * ((y j : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ z i, ℓ (z + LatticeProb.unit i) = ℓ z + ξ i := fun z i => by
    rw [hℓ, hℓ, sum_mul_add_unit]
  have hterm : ∀ (x y : ↥(crossingClusterVertices (allOpen d) U)),
      cubeFormTerm (allOpen d) (cubeClusterAffine (allOpen d) U ξ)
        (cubeClusterAffine (allOpen d) U ξ) x y =
      if (nearestNeighborGraph d).Adj x.1 y.1 then (ℓ x.1 - ℓ y.1) * (ℓ x.1 - ℓ y.1) else 0 := by
    intro x y
    simp only [cubeFormTerm, openGraph_allOpen, cubeClusterAffine, hℓ]
  rw [cubeForm_apply]
  simp only [hterm]
  have h2 : ∑ x : ↥(crossingClusterVertices (allOpen d) U),
      ∑ y : ↥(crossingClusterVertices (allOpen d) U),
        (if (nearestNeighborGraph d).Adj x.1 y.1 then (ℓ x.1 - ℓ y.1) * (ℓ x.1 - ℓ y.1) else 0) =
      ∑ x ∈ V, ∑ y ∈ V,
        (if (nearestNeighborGraph d).Adj x y then (ℓ x - ℓ y) * (ℓ x - ℓ y) else 0) := by
    rw [hV, ← crossingClusterVertices_allOpen U]
    calc _ = ∑ x : ↥(crossingClusterVertices (allOpen d) U),
          ∑ y ∈ crossingClusterVertices (allOpen d) U,
          (if (nearestNeighborGraph d).Adj x.1 y then (ℓ x.1 - ℓ y) * (ℓ x.1 - ℓ y) else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_coe_sort _
            (fun y => if (nearestNeighborGraph d).Adj x.1 y then
              (ℓ x.1 - ℓ y) * (ℓ x.1 - ℓ y) else 0)
      _ = _ := Finset.sum_coe_sort _ (fun x => ∑ y ∈ crossingClusterVertices (allOpen d) U,
          (if (nearestNeighborGraph d).Adj x y then (ℓ x - ℓ y) * (ℓ x - ℓ y) else 0))
  rw [h2]
  have h3 : ∀ x ∈ V, ∑ y ∈ V,
        (if (nearestNeighborGraph d).Adj x y then (ℓ x - ℓ y) * (ℓ x - ℓ y) else 0) =
      ∑ i : Fin d, ((if x + LatticeProb.unit i ∈ V then ξ i ^ 2 else 0) +
        (if x - LatticeProb.unit i ∈ V then ξ i ^ 2 else 0)) := by
    intro x _
    rw [sum_adj_eq_sum_unit V x (fun y => (ℓ x - ℓ y) * (ℓ x - ℓ y))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (ℓ x - ℓ (x + LatticeProb.unit i)) * (ℓ x - ℓ (x + LatticeProb.unit i)) =
        ξ i ^ 2 := by
      rw [hstep]
      ring
    have e2 : (ℓ x - ℓ (x - LatticeProb.unit i)) * (ℓ x - ℓ (x - LatticeProb.unit i)) =
        ξ i ^ 2 := by
      have := hstep (x - LatticeProb.unit i) i
      rw [sub_add_cancel] at this
      rw [this]
      ring
    rw [e1, e2]
  have h4 : ∀ i : Fin d, ∑ x ∈ V, ((if x + LatticeProb.unit i ∈ V then ξ i ^ 2 else 0) +
      (if x - LatticeProb.unit i ∈ V then ξ i ^ 2 else 0)) =
      2 * (ξ i ^ 2 * ((U.toIntegerCube.size - 1) * U.toIntegerCube.size ^ (d - 1) : ℕ)) := by
    intro i
    rw [Finset.sum_add_distrib, sum_ite_sub_mem_eq V (LatticeProb.unit i) (fun _ => ξ i ^ 2),
      ← two_mul, ← Finset.sum_filter, Finset.sum_const, hV, card_filter_add_unit_mem,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_comm, Finset.sum_congr rfl fun i _ => h4 i,
    ← Finset.mul_sum]
  ring

/-- If the affine function `x ↦ ξ · x` is harmonic, it is the maximizer of `ν(U, ξ)`, and
`ν(U, ξ) |U| = B(ℓ, ℓ) / 2` (AD18.tex:1851–1860). -/
theorem cubeNu_eq_of_cubeClusterAffine_mem {ω : Configuration d} {U : TriadicCube d}
    (ξ : Fin d → ℝ) (hℓ : cubeClusterAffine ω U ξ ∈ cubeHarmonic ω U) :
    cubeNu ω U ξ = cubeForm ω U (cubeClusterAffine ω U ξ) (cubeClusterAffine ω U ξ) / 2 /
      U.latticeVolume := by
  obtain ⟨v, hv, hvar, hν⟩ := exists_cubeNu_maximizer (ω := ω) (U := U) ξ
  have e1 : cubeForm ω U v v =
      cubeForm ω U (cubeClusterAffine ω U ξ) (cubeClusterAffine ω U ξ) :=
    calc cubeForm ω U v v = cubeFluxPairing ω U ξ v := hvar v hv
      _ = cubeForm ω U v (cubeClusterAffine ω U ξ) := cubeFluxPairing_eq_cubeForm ξ v
      _ = cubeForm ω U (cubeClusterAffine ω U ξ) v := cubeForm_symm _ _
      _ = cubeFluxPairing ω U ξ (cubeClusterAffine ω U ξ) := hvar _ hℓ
      _ = _ := cubeFluxPairing_eq_cubeForm ξ _
  rw [hν, ← hvar v hv, e1]
  ring

/-- **The cell problem at the fully open lattice** (AD18.tex:1851–1860, with the corrected flux
convention of AD18.tex:311–320). On the fully open configuration, `ν(□_m, ξ)` is
`(1 - 3^{-m}) |ξ|² / 2`: the affine function `x ↦ ξ · x` solves the cell problem, and its energy
counts each of the `3^{m(d-1)} (3^m - 1)` edges of `□_m` in each direction once. -/
theorem cubeNu_allOpen (m : ℕ) (ξ : Fin d → ℝ) :
    cubeNu (allOpen d) (⟨m, 0⟩ : TriadicCube d) ξ = (1 - 1 / 3 ^ m) * (∑ i, ξ i ^ 2) / 2 := by
  have hsize : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size = 3 ^ m := rfl
  have hvol : (⟨m, 0⟩ : TriadicCube d).latticeVolume = ((3 : ℝ) ^ m) ^ d := rfl
  rw [cubeNu_eq_of_cubeClusterAffine_mem ξ (cubeClusterAffine_mem_cubeHarmonic_allOpen _ ξ),
    cubeForm_cubeClusterAffine_allOpen, hsize, hvol]
  have hN : ∀ i : Fin d, (((3 ^ m - 1) * (3 ^ m) ^ (d - 1) : ℕ) : ℝ) =
      (1 - 1 / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ d := by
    intro i
    have hpow : ((3 : ℝ) ^ m) ^ d = ((3 : ℝ) ^ m) ^ (d - 1) * (3 : ℝ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (Fin.pos i)]
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    push_cast [Nat.cast_sub h1]
    rw [hpow]
    field_simp
  rw [Finset.sum_congr rfl fun i _ => by rw [hN i], ← Finset.sum_mul]
  have h3 : ((3 : ℝ) ^ m) ^ d ≠ 0 := by positivity
  field_simp

/-- At density one the expectation `E[ν(□_m, ξ)]` is the value at the fully open configuration. -/
theorem cubeNuMean_one (m : ℕ) (ξ : Fin d → ℝ) :
    cubeNuMean (d := d) 1 m ξ = cubeNu (allOpen d) (⟨m, 0⟩ : TriadicCube d) ξ := by
  rw [cubeNuMean, latticeBondLaw_one,
    integral_dirac' _ _ (measurable_cubeNu (d := d) ⟨m, 0⟩ ξ).stronglyMeasurable]

/-- At density one the limit of `E[ν(□_m, ξ)]` is `|ξ|² / 2`. -/
theorem cubeNuLimit_one (ξ : Fin d → ℝ) : cubeNuLimit (d := d) 1 ξ = (∑ i, ξ i ^ 2) / 2 := by
  have h3 : Tendsto (fun m : ℕ => ((1 : ℝ) / 3) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h : Tendsto (fun m : ℕ => cubeNuMean (d := d) 1 m ξ) atTop (𝓝 ((∑ i, ξ i ^ 2) / 2)) := by
    have h4 : Tendsto (fun m : ℕ => (1 - ((1 : ℝ) / 3) ^ m) * (∑ i, ξ i ^ 2) / 2) atTop
        (𝓝 ((1 - 0) * (∑ i, ξ i ^ 2) / 2)) :=
      (((tendsto_const_nhds.sub h3).mul_const _).div_const _)
    rw [sub_zero, one_mul] at h4
    refine h4.congr fun m => ?_
    rw [cubeNuMean_one, cubeNu_allOpen, one_div_pow]
  exact h.limUnder_eq

/-- **The homogenized matrix at the fully open lattice is the identity** (AD18.tex:2684–2694 and
1851–1860, with the corrected flux convention of AD18.tex:311–320: with the flux pairing of
line 311, without the factor `1/2`, and the Dirichlet form of line 320, the matrix would be
`4 I`). -/
theorem cubeAhom_one : cubeAhom (d := d) (1 : unitInterval) = 1 := by
  ext i j
  simp only [cubeAhom, cubeNuLimit_one]
  have hsq : ∀ u v : Fin d → ℝ, ∑ k, (u + v) k ^ 2 =
      ∑ k, u k ^ 2 + ∑ k, v k ^ 2 + 2 * ∑ k, u k * v k := fun u v => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Pi.add_apply]
      ring
  have h1 : ∀ i : Fin d, ∑ k, (Pi.single i (1 : ℝ) : Fin d → ℝ) k ^ 2 = 1 := fun i => by
    simp [Pi.single_apply]
  have h2 : ∑ k, (Pi.single i (1 : ℝ) : Fin d → ℝ) k * (Pi.single j (1 : ℝ) : Fin d → ℝ) k =
      if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h
      simp [Pi.single_apply]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        simp [Ne.symm h]
      · simp [Pi.single_apply, hk]
  rw [hsq, h1, h1, h2, Matrix.one_apply]
  split_ifs <;> ring

/-- **The weighted homogenized matrix at the fully open lattice is the identity.** At `λ = 1` and
`P₀ = unitLaw 1` (every conductance equal to one, which is supercritical in every dimension
`d ≥ 2`), `ā = I` (AD18.tex:2684–2694, with the corrected flux convention of AD18.tex:311–320). -/
theorem envAhom_unitLaw_one [NeZero d] (hd : 2 ≤ d) :
    envAhom (sourceAssumptions_unitLaw hd (p := 1)
      (by simpa using criticalProbability_lt_one d hd)) = 1 := by
  have h1 : criticalProbability d < ((1 : unitInterval) : ℝ) := by
    simpa using criticalProbability_lt_one d hd
  exact (envAhom_unitLaw hd h1).trans cubeAhom_one

end Rigidity.Conductance
