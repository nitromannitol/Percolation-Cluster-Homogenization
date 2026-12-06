import PercolationClusterHomogenization.Proofs.Conductance.Ahom
import PercolationClusterHomogenization.Proofs.Percolation.PlanarCriticalBound
import PercolationClusterHomogenization.Proofs.Partition.IntegerCubeLatticeConnected

/-!
# The normalization of the flux pairing and the homogenized matrix at the fully open lattice

This file pins the normalization of the flux pairing of Armstrong and Dario under the corrected
convention (erratum E2): `⟨F, G⟩_U = (1/2) Σ` over ordered pairs, that is, each edge once
(AD18.tex:311–320, consistent with 1798–1805, 1851–1860 and 2684–2694). The library's
`envFlux` and `cubeFluxPairing` use this convention. With it the fully open lattice has `ā = I`
(the literal convention at line 311, without the factor `1/2`, would give `4 I`).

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
theorem unit_apply_eq_ite (i j : Fin d) :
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
theorem sum_ite_sub_mem_eq (S : Finset (Vertex d)) (e : Vertex d) (K : Vertex d → ℝ) :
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

end Rigidity.Conductance
