import PercolationClusterHomogenization.Proofs.Dirichlet.LayerEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.PatchingEstimates
import PercolationClusterHomogenization.Proofs.Partition.LambdaClosure

/-!
# Zero-trace boundary layer estimates

A zero trace and one-dimensional telescoping control the mass in a cube's boundary layer by
local lattice gradients.
-/

open Finset LatticeProb LatticeHC
open scoped Classical

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-- A finite family of translated segments is controlled by the energy on a set containing the
nonzero edge increments. -/
theorem sum_sq_le_of_zero_shifted_segments (A B : Finset (Vertex d)) (f : Vertex d → ℝ)
    (i : Fin d) (r : ℕ) (v : Vertex d)
    (hzero : ∀ x ∈ A, f x ^ 2 ≤ (f (x + v + (r : ℤ) • unit i) - f (x + v)) ^ 2)
    (hsupport : ∀ x ∈ A, ∀ t < r,
      f (x + v + (t : ℤ) • unit i + unit i) ≠ f (x + v + (t : ℤ) • unit i) →
        x + v + (t : ℤ) • unit i ∈ B) :
    ∑ x ∈ A, f x ^ 2 ≤ (r : ℝ) ^ 2 *
      ∑ z ∈ B, (f (z + unit i) - f z) ^ 2 := by
  classical
  let F : Vertex d → ℝ := fun z => (f (z + unit i) - f z) ^ 2
  have htrans : ∀ t < r, ∑ x ∈ A, F (x + v + (t : ℤ) • unit i) ≤ ∑ z ∈ B, F z := by
    intro t ht
    let T := A.map (addRightEmbedding (v + (t : ℤ) • unit i))
    have hT : ∀ z ∈ T, z ∉ B → F z = 0 := by
      intro z hz hzB
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      change x + (v + (t : ℤ) • unit i) ∉ B at hzB
      have hx' : f (x + v + (t : ℤ) • unit i + unit i) =
          f (x + v + (t : ℤ) • unit i) := by
        by_contra h
        exact hzB (by simpa only [add_assoc] using hsupport x hx t ht h)
      change (f (x + (v + (t : ℤ) • unit i) + unit i) -
        f (x + (v + (t : ℤ) • unit i))) ^ 2 = 0
      rw [← add_assoc, hx', sub_self]
      norm_num
    calc ∑ x ∈ A, F (x + v + (t : ℤ) • unit i) = ∑ z ∈ T, F z := by
          rw [Finset.sum_map]
          simp only [addRightEmbedding_apply, add_assoc]
      _ = ∑ z ∈ T ∩ B, F z := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left ?_
          intro z hz hnot
          exact hT z hz (fun hzB => hnot (Finset.mem_inter.2 ⟨hz, hzB⟩))
      _ ≤ ∑ z ∈ B, F z := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun z _ _ => sq_nonneg _
  have hpoint : ∀ x ∈ A, f x ^ 2 ≤ (r : ℝ) *
      ∑ t ∈ Finset.range r, F (x + v + (t : ℤ) • unit i) := by
    intro x hx
    have h := abs_sub_rpow_le_line f (x + v) i r (s := 2) (by norm_num)
    simp only [Real.rpow_two, sq_abs, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
    exact (hzero x hx).trans h
  calc ∑ x ∈ A, f x ^ 2 ≤ ∑ x ∈ A, (r : ℝ) *
        ∑ t ∈ Finset.range r, F (x + v + (t : ℤ) • unit i) := Finset.sum_le_sum hpoint
    _ = (r : ℝ) * ∑ t ∈ Finset.range r, ∑ x ∈ A,
        F (x + v + (t : ℤ) • unit i) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (r : ℝ) * ∑ _t ∈ Finset.range r, ∑ z ∈ B, F z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => htrans t (Finset.mem_range.1 ht))
          (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The lower coordinate slab is controlled by gradients starting in the boundary layer. -/
theorem sum_sq_lower_slab_le (Q : IntegerCube d) (r : ℕ) (f : Vertex d → ℝ)
    (hf : ∀ x, x ∉ cubeInterior Q → f x = 0) (i : Fin d) :
    ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + r), f x ^ 2 ≤
      (r : ℝ) ^ 2 * ∑ z ∈ cubeLayer Q r, (f (z + unit i) - f z) ^ 2 := by
  classical
  let A := Q.vertices.filter (fun x => x i < Q.corner i + r)
  let v : Vertex d := -(r : ℤ) • unit i
  apply sum_sq_le_of_zero_shifted_segments A (cubeLayer Q r) f i r v
  · intro x hx
    have hxlow := (Finset.mem_filter.1 hx).2
    have hy : (x + v) i < Q.corner i := by
      dsimp [v, unit]
      simp only [Pi.single_eq_same, mul_one]
      omega
    have hnot : x + v ∉ cubeInterior Q := by
      intro h
      have h' := (Finset.mem_filter.1 h).2 i
      omega
    have he : x + v + (r : ℤ) • unit i = x := by
      dsimp [v]
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    rw [he, hf _ hnot, sub_zero]
  · intro x hx t ht hne
    let z := x + v + (t : ℤ) • unit i
    change z ∈ cubeLayer Q r
    have hxQ := (Finset.mem_filter.1 hx).1
    have hxlow := (Finset.mem_filter.1 hx).2
    have hxcoord := (IntegerCube.mem_vertices Q x).1 hxQ
    have hzi : z i = x i - r + t := by
      dsimp [z, v, unit]
      simp only [Pi.single_eq_same, mul_one]
      omega
    have hzj : ∀ j : Fin d, j ≠ i → z j = x j := by
      intro j hji
      simp [z, v, unit, hji]
    by_cases hzQ : z ∈ Q.vertices
    · refine Finset.mem_filter.2 ⟨hzQ, i, Or.inl ?_⟩
      omega
    · have hzlow : z i < Q.corner i := by
        by_contra hn
        have hzmem : z ∈ Q.vertices := by
          rw [IntegerCube.mem_vertices]
          intro j
          by_cases hji : j = i
          · subst j
            have := hxcoord i
            omega
          · rw [hzj j hji]
            exact hxcoord j
        exact hzQ hzmem
      have hz0 : z ∉ cubeInterior Q := by
        intro h
        have h' := (Finset.mem_filter.1 h).2 i
        omega
      have hz1 : z + unit i ∉ cubeInterior Q := by
        intro h
        have h' := (Finset.mem_filter.1 h).2 i
        have he : (z + unit i) i = z i + 1 := by simp [unit]
        omega
      exact False.elim (hne (by change f (z + unit i) = f z; rw [hf _ hz1, hf _ hz0]))

/-- The upper coordinate slab is controlled by gradients starting in the boundary layer. -/
theorem sum_sq_upper_slab_le (Q : IntegerCube d) (r : ℕ) (f : Vertex d → ℝ)
    (hf : ∀ x, x ∉ cubeInterior Q → f x = 0) (i : Fin d) :
    ∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + r), f x ^ 2 ≤
      (r : ℝ) ^ 2 * ∑ z ∈ cubeLayer Q r, (f (z + unit i) - f z) ^ 2 := by
  classical
  let A := Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + r)
  apply sum_sq_le_of_zero_shifted_segments A (cubeLayer Q r) f i r 0
  · intro x hx
    have hxhigh := (Finset.mem_filter.1 hx).2
    have hy : (x + (r : ℤ) • unit i) i ≥ Q.corner i + Q.size := by
      simp only [Pi.add_apply, Pi.smul_apply, unit, Pi.single_eq_same, smul_eq_mul, mul_one]
      omega
    have hnot : x + (r : ℤ) • unit i ∉ cubeInterior Q := by
      intro h
      have h' := (Finset.mem_filter.1 h).2 i
      omega
    simp only [add_zero, hf _ hnot, zero_sub, neg_sq, le_refl]
  · intro x hx t ht hne
    simp only [add_zero] at hne ⊢
    let z := x + (t : ℤ) • unit i
    change z ∈ cubeLayer Q r
    have hxQ := (Finset.mem_filter.1 hx).1
    have hxhigh := (Finset.mem_filter.1 hx).2
    have hxcoord := (IntegerCube.mem_vertices Q x).1 hxQ
    have hzi : z i = x i + t := by
      dsimp [z, unit]
      simp only [Pi.single_eq_same, mul_one]
    have hzj : ∀ j : Fin d, j ≠ i → z j = x j := by
      intro j hji
      simp [z, unit, hji]
    by_cases hzQ : z ∈ Q.vertices
    · refine Finset.mem_filter.2 ⟨hzQ, i, Or.inr ?_⟩
      omega
    · have hzhigh : Q.corner i + Q.size ≤ z i := by
        by_contra hn
        have hzmem : z ∈ Q.vertices := by
          rw [IntegerCube.mem_vertices]
          intro j
          by_cases hji : j = i
          · subst j
            have := hxcoord i
            omega
          · rw [hzj j hji]
            exact hxcoord j
        exact hzQ hzmem
      have hz0 : z ∉ cubeInterior Q := by
        intro h
        have h' := (Finset.mem_filter.1 h).2 i
        omega
      have hz1 : z + unit i ∉ cubeInterior Q := by
        intro h
        have h' := (Finset.mem_filter.1 h).2 i
        have he : (z + unit i) i = z i + 1 := by simp [unit]
        omega
      exact False.elim (hne (by change f (z + unit i) = f z; rw [hf _ hz1, hf _ hz0]))


/-- A function with zero cube-boundary trace has its boundary-layer mass controlled by the
lattice gradient on the same layer. -/
theorem sum_sq_cubeLayer_le_of_zero_trace (Q : IntegerCube d) (r : ℕ) (f : Vertex d → ℝ)
    (hf : ∀ x, x ∉ cubeInterior Q → f x = 0) :
    ∑ x ∈ cubeLayer Q r, f x ^ 2 ≤
      2 * d * (r : ℝ) ^ 2 * ∑ x ∈ cubeLayer Q r, ∑ j : Fin d,
        (f (x + unit j) - f x) ^ 2 := by
  classical
  let slabs : (Fin d ⊕ Fin d) → Finset (Vertex d)
    | Sum.inl i => Q.vertices.filter (fun x => x i < Q.corner i + r)
    | Sum.inr i => Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + r)
  let G : ℝ := ∑ x ∈ cubeLayer Q r, ∑ j : Fin d, (f (x + unit j) - f x) ^ 2
  have hdir : ∀ i : Fin d, ∑ z ∈ cubeLayer Q r, (f (z + unit i) - f z) ^ 2 ≤ G := by
    intro i
    apply Finset.sum_le_sum
    intro z _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (f (z + unit j) - f z)) (Finset.mem_univ i)
  have hcover : cubeLayer Q r ⊆ (Finset.univ : Finset (Fin d ⊕ Fin d)).biUnion slabs := by
    intro x hx
    obtain ⟨hxQ, i, hlow | hhigh⟩ := Finset.mem_filter.1 hx
    · exact Finset.mem_biUnion.2 ⟨Sum.inl i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hxQ, hlow⟩⟩
    · exact Finset.mem_biUnion.2 ⟨Sum.inr i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hxQ, hhigh⟩⟩
  have hslab : ∀ a : Fin d ⊕ Fin d, ∑ x ∈ slabs a, f x ^ 2 ≤ (r : ℝ) ^ 2 * G := by
    intro a
    cases a with
    | inl i =>
      change (∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + r), f x ^ 2) ≤ _
      exact (sum_sq_lower_slab_le Q r f hf i).trans
        (mul_le_mul_of_nonneg_left (hdir i) (sq_nonneg _))
    | inr i =>
      change (∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + r), f x ^ 2) ≤ _
      exact (sum_sq_upper_slab_le Q r f hf i).trans
        (mul_le_mul_of_nonneg_left (hdir i) (sq_nonneg _))
  calc ∑ x ∈ cubeLayer Q r, f x ^ 2 ≤
      ∑ x ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)).biUnion slabs, f x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => sq_nonneg _
    _ ≤ ∑ a : Fin d ⊕ Fin d, ∑ x ∈ slabs a, f x ^ 2 :=
      sum_biUnion_le_sum_of_nonneg _ _ _ (fun _ => sq_nonneg _)
    _ ≤ ∑ _a : Fin d ⊕ Fin d, (r : ℝ) ^ 2 * G := Finset.sum_le_sum fun a _ => hslab a
    _ = 2 * d * (r : ℝ) ^ 2 * G := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add]
      ring


end Rigidity.Dirichlet
