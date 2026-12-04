import PercolationClusterHomogenization.Proofs.Dirichlet.LayerEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.BoundaryData

/-!
# A Poincaré inequality in the boundary layers of a lattice cube

Let `e` vanish off the interior `cubeInterior Q` of an integer cube `Q` (its points off the two
extreme slices in every direction). For `x ∈ Q` within `R` lattice steps of the lower face in the
direction `i`, `e(x)` is the sum of the `R` differences `e(y + eᵢ) − e(y)` along the segment from
`x − R eᵢ` (where `e` vanishes) to `x`; by Cauchy–Schwarz `e(x)² ≤ R Σ_t (∇ᵢe)²`, and the shifts
`x ↦ x − (t + 1) eᵢ` are injective. With the same argument at the upper faces,
`Σ_{cubeLayer Q R} e² ≤ 2 R² Σ_{y ∈ Q} Σ_j (e(y + e_j) − e(y))²`.
-/

open Finset LatticeProb LatticeHC

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-- Shifted sums of a nonnegative function vanishing off a finite set `S` are dominated by its
sum over `S`. -/
theorem sum_comp_add_le_of_nonneg {A S : Finset (Vertex d)} (g : Vertex d → ℝ)
    (hg : ∀ y, 0 ≤ g y) (hgS : ∀ y, y ∉ S → g y = 0) (v : Vertex d) :
    ∑ x ∈ A, g (x + v) ≤ ∑ y ∈ S, g y := by
  classical
  calc ∑ x ∈ A, g (x + v) = ∑ x ∈ A.filter (fun x => x + v ∈ S), g (x + v) := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hne
        by_contra h
        exact hne (hgS _ h)
    _ = ∑ y ∈ (A.filter (fun x => x + v ∈ S)).map (Equiv.addRight v).toEmbedding, g y := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ y ∈ S, g y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hg y
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp hx).2

theorem mem_vertices_of_mem_cubeInterior {Q : IntegerCube d} {y : Vertex d}
    (h : y ∈ cubeInterior Q) : y ∈ Q.vertices :=
  (Finset.mem_filter.mp h).1

/-- If `y + eᵢ` is an interior point of `Q`, then `y ∈ Q`. -/
theorem mem_vertices_of_add_unit_mem_cubeInterior {Q : IntegerCube d} {y : Vertex d} (i : Fin d)
    (h : y + unit i ∈ cubeInterior Q) : y ∈ Q.vertices := by
  obtain ⟨hQ, hint⟩ := Finset.mem_filter.mp h
  rw [IntegerCube.mem_vertices] at hQ ⊢
  intro k
  have h1 := hint k
  have h2 := hQ k
  simp only [Pi.add_apply, unit, Pi.single_apply] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- The squared differences in the direction `i` of a function vanishing off the interior vanish
off `Q`. -/
theorem sq_grad_eq_zero_of_not_mem {Q : IntegerCube d} {e : Vertex d → ℝ}
    (he : ∀ x, x ∉ cubeInterior Q → e x = 0) (i : Fin d) {y : Vertex d} (hy : y ∉ Q.vertices) :
    (e (y + unit i) - e y) ^ 2 = 0 := by
  rw [he y (fun h => hy (mem_vertices_of_mem_cubeInterior h)),
    he (y + unit i) (fun h => hy (mem_vertices_of_add_unit_mem_cubeInterior i h))]
  ring

private theorem smul_unit_apply (c : ℤ) (i : Fin d) : (c • unit i) i = c := by
  simp [unit]

/-- **Layer Poincaré inequality at a lower face.** -/
theorem sum_sq_lowerSlab_le (Q : IntegerCube d) (i : Fin d) (R : ℕ) (e : Vertex d → ℝ)
    (he : ∀ x, x ∉ cubeInterior Q → e x = 0) :
    ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R), e x ^ 2 ≤
      (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 := by
  classical
  have hshift : ∀ (x : Vertex d) (t : ℕ),
      x + (-((t : ℤ) + 1)) • unit i + unit i = x - (t : ℤ) • unit i := fun x t => by
    rw [neg_smul, add_smul, one_smul]
    abel
  have hshift' : ∀ (x : Vertex d) (t : ℕ),
      x + (-((t : ℤ) + 1)) • unit i = x - ((t : ℤ) + 1) • unit i := fun x t => by
    rw [neg_smul]
    abel
  have hpt : ∀ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R),
      e x ^ 2 ≤ (R : ℝ) * ∑ t ∈ range R,
        (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i)) ^ 2 := by
    intro x hx
    have hxi := (Finset.mem_filter.mp hx).2
    have hxR : e (x - (R : ℤ) • unit i) = 0 := by
      apply he
      intro hmem
      have h1 := ((Finset.mem_filter.mp hmem).2 i).1
      rw [Pi.sub_apply, smul_unit_apply] at h1
      omega
    have htel := Finset.sum_range_sub' (fun t : ℕ => e (x - (t : ℤ) • unit i)) R
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_smul, sub_zero, hxR] at htel
    rw [← htel]
    calc (∑ t ∈ range R, (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i))) ^ 2
        ≤ (#(range R) : ℝ) * ∑ t ∈ range R,
            (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (R : ℝ) * ∑ t ∈ range R,
            (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i)) ^ 2 := by
          rw [Finset.card_range]
  have hg0 : ∀ y : Vertex d, 0 ≤ (e (y + unit i) - e y) ^ 2 := fun y => sq_nonneg _
  have hgQ : ∀ y, y ∉ Q.vertices → (e (y + unit i) - e y) ^ 2 = 0 :=
    fun y hy => sq_grad_eq_zero_of_not_mem he i hy
  calc ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R), e x ^ 2
      ≤ ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R), (R : ℝ) * ∑ t ∈ range R,
          (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i)) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = (R : ℝ) * ∑ t ∈ range R, ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R),
          (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * ∑ t ∈ range R, ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg R)
        calc ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R),
              (e (x - (t : ℤ) • unit i) - e (x - ((t : ℤ) + 1) • unit i)) ^ 2
            = ∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R),
              (fun y => (e (y + unit i) - e y) ^ 2) (x + (-((t : ℤ) + 1)) • unit i) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              show _ = (e (x + (-((t : ℤ) + 1)) • unit i + unit i) -
                e (x + (-((t : ℤ) + 1)) • unit i)) ^ 2
              rw [hshift x t, hshift' x t]
          _ ≤ ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 :=
              sum_comp_add_le_of_nonneg (fun y => (e (y + unit i) - e y) ^ 2) hg0 hgQ _
    _ = (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Layer Poincaré inequality at an upper face.** -/
theorem sum_sq_upperSlab_le (Q : IntegerCube d) (i : Fin d) (R : ℕ) (e : Vertex d → ℝ)
    (he : ∀ x, x ∉ cubeInterior Q → e x = 0) :
    ∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + R), e x ^ 2 ≤
      (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 := by
  classical
  have hpt : ∀ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + R),
      e x ^ 2 ≤ (R : ℝ) * ∑ t ∈ range R,
        (e (x + (t : ℤ) • unit i + unit i) - e (x + (t : ℤ) • unit i)) ^ 2 := by
    intro x hx
    have hxi := (Finset.mem_filter.mp hx).2
    have hxR : e (x + (R : ℤ) • unit i) = 0 := by
      apply he
      intro hmem
      have h1 := ((Finset.mem_filter.mp hmem).2 i).2
      rw [Pi.add_apply, smul_unit_apply] at h1
      omega
    have htel := Finset.sum_range_sub (fun t : ℕ => e (x + (t : ℤ) • unit i)) R
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_smul, add_zero, hxR] at htel
    have hshift : ∀ t : ℕ, x + (t : ℤ) • unit i + unit i = x + ((t : ℤ) + 1) • unit i :=
      fun t => by
        rw [add_smul, one_smul]
        abel
    simp only [hshift]
    have hneg : e x = -∑ t ∈ range R, (e (x + ((t : ℤ) + 1) • unit i) - e (x + (t : ℤ) • unit i)) := by
      rw [htel]
      ring
    rw [hneg, neg_sq]
    calc (∑ t ∈ range R, (e (x + ((t : ℤ) + 1) • unit i) - e (x + (t : ℤ) • unit i))) ^ 2
        ≤ (#(range R) : ℝ) * ∑ t ∈ range R,
            (e (x + ((t : ℤ) + 1) • unit i) - e (x + (t : ℤ) • unit i)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (R : ℝ) * ∑ t ∈ range R,
            (e (x + ((t : ℤ) + 1) • unit i) - e (x + (t : ℤ) • unit i)) ^ 2 := by
          rw [Finset.card_range]
  have hg0 : ∀ y : Vertex d, 0 ≤ (e (y + unit i) - e y) ^ 2 := fun y => sq_nonneg _
  have hgQ : ∀ y, y ∉ Q.vertices → (e (y + unit i) - e y) ^ 2 = 0 :=
    fun y hy => sq_grad_eq_zero_of_not_mem he i hy
  calc ∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + R), e x ^ 2
      ≤ ∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + R), (R : ℝ) *
          ∑ t ∈ range R, (e (x + (t : ℤ) • unit i + unit i) - e (x + (t : ℤ) • unit i)) ^ 2 :=
        Finset.sum_le_sum hpt
    _ = (R : ℝ) * ∑ t ∈ range R, ∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + R),
          (e (x + (t : ℤ) • unit i + unit i) - e (x + (t : ℤ) • unit i)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * ∑ t ∈ range R, ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg R)
        exact sum_comp_add_le_of_nonneg (fun y => (e (y + unit i) - e y) ^ 2) hg0 hgQ _
    _ = (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Poincaré inequality in the boundary layer of width `R`** for functions vanishing off the
interior: `Σ_{cubeLayer Q R} e² ≤ 2 R² Σ_{y ∈ Q} Σ_j (e(y + e_j) − e(y))²`. -/
theorem sum_sq_cubeLayer_le (Q : IntegerCube d) (R : ℕ) (e : Vertex d → ℝ)
    (he : ∀ x, x ∉ cubeInterior Q → e x = 0) :
    ∑ x ∈ cubeLayer Q R, e x ^ 2 ≤
      2 * (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, ∑ j : Fin d, (e (y + unit j) - e y) ^ 2 := by
  classical
  set F : Vertex d → ℝ := fun x => ∑ i : Fin d,
    ((if x i < Q.corner i + R then e x ^ 2 else 0) +
      (if Q.corner i + Q.size ≤ x i + R then e x ^ 2 else 0)) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun i _ =>
    add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  have hpt : ∀ x ∈ cubeLayer Q R, e x ^ 2 ≤ F x := by
    intro x hx
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hx
    have hterm : e x ^ 2 ≤ (if x i < Q.corner i + R then e x ^ 2 else 0) +
        (if Q.corner i + Q.size ≤ x i + R then e x ^ 2 else 0) := by
      rcases hi with hi | hi
      · rw [if_pos hi]
        have : 0 ≤ (if Q.corner i + Q.size ≤ x i + R then e x ^ 2 else 0) := by
          split_ifs <;> positivity
        linarith
      · rw [if_pos hi]
        have : 0 ≤ (if x i < Q.corner i + R then e x ^ 2 else 0) := by
          split_ifs <;> positivity
        linarith
    refine hterm.trans ?_
    exact Finset.single_le_sum (f := fun i => (if x i < Q.corner i + R then e x ^ 2 else 0) +
      (if Q.corner i + Q.size ≤ x i + R then e x ^ 2 else 0))
      (fun i _ => add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
      (Finset.mem_univ i)
  calc ∑ x ∈ cubeLayer Q R, e x ^ 2 ≤ ∑ x ∈ cubeLayer Q R, F x := Finset.sum_le_sum hpt
    _ ≤ ∑ x ∈ Q.vertices, F x :=
        Finset.sum_le_sum_of_subset_of_nonneg (cubeLayer_subset Q R) fun x _ _ => hF0 x
    _ = ∑ i : Fin d, (∑ x ∈ Q.vertices.filter (fun x => x i < Q.corner i + R), e x ^ 2 +
          ∑ x ∈ Q.vertices.filter (fun x => Q.corner i + Q.size ≤ x i + R), e x ^ 2) := by
        rw [hF, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ ∑ i : Fin d, ((R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2 +
          (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, (e (y + unit i) - e y) ^ 2) :=
        Finset.sum_le_sum fun i _ =>
          add_le_add (sum_sq_lowerSlab_le Q i R e he) (sum_sq_upperSlab_le Q i R e he)
    _ = 2 * (R : ℝ) ^ 2 * ∑ y ∈ Q.vertices, ∑ j : Fin d, (e (y + unit j) - e y) ^ 2 := by
        rw [Finset.sum_comm (s := Q.vertices), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

end Rigidity.Dirichlet
