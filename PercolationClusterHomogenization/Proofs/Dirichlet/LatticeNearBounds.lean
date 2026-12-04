import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeErrorEnergy

/-!
# The lattice Laplacian near the boundary of a cube

Write a comparison function as `w = (w − g) + g`. At an interior point within `3^l` lattice
steps of the boundary, the lattice Laplacian of `w − g` involves its values at the point and its
`2d` neighbours, all within `3^l + 1` steps of the boundary, and the lattice Laplacian of `g` is
a sum of differences of `g` along the `2d` edges at the point, whose lower endpoints lie within
`3^l + 1` steps of the boundary and whose upper endpoints lie in the cube. Hence
`Σ_{near} Λ_w² ≤ 36 d² Σ_{layer} (w − g)² + 8 d Σ_{layer} Σ_j 1_{y + e_j ∈ Q} (g(y + e_j) − g(y))²`.
-/

open Finset LatticeProb LatticeHC

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

private theorem cast_three_pow_succ (l : ℕ) :
    ((3 ^ l + 1 : ℕ) : ℤ) = ((3 ^ l : ℕ) : ℤ) + 1 := by
  push_cast
  ring

theorem add_unit_mem_cubeLayer_of_mem_nearInterior {Q : IntegerCube d} {l : ℕ} {x : Vertex d}
    (hx : x ∈ nearInterior Q l) (j : Fin d) : x + unit j ∈ cubeLayer Q (3 ^ l + 1) := by
  obtain ⟨hxi, hxl⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hxl
  refine Finset.mem_filter.mpr ⟨add_unit_mem_vertices_of_mem_cubeInterior j hxi, i, ?_⟩
  simp only [Pi.add_apply, unit, Pi.single_apply]
  rw [cast_three_pow_succ]
  generalize ((3 ^ l : ℕ) : ℤ) = R at hi ⊢
  split_ifs <;> omega

theorem sub_unit_mem_cubeLayer_of_mem_nearInterior {Q : IntegerCube d} {l : ℕ} {x : Vertex d}
    (hx : x ∈ nearInterior Q l) (j : Fin d) : x - unit j ∈ cubeLayer Q (3 ^ l + 1) := by
  obtain ⟨hxi, hxl⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hxl
  refine Finset.mem_filter.mpr ⟨sub_unit_mem_vertices_of_mem_cubeInterior j hxi, i, ?_⟩
  simp only [Pi.sub_apply, unit, Pi.single_apply]
  rw [cast_three_pow_succ]
  generalize ((3 ^ l : ℕ) : ℤ) = R at hi ⊢
  split_ifs <;> omega

theorem mem_cubeLayer_of_mem_nearInterior {Q : IntegerCube d} {l : ℕ} {x : Vertex d}
    (hx : x ∈ nearInterior Q l) : x ∈ cubeLayer Q (3 ^ l + 1) :=
  cubeLayer_mono Q (Nat.le_succ _) (Finset.mem_filter.mp hx).2

/-- The square of a function on a finite set, extended by zero. -/
private noncomputable def layerSq (L : Finset (Vertex d)) (V : Vertex d → ℝ) (y : Vertex d) :
    ℝ :=
  if y ∈ L then V y ^ 2 else 0

/-- The squared edge difference in the direction `j`, on a finite set, for edges inside `Q`. -/
private noncomputable def layerEdgeSq (Q : IntegerCube d) (L : Finset (Vertex d))
    (g : Vertex d → ℝ) (j : Fin d) (y : Vertex d) : ℝ :=
  if y ∈ L then (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) else 0

private theorem layerSq_nonneg (L : Finset (Vertex d)) (V : Vertex d → ℝ) (y : Vertex d) :
    0 ≤ layerSq L V y := by
  unfold layerSq
  split_ifs <;> positivity

private theorem layerSq_of_not_mem {L : Finset (Vertex d)} (V : Vertex d → ℝ) {y : Vertex d}
    (hy : y ∉ L) : layerSq L V y = 0 := by
  unfold layerSq
  rw [if_neg hy]

private theorem layerSq_of_mem {L : Finset (Vertex d)} (V : Vertex d → ℝ) {y : Vertex d}
    (hy : y ∈ L) : layerSq L V y = V y ^ 2 := by
  unfold layerSq
  rw [if_pos hy]

private theorem layerEdgeSq_nonneg (Q : IntegerCube d) (L : Finset (Vertex d))
    (g : Vertex d → ℝ) (j : Fin d) (y : Vertex d) : 0 ≤ layerEdgeSq Q L g j y := by
  unfold layerEdgeSq
  split_ifs <;> positivity

private theorem layerEdgeSq_of_not_mem (Q : IntegerCube d) {L : Finset (Vertex d)}
    (g : Vertex d → ℝ) (j : Fin d) {y : Vertex d} (hy : y ∉ L) : layerEdgeSq Q L g j y = 0 := by
  unfold layerEdgeSq
  rw [if_neg hy]

private theorem layerEdgeSq_of_mem (Q : IntegerCube d) {L : Finset (Vertex d)}
    (g : Vertex d → ℝ) (j : Fin d) {y : Vertex d} (hy : y ∈ L) (hy' : y + unit j ∈ Q.vertices) :
    layerEdgeSq Q L g j y = (g (y + unit j) - g y) ^ 2 := by
  unfold layerEdgeSq
  rw [if_pos hy, if_pos hy']

private theorem pointwise_near (Q : IntegerCube d) (l : ℕ) (w g : Vertex d → ℝ) {x : Vertex d}
    (hx : x ∈ nearInterior Q l) :
    latticeSecondDifference w x ^ 2 ≤
      6 * d * ∑ j : Fin d, layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + unit j) +
      6 * d * ∑ j : Fin d, layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + -unit j) +
      24 * (d : ℝ) ^ 2 * layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) x +
      4 * d * ∑ j : Fin d, (layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j x +
        layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j (x + -unit j)) := by
  have hxi := (Finset.mem_filter.mp hx).1
  have hxL := mem_cubeLayer_of_mem_nearInterior hx
  have hHx := layerSq_of_mem (fun y => w y - g y) hxL
  have hHp : ∀ j, layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + unit j) =
      (w (x + unit j) - g (x + unit j)) ^ 2 := fun j =>
    layerSq_of_mem _ (add_unit_mem_cubeLayer_of_mem_nearInterior hx j)
  have hHm : ∀ j, layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + -unit j) =
      (w (x - unit j) - g (x - unit j)) ^ 2 := fun j => by
    rw [← sub_eq_add_neg]
    exact layerSq_of_mem _ (sub_unit_mem_cubeLayer_of_mem_nearInterior hx j)
  have hGp : ∀ j, layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j x = (g (x + unit j) - g x) ^ 2 :=
    fun j => layerEdgeSq_of_mem Q g j hxL (add_unit_mem_vertices_of_mem_cubeInterior j hxi)
  have hGm : ∀ j, layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j (x + -unit j) =
      (g x - g (x - unit j)) ^ 2 := fun j => by
    rw [← sub_eq_add_neg]
    have h1 : x - unit j + unit j = x := sub_add_cancel x (unit j)
    rw [layerEdgeSq_of_mem Q g j (sub_unit_mem_cubeLayer_of_mem_nearInterior hx j)
      (by rw [h1]; exact mem_vertices_of_mem_cubeInterior hxi), h1]
  rw [hHx]
  simp only [hHp, hHm, hGp, hGm]
  have hsplit : latticeSecondDifference w x =
      (∑ j : Fin d, (w (x + unit j) - g (x + unit j)) +
        ∑ j : Fin d, (w (x - unit j) - g (x - unit j)) - 2 * d * (w x - g x)) +
        ∑ j : Fin d, ((g (x + unit j) - g x) - (g x - g (x - unit j))) := by
    unfold latticeSecondDifference
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsplit]
  have hcard : ((Finset.univ : Finset (Fin d)).card : ℝ) = d := by
    rw [Finset.card_univ, Fintype.card_fin]
  have ha := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => w (x + unit j) - g (x + unit j))
  have hb := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => w (x - unit j) - g (x - unit j))
  have hc := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => (g (x + unit j) - g x) - (g x - g (x - unit j)))
  rw [hcard] at ha hb hc
  have hd2 : ∀ j : Fin d, ((g (x + unit j) - g x) - (g x - g (x - unit j))) ^ 2 ≤
      2 * ((g (x + unit j) - g x) ^ 2 + (g x - g (x - unit j)) ^ 2) := fun j => by
    nlinarith [sq_nonneg ((g (x + unit j) - g x) + (g x - g (x - unit j)))]
  have hc' : (∑ j : Fin d, ((g (x + unit j) - g x) - (g x - g (x - unit j)))) ^ 2 ≤
      d * (2 * ∑ j : Fin d, ((g (x + unit j) - g x) ^ 2 + (g x - g (x - unit j)) ^ 2)) := by
    rw [Finset.mul_sum]
    exact hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hd2 j)
      (Nat.cast_nonneg d))
  generalize ∑ j : Fin d, (w (x + unit j) - g (x + unit j)) = a at ha ⊢
  generalize ∑ j : Fin d, (w (x - unit j) - g (x - unit j)) = b at hb ⊢
  generalize ∑ j : Fin d, ((g (x + unit j) - g x) - (g x - g (x - unit j))) = c at hc' ⊢
  generalize ∑ j : Fin d, (w (x + unit j) - g (x + unit j)) ^ 2 = A at ha ⊢
  generalize ∑ j : Fin d, (w (x - unit j) - g (x - unit j)) ^ 2 = B at hb ⊢
  generalize ∑ j : Fin d, ((g (x + unit j) - g x) ^ 2 + (g x - g (x - unit j)) ^ 2) = G at hc' ⊢
  generalize w x - g x = v
  have h3 : (a + b - 2 * d * v) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + 4 * (d : ℝ) ^ 2 * v ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + 2 * d * v), sq_nonneg (b + 2 * d * v)]
  have h2 : (a + b - 2 * d * v + c) ^ 2 ≤ 2 * (a + b - 2 * d * v) ^ 2 + 2 * c ^ 2 := by
    nlinarith [sq_nonneg (a + b - 2 * d * v - c)]
  nlinarith [h3, h2, ha, hb, hc', sq_nonneg v]

/-- **The lattice Laplacian near the boundary.** -/
theorem sum_sq_latticeSecondDifference_near_le (Q : IntegerCube d) (l : ℕ)
    (w g : Vertex d → ℝ) :
    ∑ x ∈ nearInterior Q l, latticeSecondDifference w x ^ 2 ≤
      36 * (d : ℝ) ^ 2 * ∑ y ∈ cubeLayer Q (3 ^ l + 1), (w y - g y) ^ 2 +
        8 * d * ∑ y ∈ cubeLayer Q (3 ^ l + 1), ∑ j : Fin d,
          (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) := by
  classical
  have hsumH : ∑ y ∈ cubeLayer Q (3 ^ l + 1), layerSq (cubeLayer Q (3 ^ l + 1))
      (fun y => w y - g y) y = ∑ y ∈ cubeLayer Q (3 ^ l + 1), (w y - g y) ^ 2 :=
    Finset.sum_congr rfl fun y hy => layerSq_of_mem _ hy
  have hsumG : ∀ j, ∑ y ∈ cubeLayer Q (3 ^ l + 1), layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y =
      ∑ y ∈ cubeLayer Q (3 ^ l + 1),
        (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) :=
    fun j => Finset.sum_congr rfl fun y hy => by unfold layerEdgeSq; rw [if_pos hy]
  set S := ∑ y ∈ cubeLayer Q (3 ^ l + 1), (w y - g y) ^ 2 with hS
  have hsH : ∀ v : Vertex d, ∑ x ∈ nearInterior Q l,
      layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + v) ≤ S := fun v =>
    (sum_comp_add_le_of_nonneg _ (layerSq_nonneg _ _) (fun y hy => layerSq_of_not_mem _ hy)
      v).trans hsumH.le
  have hsG : ∀ (j : Fin d) (v : Vertex d), ∑ x ∈ nearInterior Q l,
      layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j (x + v) ≤
        ∑ y ∈ cubeLayer Q (3 ^ l + 1), layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y :=
    fun j v => sum_comp_add_le_of_nonneg _ (layerEdgeSq_nonneg Q _ g j)
      (fun y hy => layerEdgeSq_of_not_mem Q g j hy) v
  have hsH0 : ∑ x ∈ nearInterior Q l,
      layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) x ≤ S := by
    simpa only [add_zero] using hsH 0
  have hsG0 : ∀ j : Fin d, ∑ x ∈ nearInterior Q l,
      layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j x ≤
        ∑ y ∈ cubeLayer Q (3 ^ l + 1), layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y := by
    intro j
    simpa only [add_zero] using hsG j 0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc ∑ x ∈ nearInterior Q l, latticeSecondDifference w x ^ 2
      ≤ ∑ x ∈ nearInterior Q l,
          (6 * d * ∑ j : Fin d, layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + unit j) +
          6 * d * ∑ j : Fin d, layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + -unit j) +
          24 * (d : ℝ) ^ 2 * layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) x +
          4 * d * ∑ j : Fin d, (layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j x +
            layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j (x + -unit j))) :=
        Finset.sum_le_sum fun x hx => pointwise_near Q l w g hx
    _ = 6 * d * ∑ j : Fin d, ∑ x ∈ nearInterior Q l,
            layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + unit j) +
          6 * d * ∑ j : Fin d, ∑ x ∈ nearInterior Q l,
            layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) (x + -unit j) +
          24 * (d : ℝ) ^ 2 * ∑ x ∈ nearInterior Q l,
            layerSq (cubeLayer Q (3 ^ l + 1)) (fun y => w y - g y) x +
          4 * d * ∑ j : Fin d, (∑ x ∈ nearInterior Q l,
              layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j x +
            ∑ x ∈ nearInterior Q l, layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j (x + -unit j)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm (s := nearInterior Q l), Finset.sum_comm (s := nearInterior Q l),
          Finset.sum_comm (s := nearInterior Q l)]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib]
    _ ≤ 6 * d * ∑ _j : Fin d, S + 6 * d * ∑ _j : Fin d, S + 24 * (d : ℝ) ^ 2 * S +
          4 * d * ∑ j : Fin d, (∑ y ∈ cubeLayer Q (3 ^ l + 1),
              layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y +
            ∑ y ∈ cubeLayer Q (3 ^ l + 1), layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsH (unit j))
            (by positivity)
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsH (-unit j))
            (by positivity)
        · exact mul_le_mul_of_nonneg_left hsH0 (by positivity)
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            add_le_add (hsG0 j) (hsG j (-unit j))) (by positivity)
    _ = 36 * (d : ℝ) ^ 2 * S +
          8 * d * ∑ y ∈ cubeLayer Q (3 ^ l + 1), ∑ j : Fin d,
            (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) := by
        have e1 : ∑ j : Fin d, (∑ y ∈ cubeLayer Q (3 ^ l + 1),
              layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y +
            ∑ y ∈ cubeLayer Q (3 ^ l + 1), layerEdgeSq Q (cubeLayer Q (3 ^ l + 1)) g j y) =
            2 * ∑ y ∈ cubeLayer Q (3 ^ l + 1), ∑ j : Fin d,
              (if y + unit j ∈ Q.vertices then (g (y + unit j) - g y) ^ 2 else 0) := by
          rw [Finset.sum_comm (s := cubeLayer Q (3 ^ l + 1)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsumG j]
          ring
        have e2 : ∑ _j : Fin d, S = d * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [e1, e2]
        ring

end Rigidity.Dirichlet
