import PercolationClusterHomogenization.Proofs.Cluster.SobolevZero

/-!
# Oscillation along a path with the half-edge gradient normalization

Each edge contributes half its absolute increment at each endpoint.
The sum of two such contributions at an internal vertex is bounded
by the gradient magnitude there.
-/

open LatticeProb.Percolation
open scoped Classical

namespace Rigidity.Percolation

variable {d : ℕ}

private theorem gradNormIn_sq_eq (G : SimpleGraph (Vertex d)) (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (x : Vertex d) :
    gradNormIn G D f x ^ 2 =
      (1 / 2 : ℝ) * ∑ y ∈ D, if G.Adj x y then (f x - f y) ^ 2 else 0 := by
  unfold gradNormIn
  apply Real.sq_sqrt
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => ?_)
  split_ifs <;> positivity

private theorem half_abs_sub_le_gradNormIn (G : SimpleGraph (Vertex d)) (D : Finset (Vertex d))
    (f : Vertex d → ℝ) {x y : Vertex d} (hy : y ∈ D) (hxy : G.Adj x y) :
    |f x - f y| / 2 ≤ gradNormIn G D f x := by
  have h := abs_sub_le_sqrt_two_mul_gradNormIn G D f hy hxy
  have hroot : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [div_le_iff₀ (by norm_num), mul_comm _ (2 : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_right hroot (gradNormIn_nonneg _ _ _ _))

private theorem half_abs_sub_add_half_abs_sub_le_gradNormIn
    (G : SimpleGraph (Vertex d)) (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    {x y z : Vertex d} (hy : y ∈ D) (hz : z ∈ D)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    |f x - f y| / 2 + |f x - f z| / 2 ≤ gradNormIn G D f x := by
  let v (a : Vertex d) : ℝ := if G.Adj x a then (f x - f a) ^ 2 else 0
  have hsub : ({y, z} : Finset (Vertex d)) ⊆ D :=
    Finset.insert_subset_iff.2 ⟨hy, Finset.singleton_subset_iff.2 hz⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := v) hsub
    (fun a _ _ => by dsimp [v]; split_ifs <;> positivity)
  rw [Finset.sum_pair hyz] at hsum
  have hsum' : (f x - f y) ^ 2 + (f x - f z) ^ 2 ≤ ∑ a ∈ D, v a := by
    simpa only [v, hxy, hxz, if_true] using hsum
  have hsq := gradNormIn_sq_eq G D f x
  change gradNormIn G D f x ^ 2 = (1 / 2 : ℝ) * ∑ a ∈ D, v a at hsq
  have hhalf : (|f x - f y| / 2 + |f x - f z| / 2) ^ 2 ≤ gradNormIn G D f x ^ 2 := by
    nlinarith only [hsum', hsq, sq_abs (f x - f y), sq_abs (f x - f z),
      sq_nonneg (|f x - f y| - |f x - f z|)]
  exact le_of_sq_le_sq hhalf (gradNormIn_nonneg _ _ _ _)

private theorem abs_sub_le_sum_gradNormIn_of_path
    (G : SimpleGraph (Vertex d)) (D : Finset (Vertex d)) (f : Vertex d → ℝ)
    {a b : Vertex d} (w : G.Walk a b) (hn : w.support.Nodup)
    (hD : ∀ x ∈ w.support, x ∈ D) :
    let g := gradNormIn G D f
    |f a - f b| ≤ (w.support.map g).sum ∧
      ∀ z ∈ D, G.Adj a z → z ∉ w.support →
        |f a - f z| / 2 + |f a - f b| ≤ (w.support.map g).sum := by
  dsimp only
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, sub_self, abs_zero]
    exact ⟨gradNormIn_nonneg _ _ _ _, fun z hz haz _ =>
      half_abs_sub_le_gradNormIn G D f hz haz⟩
  | @cons x y b hxy w ih =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
    have hx : x ∈ D := hD x (SimpleGraph.Walk.start_mem_support _)
    have hy : y ∈ D := hD y (w.support_subset_support_cons hxy w.start_mem_support)
    have htail := (ih hn.2 (fun v hv => hD v (w.support_subset_support_cons hxy hv))).2
      x hx hxy.symm hn.1
    rw [abs_sub_comm (f y) (f x)] at htail
    have htri := abs_sub_le (f x) (f y) (f b)
    simp only [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    constructor
    · have hhead := half_abs_sub_le_gradNormIn G D f hy hxy
      linarith
    · intro z hz hxz hnot
      have hzy : z ≠ y := by
        intro h
        subst z
        exact hnot (List.mem_cons_of_mem _ w.start_mem_support)
      have hhead := half_abs_sub_add_half_abs_sub_le_gradNormIn G D f hz hy hxz hxy hzy
      linarith

/-- If a graph walk joins two vertices inside a subset of the finite gradient domain,
their oscillation is bounded by the sum of the gradient magnitudes on that subset. -/
theorem abs_sub_le_sum_gradNormIn_of_walk_support
    (G : SimpleGraph (Vertex d)) {D S : Finset (Vertex d)} (hSD : S ⊆ D)
    (f : Vertex d → ℝ) {a b : Vertex d} (w : G.Walk a b)
    (hS : ∀ x ∈ w.support, x ∈ S) :
    |f a - f b| ≤ ∑ x ∈ S, gradNormIn G D f x := by
  let q := w.bypass
  have hn : q.support.Nodup := w.bypass_isPath.support_nodup
  have hqS (x : Vertex d) (hx : x ∈ q.support) : x ∈ S :=
    hS x (w.support_bypass_subset_support hx)
  have hb := (abs_sub_le_sum_gradNormIn_of_path G D f q hn (fun x hx => hSD (hqS x hx))).1
  refine hb.trans ?_
  rw [← List.sum_toFinset _ hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => hqS x (List.mem_toFinset.1 hx)) fun x _ _ => gradNormIn_nonneg G D f x

end Rigidity.Percolation
