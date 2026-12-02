import PercolationClusterHomogenization.Proofs.Dirichlet.Patching
import PercolationClusterHomogenization.Proofs.Dirichlet.PropSixOne

/-!
# Cutoff comparison energy

A Young-parameter estimate for a patched function keeps the leading coefficient arbitrarily
close to one and localizes the remaining energy to the cutoff collar.
-/

open Finset LatticeProb LatticeHC

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-- The squared gradient of a patch satisfies a convex Young inequality on each directed edge. -/
theorem sq_patch_grad_le_young {η v u : Vertex d → ℝ} {x y : Vertex d}
    (hη0 : 0 ≤ η y) (hη1 : η y ≤ 1) {ξ : ℝ} (hξ : 0 < ξ) :
    (patch η v u y - patch η v u x) ^ 2 ≤
      (1 + ξ) * (η y * (v y - v x) ^ 2 + (1 - η y) * (u y - u x) ^ 2) +
      (1 + 1 / ξ) * (η y - η x) ^ 2 * (v x - u x) ^ 2 := by
  let A : ℝ := η y * (v y - v x) + (1 - η y) * (u y - u x)
  let B : ℝ := (v x - u x) * (η y - η x)
  have hconv : A ^ 2 ≤ η y * (v y - v x) ^ 2 + (1 - η y) * (u y - u x) ^ 2 := by
    have h0 : 0 ≤ η y * (1 - η y) * ((v y - v x) - (u y - u x)) ^ 2 := by positivity
    dsimp [A]
    nlinarith
  have hyoung : (A + B) ^ 2 ≤ (1 + ξ) * A ^ 2 + (1 + 1 / ξ) * B ^ 2 := by
    have heq : (1 + ξ) * A ^ 2 + (1 + 1 / ξ) * B ^ 2 - (A + B) ^ 2 =
        (ξ * A - B) ^ 2 / ξ := by field_simp; ring
    have hnonneg : 0 ≤ (ξ * A - B) ^ 2 / ξ := div_nonneg (sq_nonneg _) hξ.le
    linarith
  rw [patch_grad]
  change (A + B) ^ 2 ≤ _
  have hm := mul_le_mul_of_nonneg_left hconv (show 0 ≤ 1 + ξ by linarith)
  dsimp [B] at hyoung
  nlinarith

/-- A cutoff that vanishes on the cluster boundary preserves the original trace there. -/
theorem patch_eq_on_cluster_boundary (Q : IntegerCube d) (C : Finset (Vertex d))
    {η : Vertex d → ℝ} (v u : Vertex d → ℝ)
    (hη : ∀ x ∈ C, x ∉ cubeInterior Q → η x = 0) :
    ∀ x ∈ C, x ∉ cubeInterior Q → patch η v u x = u x :=
  fun x hx hi => patch_of_eq_zero v u (hη x hx hi)

/-- The patched inner energy has a leading coefficient `1 + ξ`, with the remaining terms
localized to the starts of inner edges meeting the cutoff collar. -/
theorem innerEdgeEnergy_patch_le_young_of_support (c : Edge d → ℝ) (Q : IntegerCube d)
    (hc0 : ∀ e, 0 ≤ c e) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hcΛ : ∀ e, c e ≤ Λ)
    {η : Vertex d → ℝ} (v u : Vertex d → ℝ)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (S : Finset (Vertex d)) (hS : S ⊆ Q.vertices)
    (hcover : ∀ x ∈ Q.vertices, ∀ j : Fin d, x + unit j ∈ Q.vertices →
      c (x, j) ≠ 0 → (η x < 1 ∨ η (x + unit j) < 1) → x ∈ S)
    {κ ξ : ℝ} (hξ : 0 < ξ)
    (hκ : ∀ x ∈ S, ∀ j : Fin d, x + unit j ∈ Q.vertices →
      |η (x + unit j) - η x| ≤ κ) :
    innerEdgeEnergy c Q (patch η v u) ≤
      (1 + ξ) * innerEdgeEnergy c Q v + (1 + ξ) * edgeEnergy (innerCond c Q) S u +
      (1 + 1 / ξ) * Λ * d * κ ^ 2 * ∑ x ∈ S, (v x - u x) ^ 2 := by
  classical
  let a := innerCond c Q
  have ha0 : ∀ e, 0 ≤ a e := by
    intro e
    dsimp [a, innerCond]
    split_ifs
    · exact hc0 e
    · exact le_rfl
  have haΛ : ∀ e, a e ≤ Λ := by
    intro e
    dsimp [a, innerCond]
    split_ifs
    · exact hcΛ e
    · exact hΛ
  have hξ1 : 0 ≤ 1 + ξ := by linarith
  have hξ2 : 0 ≤ 1 + 1 / ξ := by positivity
  have hpoint : ∀ x ∈ S, ∀ j : Fin d,
      a (x, j) * (patch η v u (x + unit j) - patch η v u x) ^ 2 ≤
        (1 + ξ) * (a (x, j) * (v (x + unit j) - v x) ^ 2 +
          a (x, j) * (u (x + unit j) - u x) ^ 2) +
        (1 + 1 / ξ) * Λ * κ ^ 2 * (v x - u x) ^ 2 := by
    intro x hx j
    by_cases hyQ : x + unit j ∈ Q.vertices
    ·
      set y := x + unit j
      have hv : η y * (v y - v x) ^ 2 ≤ (v y - v x) ^ 2 := by
        have := mul_nonneg (sub_nonneg.2 (hη1 y)) (sq_nonneg (v y - v x))
        nlinarith
      have hu : (1 - η y) * (u y - u x) ^ 2 ≤ (u y - u x) ^ 2 := by
        have := mul_nonneg (hη0 y) (sq_nonneg (u y - u x))
        nlinarith
      have hconv := mul_le_mul_of_nonneg_left (add_le_add hv hu) (ha0 (x, j))
      have hdiff : (η y - η x) ^ 2 ≤ κ ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hκ x hx j hyQ) 2
        rw [sq_abs] at h
        exact h
      have herr : a (x, j) * (η y - η x) ^ 2 * (v x - u x) ^ 2 ≤
          Λ * κ ^ 2 * (v x - u x) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact mul_le_mul (haΛ (x, j)) hdiff (sq_nonneg _) hΛ
      have hy := mul_le_mul_of_nonneg_left (sq_patch_grad_le_young (x := x) (y := y) (v := v) (u := u)
        (hη0 y) (hη1 y) hξ) (ha0 (x, j))
      calc a (x, j) * (patch η v u y - patch η v u x) ^ 2 ≤
          a (x, j) * ((1 + ξ) * (η y * (v y - v x) ^ 2 + (1 - η y) * (u y - u x) ^ 2) +
            (1 + 1 / ξ) * (η y - η x) ^ 2 * (v x - u x) ^ 2) := hy
        _ = (1 + ξ) * (a (x, j) * (η y * (v y - v x) ^ 2 + (1 - η y) * (u y - u x) ^ 2)) +
            (1 + 1 / ξ) * (a (x, j) * (η y - η x) ^ 2 * (v x - u x) ^ 2) := by ring
        _ ≤ (1 + ξ) * (a (x, j) * ((v y - v x) ^ 2 + (u y - u x) ^ 2)) +
            (1 + 1 / ξ) * (Λ * κ ^ 2 * (v x - u x) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hconv hξ1) (mul_le_mul_of_nonneg_left herr hξ2)
        _ = _ := by ring
    · have ha : a (x, j) = 0 := by simp only [a, innerCond, hyQ, if_false]
      rw [ha, zero_mul, zero_mul, zero_mul, add_zero, mul_zero, zero_add]
      positivity
  have hlocal : edgeEnergy a S (patch η v u) ≤
      (1 + ξ) * (edgeEnergy a S v + edgeEnergy a S u) +
        (1 + 1 / ξ) * Λ * d * κ ^ 2 * ∑ x ∈ S, (v x - u x) ^ 2 := by
    unfold edgeEnergy
    calc ∑ x ∈ S, ∑ j : Fin d, a (x, j) * (patch η v u (x + unit j) - patch η v u x) ^ 2 ≤
        ∑ x ∈ S, ∑ j : Fin d,
          ((1 + ξ) * (a (x, j) * (v (x + unit j) - v x) ^ 2 +
            a (x, j) * (u (x + unit j) - u x) ^ 2) +
          (1 + 1 / ξ) * Λ * κ ^ 2 * (v x - u x) ^ 2) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun j _ => hpoint x hx j
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hout : edgeEnergy a (Q.vertices \ S) (patch η v u) = edgeEnergy a (Q.vertices \ S) v := by
    unfold edgeEnergy
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨hxQ, hxS⟩ := Finset.mem_sdiff.1 hx
    by_cases hc : c (x, j) = 0
    · simp only [a, innerCond, hc, ite_self, zero_mul]
    · by_cases hyQ : x + unit j ∈ Q.vertices
      · have hx1 : η x = 1 := le_antisymm (hη1 x) (le_of_not_gt fun h =>
          hxS (hcover x hxQ j hyQ hc (Or.inl h)))
        have hy1 : η (x + unit j) = 1 := le_antisymm (hη1 _) (le_of_not_gt fun h =>
          hxS (hcover x hxQ j hyQ hc (Or.inr h)))
        rw [patch_of_eq_one v u hy1, patch_of_eq_one v u hx1]
      · simp only [a, innerCond, hyQ, if_false, zero_mul]
  have hsplit (w : Vertex d → ℝ) : edgeEnergy a Q.vertices w =
      edgeEnergy a S w + edgeEnergy a (Q.vertices \ S) w := by
    unfold edgeEnergy
    rw [← Finset.sum_sdiff hS, add_comm]
  have hout0 : 0 ≤ edgeEnergy a (Q.vertices \ S) v := by
    unfold edgeEnergy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (ha0 _) (sq_nonneg _)
  rw [innerEdgeEnergy_eq_edgeEnergy_innerCond, innerEdgeEnergy_eq_edgeEnergy_innerCond]
  change edgeEnergy a Q.vertices (patch η v u) ≤
    (1 + ξ) * edgeEnergy a Q.vertices v + (1 + ξ) * edgeEnergy a S u + _
  rw [hsplit (patch η v u), hsplit v, hout]
  nlinarith [mul_nonneg hξ.le hout0]


/-- The patched inner energy bound when the collar covers all inner edges. -/
theorem innerEdgeEnergy_patch_le_young (c : Edge d → ℝ) (Q : IntegerCube d)
    (hc0 : ∀ e, 0 ≤ c e) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hcΛ : ∀ e, c e ≤ Λ)
    {η : Vertex d → ℝ} (v u : Vertex d → ℝ)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (S : Finset (Vertex d)) (hS : S ⊆ Q.vertices)
    (hcover : ∀ x ∈ Q.vertices, ∀ j : Fin d, x + unit j ∈ Q.vertices →
      (η x < 1 ∨ η (x + unit j) < 1) → x ∈ S)
    {κ ξ : ℝ} (hξ : 0 < ξ)
    (hκ : ∀ x ∈ S, ∀ j : Fin d, x + unit j ∈ Q.vertices →
      |η (x + unit j) - η x| ≤ κ) :
    innerEdgeEnergy c Q (patch η v u) ≤
      (1 + ξ) * innerEdgeEnergy c Q v + (1 + ξ) * edgeEnergy (innerCond c Q) S u +
      (1 + 1 / ξ) * Λ * d * κ ^ 2 * ∑ x ∈ S, (v x - u x) ^ 2 := by
  exact innerEdgeEnergy_patch_le_young_of_support c Q hc0 hΛ hcΛ v u hη0 hη1 S hS
    (fun x hx j hy _ h => hcover x hx j hy h) hξ hκ


end Rigidity.Dirichlet
