import PercolationClusterHomogenization.Proofs.Dirichlet.SubcubeMuTest
import PercolationClusterHomogenization.Proofs.Dirichlet.GridTiles

/-!
# The missing-edge error in the mesoscopic slope comparison
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ}

/-- A normalized Hölder bound for the sum over a subset of the sample. -/
private theorem abs_sum_div_le_card_rpow {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {t V β F : ℝ} (ht : 1 < t) (hV : 0 < V)
    (hβ : (S.card : ℝ) / V ≤ β) (hF : (∑ i ∈ S, |g i| ^ t) / V ≤ F) :
    |(∑ i ∈ S, g i) / V| ≤ β ^ (1 - 1 / t) * F ^ (1 / t) := by
  let q := t / (t - 1)
  have ht0 : 0 < t := by linarith
  have hgap : 0 < t - 1 := sub_pos.2 ht
  have hq : 1 < q := (lt_div_iff₀ hgap).2 (by linarith)
  have hqInv : 1 / q = 1 - 1 / t := by
    dsimp [q]
    field_simp
  have hqt : q.HolderConjugate t := Real.holderConjugate_iff.2 ⟨hq, by
    simpa only [one_div] using (show 1 / q + 1 / t = 1 by rw [hqInv]; ring)⟩
  have hb : 0 ≤ 1 - 1 / t := by linarith [div_lt_one ht0 |>.2 ht]
  have hf : 0 ≤ 1 / t := by positivity
  have hS : 0 ≤ ∑ i ∈ S, |g i| ^ t := Finset.sum_nonneg fun _ _ => by positivity
  have hA := Real.inner_le_Lp_mul_Lq_of_nonneg S hqt (f := fun _ => 1) (g := fun i => |g i|)
    (fun _ _ => zero_le_one) (fun _ _ => abs_nonneg _)
  simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, hqInv] at hA
  rw [abs_div, abs_of_pos hV]
  calc
    _ ≤ ((S.card : ℝ) ^ (1 - 1 / t) * (∑ i ∈ S, |g i| ^ t) ^ (1 / t)) / V :=
      div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hA) hV.le
    _ = ((S.card : ℝ) / V) ^ (1 - 1 / t) * ((∑ i ∈ S, |g i| ^ t) / V) ^ (1 / t) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hV.le, Real.div_rpow hS hV.le, div_mul_div_comm,
        ← Real.rpow_add hV, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) hβ hb)
      (Real.rpow_le_rpow (by positivity) hF hf) (by positivity)
      (Real.rpow_nonneg ((by positivity : 0 ≤ (S.card : ℝ) / V).trans hβ) _)

/-- The slope of a moving cube differs from the volume-averaged inner-edge slopes
of its tiles by the subquadratic coarse gradient times powers of the omitted fractions. -/
theorem abs_cubeSlope_sub_sum_tiles_le_rpow {N K M : ℕ} (hK : 0 < K) (hMK : (M + 1) * K ≤ N)
    (w : Vertex d → ℝ) {x z : Vertex d} (hz : ∀ i, x i ≤ z i ∧ z i < x i + K)
    (j : Fin d) {t : ℝ} (ht : 1 < t) :
    |cubeSlope N w x j - (∑ i ∈ (cornerCube 0 M).vertices,
        (K : ℝ) ^ d * cubeEdgeSlope K w (z + (K : ℤ) • i) j) / (N : ℝ) ^ d| ≤
      ((1 - ((M * K : ℕ) : ℝ) ^ d / (N : ℝ) ^ d) ^ (1 - 1 / t) +
          (1 / (K : ℝ)) ^ (1 - 1 / t)) *
        ((∑ y ∈ (cornerCube x N).vertices, |w (y + unit j) - w y| ^ t) /
          (N : ℝ) ^ d) ^ (1 / t) := by
  have hd : 0 < d := by have := j.isLt; omega
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hMK
  let C := (cornerCube x N).vertices
  let B := (cornerCube z (M * K)).vertices
  let I := (cornerCube (0 : Vertex d) M).vertices
  let T (i : Vertex d) := cornerCube (z + (K : ℤ) • i) K
  let S := I.sigma fun i => (T i).upperFace j
  let g (y : Vertex d) := w (y + unit j) - w y
  let V := (N : ℝ) ^ d
  let F := (∑ y ∈ C, |g y| ^ t) / V
  have hV : 0 < V := by dsimp [V]; positivity
  have hVK : (0 : ℝ) < (K : ℝ) ^ d := by positivity
  have hBC : B ⊆ C := block_subset_cornerCube hMK hz
  have hCB : ∑ y ∈ C \ B, g y = ∑ y ∈ C, g y - ∑ y ∈ B, g y :=
    Finset.sum_sdiff_eq_sub hBC
  have hface (i : Vertex d) :
      ∑ y ∈ (T i).upperFace j, g y =
        ∑ y ∈ (T i).vertices, g y -
          (K : ℝ) ^ d * cubeEdgeSlope K w (z + (K : ℤ) • i) j := by
    have he : (T i).vertices \ (T i).upperFace j =
        (T i).vertices.filter (fun y => y + unit j ∈ (T i).vertices) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact and_congr_right fun hy => (add_unit_mem_vertices_iff (T i) hy j).symm
    have hsub : (T i).upperFace j ⊆ (T i).vertices := Finset.filter_subset _ _
    have hs := Finset.sum_sdiff_eq_sub (f := g) hsub
    rw [he] at hs
    unfold cubeEdgeSlope
    change _ = _ - (K : ℝ) ^ d * ((∑ y ∈ (T i).vertices.filter
      (fun y => y + unit j ∈ (T i).vertices), g y) / (K : ℝ) ^ d)
    rw [mul_div_cancel₀ _ hVK.ne']
    linarith only [hs]
  have hsum : ∑ i ∈ S, g i.2 =
      ∑ y ∈ B, g y - ∑ i ∈ I, (K : ℝ) ^ d * cubeEdgeSlope K w (z + (K : ℤ) • i) j := by
    calc
      _ = ∑ i ∈ I, ∑ y ∈ (T i).upperFace j, g y :=
        (Finset.sum_sigma' I (fun i => (T i).upperFace j) (fun _ y => g y)).symm
      _ = _ := by
        have htile : ∑ y ∈ B, g y = ∑ i ∈ I, ∑ y ∈ (T i).vertices, g y :=
          sum_cornerCube_mul hK z M g
        rw [htile, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => hface i
  have hCcard : (C.card : ℝ) = V := by dsimp [C, V]; rw [card_vertices]; simp [cornerCube]
  have hBcard : (B.card : ℝ) = ((M * K : ℕ) : ℝ) ^ d := by
    dsimp [B]
    rw [card_vertices]
    simp [cornerCube]
  have hCBcard : ((C \ B).card : ℝ) / V = 1 - ((M * K : ℕ) : ℝ) ^ d / V := by
    rw [Finset.card_sdiff_of_subset hBC, Nat.cast_sub (Finset.card_le_card hBC), hCcard, hBcard,
      sub_div, div_self hV.ne']
  have hSf (i : Vertex d) : ((T i).upperFace j).card ≤ K ^ (d - 1) := card_upperFace_le (T i) j
  have hScard : (S.card : ℝ) / V ≤ 1 / (K : ℝ) := by
    have h₀ : (S.card : ℝ) ≤ (M : ℝ) ^ d * (K : ℝ) ^ (d - 1) := by
      suffices h : S.card ≤ M ^ d * K ^ (d - 1) by exact_mod_cast h
      dsimp only [S]
      rw [Finset.card_sigma]
      refine (Finset.sum_le_sum (fun i _ => hSf i)).trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      congr 1
      dsimp [I]
      rw [card_vertices]
      rfl
    have hMK' : ((M : ℝ) * K) ^ d ≤ V := by
      dsimp [V]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show M * K ≤ N from (Nat.mul_le_mul_right K (Nat.le_succ M)).trans hMK)
    rw [div_le_div_iff₀ hV (by positivity : (0 : ℝ) < K), one_mul]
    calc _ ≤ ((M : ℝ) ^ d * (K : ℝ) ^ (d - 1)) * K :=
      mul_le_mul_of_nonneg_right h₀ (by positivity)
      _ = ((M : ℝ) * K) ^ d := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, mul_pow]
      _ ≤ _ := hMK'
  have hmomentCB : (∑ y ∈ C \ B, |g y| ^ t) / V ≤ F :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => by positivity)) hV.le
  have hmomentS : (∑ q ∈ S, |g q.2| ^ t) / V ≤ F := by
    apply div_le_div_of_nonneg_right _ hV.le
    calc
      _ = ∑ i ∈ I, ∑ y ∈ (T i).upperFace j, |g y| ^ t :=
        (Finset.sum_sigma' I (fun i => (T i).upperFace j) (fun _ y => |g y| ^ t)).symm
      _ ≤ ∑ i ∈ I, ∑ y ∈ (T i).vertices, |g y| ^ t := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ y ∈ B, |g y| ^ t := (sum_cornerCube_mul hK z M _).symm
      _ ≤ ∑ y ∈ C, |g y| ^ t := Finset.sum_le_sum_of_subset_of_nonneg hBC fun _ _ _ => by positivity
  have h₁ := abs_sum_div_le_card_rpow (C \ B) g ht hV hCBcard.le hmomentCB
  have h₂ := abs_sum_div_le_card_rpow S (fun i => g i.2) ht hV hScard hmomentS
  have hdecomp : cubeSlope N w x j - (∑ i ∈ I,
      (K : ℝ) ^ d * cubeEdgeSlope K w (z + (K : ℤ) • i) j) / V =
        (∑ y ∈ C \ B, g y) / V + (∑ i ∈ S, g i.2) / V := by
    change (∑ y ∈ C, g y) / V - _ = _
    rw [hCB, hsum]
    ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Rigidity.Dirichlet
