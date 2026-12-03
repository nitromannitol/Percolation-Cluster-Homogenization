import PercolationClusterHomogenization.Proofs.Multiscale.Cube
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundary faces of centered lattice cubes

The missing positive coordinate edges are based on the last coordinate face.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.Multiscale
open Filter
open scoped BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

/-- A positive coordinate edge leaves a cube precisely at its last face. -/
theorem add_unitVec_not_mem_cube_iff {d : ℕ} (k : ℕ) (z x : Vertex d) (i : Fin d)
    (hx : x ∈ cube k z) :
    x + unitVec i ∉ cube k z ↔ x i = cubeCorner k z i + 3 ^ k - 1 := by
  rw [mem_cube_iff_corner] at hx
  rw [mem_cube_iff_corner]
  simp only [Pi.add_apply, unitVec, Pi.single_apply]
  constructor
  · intro h
    by_contra hne
    apply h
    intro j
    by_cases hji : j = i
    · subst j
      simp only [↓reduceIte]
      have hj := hx i
      omega
    · simp only [hji, ↓reduceIte, add_zero]
      exact hx j
  · intro h hout
    have hi := hout i
    simp only [↓reduceIte] at hi
    omega

/-- The last face of a centered triadic cube contains `(3^k)^(d-1)` vertices. -/
theorem card_cube_lastFace {d : ℕ} (k : ℕ) (i : Fin d) :
    ((cube k (0 : Vertex d)).filter fun x => x + unitVec i ∉ cube k 0).card =
      (3 ^ k) ^ (d - 1) := by
  have heq : (cube k (0 : Vertex d)).filter (fun x => x + unitVec i ∉ cube k 0) =
      (cube k (0 : Vertex d)).filter
        (fun x => x i = -((3 : ℤ) ^ k / 2) + 3 ^ k - 1) := by
    apply Finset.filter_congr
    intro x hx
    simpa [cubeCorner] using add_unitVec_not_mem_cube_iff k (0 : Vertex d) x i hx
  rw [heq, cube_eq_piFinset]
  simp only [cubeCorner, Pi.zero_apply, mul_zero, zero_sub]
  have hpow : (0 : ℤ) < 3 ^ k := by positivity
  have hmem : -((3 : ℤ) ^ k / 2) + 3 ^ k - 1 ∈
      Finset.Ico (-((3 : ℤ) ^ k / 2)) (-((3 : ℤ) ^ k / 2) + 3 ^ k) := by
    simp only [Finset.mem_Ico]
    omega
  rw [Fintype.card_filter_piFinset_const_eq_of_mem _ i hmem]
  rw [Int.card_Ico, add_sub_cancel_left]
  have hc : (3 : ℤ) ^ k = (((3 : ℕ) ^ k : ℕ) : ℤ) := by norm_cast
  rw [hc, Int.toNat_natCast, Fintype.card_fin]

/-- The fraction of vertices missing a positive coordinate edge is the inverse side length. -/
theorem cube_missing_edge_fraction {d : ℕ} (k : ℕ) (i : Fin d) :
    (((cube k (0 : Vertex d)).filter fun x => x + unitVec i ∉ cube k 0).card : ℝ) *
      ((cube k (0 : Vertex d)).card : ℝ)⁻¹ = ((3 : ℝ) ^ k)⁻¹ := by
  rw [card_cube_lastFace, card_cube]
  push_cast
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by subst d; exact Fin.elim0 i)
  have hp : ((3 : ℝ) ^ k) ^ d = (3 : ℝ) ^ k * ((3 : ℝ) ^ k) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    ring
  rw [hp]
  have hn : (3 : ℝ) ^ k ≠ 0 := by positivity
  have hn2 : ((3 : ℝ) ^ k) ^ (d - 1) ≠ 0 := pow_ne_zero _ hn
  field_simp

/-- Removing positive edges changes a bounded coordinate sample mean by at most the
bound times the inverse side length. -/
theorem abs_cube_mean_sub_edge_mean_le {d : ℕ} (k : ℕ) (i : Fin d)
    (g : Vertex d → ℝ) (C : ℝ)
    (hg : ∀ x ∈ cube k (0 : Vertex d), |g x| ≤ C) :
    |((cube k (0 : Vertex d)).card : ℝ)⁻¹ * ∑ x ∈ cube k 0, g x -
      ((cube k (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ x ∈ cube k 0, (if x + unitVec i ∈ cube k 0 then g x else 0)| ≤
      C * ((3 : ℝ) ^ k)⁻¹ := by
  let s := cube k (0 : Vertex d)
  let t := s.filter fun x => x + unitVec i ∉ s
  have ht : ∑ x ∈ t, |g x| ≤ (t.card : ℝ) * C := by
    calc
      _ ≤ ∑ _x ∈ t, C := Finset.sum_le_sum fun x hx => hg x (Finset.mem_filter.mp hx).1
      _ = _ := by simp
  have hs : (∑ x ∈ s, g x) -
      (∑ x ∈ s, if x + unitVec i ∈ s then g x else 0) = ∑ x ∈ t, g x := by
    have hh := Finset.sum_filter_add_sum_filter_not s (fun x => x + unitVec i ∉ s) g
    simp only [not_not] at hh
    rw [← Finset.sum_filter]
    change (∑ x ∈ s, g x) - ∑ x ∈ s.filter (fun x => x + unitVec i ∈ s), g x = _
    change (∑ x ∈ t, g x) + (∑ x ∈ s.filter (fun x => x + unitVec i ∈ s), g x) = _ at hh
    linarith
  have hn : 0 ≤ ((s.card : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    _ = ((s.card : ℝ)⁻¹) * |∑ x ∈ t, g x| := by
      rw [← mul_sub, hs, abs_mul, abs_of_nonneg hn]
    _ ≤ ((s.card : ℝ)⁻¹) * ((t.card : ℝ) * C) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs g t).trans ht) hn
    _ = C * ((3 : ℝ) ^ k)⁻¹ := by
      have hf := cube_missing_edge_fraction k i
      change (t.card : ℝ) * (s.card : ℝ)⁻¹ = _ at hf
      rw [← hf]
      ring

/-- Uniformly bounded lattice samples have vanishing normalized boundary omission. -/
theorem tendsto_cube_mean_sub_edge_mean {d : ℕ} (m : ℕ) (i : Fin d)
    (g : ℕ → Vertex d → ℝ) (C : ℝ)
    (hg : ∀ᶠ N in atTop, ∀ x ∈ cube (m + N) (0 : Vertex d), |g N x| ≤ C) :
    Tendsto (fun N : ℕ =>
      ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ * ∑ x ∈ cube (m + N) 0, g N x -
      ((cube (m + N) (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ x ∈ cube (m + N) 0,
          (if x + unitVec i ∈ cube (m + N) 0 then g N x else 0)) atTop (𝓝 0) := by
  have hm : Tendsto (fun N : ℕ => ((3 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by positivity)
        (show (3 : ℝ)⁻¹ < 1 by norm_num))
  have hb : Tendsto (fun N : ℕ => C * ((3 : ℝ) ^ (m + N))⁻¹) atTop (𝓝 0) := by
    simpa [pow_add, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_const_nhds.mul hm : Tendsto
        (fun N : ℕ => (C * ((3 : ℝ) ^ m)⁻¹) * ((3 : ℝ) ^ N)⁻¹) atTop (𝓝 _))
  apply squeeze_zero_norm' _ hb
  filter_upwards [hg] with N hN
  simpa only [Real.norm_eq_abs] using
    abs_cube_mean_sub_edge_mean_le (m + N) i (g N) C hN

/-- The normalized discrete gradient energy is the sum of the normalized positive-edge
coordinate energies. -/
theorem cube_mean_gradNormSq_eq {d : ℕ} (k : ℕ) (u : Vertex d → ℝ) :
    ((cube k (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ x ∈ cube k 0, gradNormSq (cube k 0) u x =
      ((cube k (0 : Vertex d)).card : ℝ)⁻¹ *
        ∑ i : Fin d, ∑ x ∈ cube k 0,
          (if x + unitVec i ∈ cube k 0 then (u (x + unitVec i) - u x) ^ 2 else 0) := by
  rw [sum_gradNormSq, edgeEnergy, Finset.sum_comm]

end PercolationClusterHomogenization.Continuum
