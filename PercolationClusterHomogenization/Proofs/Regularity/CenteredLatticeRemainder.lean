import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonDifferences

/-!
# Remainders for centered lattice differences

A function whose centered differences vanish at the center is controlled on a box
by higher differences on an enlarged box.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb

variable {d : ℕ}

/-- A bound on forward differences in a box controls differences from its center. -/
private theorem abs_sub_le_of_fwd_supBox (f : (Fin d → ℤ) → ℝ) {z x : Fin d → ℤ} {m : ℕ}
    (hx : x ∈ supBox z m) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y ∈ supBox z m, ∀ i, |fwd i f y| ≤ M) :
    |f x - f z| ≤ 2 * d * m * M := by
  let c : Fin d → ℤ := fun i => min (x i) (z i)
  simp only [supBox, Fintype.mem_piFinset, Finset.mem_Icc] at hx
  have hc : ∀ i, z i - m ≤ c i := fun i =>
    le_min (hx i).1 (by omega)
  have bound {w : Fin d → ℤ} (hcw : ∀ i, c i ≤ w i)
      (hmw : ∀ i, w i - c i ≤ m) (hw : ∀ i, w i ≤ z i + m) :
      |f w - f c| ≤ d * m * M := by
    have hlocal (y : Fin d → ℤ) (hy : ∀ i, c i ≤ y i ∧ y i ≤ w i) :
        ∀ i, |fwd i f y| ≤ M := by
      apply h y
      simp only [supBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(hc i).trans (hy i).1, (hy i).2.trans (hw i)⟩
    have he := abs_cornerPoint_sub_le f hcw hmw hM hlocal univ
    simpa only [cornerPoint_univ, card_univ, Fintype.card_fin] using he
  have hxc := bound (fun i => min_le_left (x i) (z i)) (fun i => by
    dsimp [c]
    have hxi := (hx i).2
    by_cases hi : x i ≤ z i
    · rw [min_eq_left hi]; omega
    · rw [min_eq_right (by omega)]; omega) (fun i => (hx i).2)
  have hzc := bound (fun i => min_le_right (x i) (z i)) (fun i => by
    have hi := hc i
    omega) (fun i => by omega)
  calc
    |f x - f z| ≤ |f x - f c| + |f c - f z| := abs_sub_le _ _ _
    _ = |f x - f c| + |f z - f c| := by rw [abs_sub_comm (f c) (f z)]
    _ ≤ d * m * M + d * m * M := add_le_add hxc hzc
    _ = _ := by ring

private theorem mem_supBox_add_shift {z y : Fin d → ℤ} {m : ℕ}
    (hy : y ∈ supBox z m) (a : Fin d →₀ ℕ) (i : Fin d) :
    y + latticeDifferenceShift a i • unit i ∈ supBox z (m + 1) := by
  simp only [supBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
  intro j
  obtain ⟨hlo, hhi⟩ := hy j
  rcases latticeDifferenceShift_eq_zero_or_one a i with hshift | hshift
  · simp only [hshift, zero_smul, add_zero, Nat.cast_add, Nat.cast_one]
    omega
  · simp only [hshift, one_smul, Pi.add_apply, unit, Pi.single_apply, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega

private theorem latticeDegree_add_single (a : Fin d →₀ ℕ) (i : Fin d) :
    (a + Finsupp.single i 1).sum (fun _ n => n) = a.sum (fun _ n => n) + 1 := by
  have h := (latticeDirectionList_add_single_perm a i).length_eq
  rw [latticeDirectionList_length, List.length_cons, latticeDirectionList_length] at h
  exact h

/-- Recover a centered difference of lower order from higher differences on a larger box, when
the lower-order differences vanish at the center. -/
theorem abs_centeredLatticeDifference_le_of_zero_at
    (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) {N : ℕ}
    (hzero : ∀ b : Fin d →₀ ℕ, b.sum (fun _ n => n) < N → centeredLatticeDifference b f z = 0)
    {M : ℝ} (hM : 0 ≤ M) (j m : ℕ) {a : Fin d →₀ ℕ}
    (ha : a.sum (fun _ n => n) + j = N)
    (hbound : ∀ b : Fin d →₀ ℕ, b.sum (fun _ n => n) = N →
      ∀ y ∈ supBox z (m + j), |centeredLatticeDifference b f y| ≤ M)
    {x : Fin d → ℤ} (hx : x ∈ supBox z m) :
    |centeredLatticeDifference a f x| ≤ ((2 : ℝ) * d * (m + j : ℕ)) ^ j * M := by
  induction j generalizing m a x with
  | zero =>
    simpa only [Nat.add_zero, pow_zero, one_mul] using hbound a (by simpa using ha) x hx
  | succ j ih =>
    let B : ℝ := 2 * d * (m + (j + 1) : ℕ)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hzeroa := hzero a (by omega)
    have hrad : m + 1 + j = m + (j + 1) := by omega
    have hforward (y : Fin d → ℤ) (hy : y ∈ supBox z m) (i : Fin d) :
        |fwd i (centeredLatticeDifference a f) y| ≤ B ^ j * M := by
      rw [fwd, centeredLatticeDifference_fwd]
      have hb : (a + Finsupp.single i 1).sum (fun _ n => n) + j = N := by
        rw [latticeDegree_add_single]
        omega
      have h := ih (m + 1) hb (by simpa only [hrad] using hbound)
        (mem_supBox_add_shift hy a i)
      simpa only [B, hrad] using h
    have hlocal := abs_sub_le_of_fwd_supBox (centeredLatticeDifference a f) hx
      (mul_nonneg (pow_nonneg hB j) hM) hforward
    rw [hzeroa, sub_zero] at hlocal
    have hmB : (2 : ℝ) * d * m ≤ B := by
      dsimp only [B]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)
    calc
      _ ≤ (2 : ℝ) * d * m * (B ^ j * M) := hlocal
      _ ≤ B * (B ^ j * M) := mul_le_mul_of_nonneg_right hmB (by positivity)
      _ = B ^ (j + 1) * M := by rw [pow_succ']; ring

/-- The value of a function with vanishing centered differences of orders below `N`
is bounded by its differences of order `N`. -/
theorem abs_le_of_centeredLatticeDifference_zero_at
    (f : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) {N m : ℕ}
    (hzero : ∀ b : Fin d →₀ ℕ, b.sum (fun _ n => n) < N → centeredLatticeDifference b f z = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ b : Fin d →₀ ℕ, b.sum (fun _ n => n) = N →
      ∀ y ∈ supBox z (m + N), |centeredLatticeDifference b f y| ≤ M)
    {x : Fin d → ℤ} (hx : x ∈ supBox z m) :
    |f x| ≤ ((2 : ℝ) * d * (m + N : ℕ)) ^ N * M := by
  have h := abs_centeredLatticeDifference_le_of_zero_at f z hzero hM N m
    (a := 0) (by simp) hbound hx
  simpa only [centeredLatticeDifference_zero] using h

end Rigidity.Proofs.Regularity
