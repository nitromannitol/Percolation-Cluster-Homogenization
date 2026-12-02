import PercolationClusterHomogenization.Proofs.Dirichlet.CubeTiling
import PercolationClusterHomogenization.Proofs.Cluster.CoarseSobolev

/-!
# Sums of moving-cube energy averages

The power of a nonnegative moving-cube average is bounded by the corresponding
power average. Summing the translates gives a bound with coefficient one,
which also controls functions bounded pointwise by an average plus a constant.
-/

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation

namespace Rigidity.Dirichlet

variable {d : ℕ}

/-- A moving cube average is a contraction in every finite `L^q` sum, `q ≥ 1`, when the
translated cubes above `A` are contained in `B`. -/
theorem sum_cubeAverage_rpow_le (A B : Finset (Vertex d)) {N : ℕ} (hN : 0 < N)
    (e : Vertex d → ℝ) (he : ∀ x, 0 ≤ e x) {q : ℝ} (hq : 1 ≤ q)
    (hB : ∀ x ∈ A, (cornerCube x N).vertices ⊆ B) :
    ∑ x ∈ A, cubeAverage N e x ^ q ≤ ∑ y ∈ B, e y ^ q := by
  have hV : (0 : ℝ) < (N : ℝ) ^ d := by positivity
  have hcard (x : Vertex d) : (((cornerCube x N).vertices.card : ℕ) : ℝ) = (N : ℝ) ^ d := by
    rw [card_vertices]
    simp [cornerCube]
  have hjensen (x : Vertex d) : cubeAverage N e x ^ q ≤
      (∑ y ∈ (cornerCube x N).vertices, e y ^ q) / (N : ℝ) ^ d := by
    have hsum : 0 ≤ ∑ y ∈ (cornerCube x N).vertices, e y := Finset.sum_nonneg fun y _ => he y
    rw [cubeAverage, Real.div_rpow hsum hV.le, div_le_div_iff₀ (by positivity) hV]
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (cornerCube x N).vertices
      (f := e) hq (fun y _ => he y)
    rw [hcard x] at h
    calc (∑ y ∈ (cornerCube x N).vertices, e y) ^ q * (N : ℝ) ^ d
        ≤ ((N : ℝ) ^ d) ^ (q - 1) * (∑ y ∈ (cornerCube x N).vertices, e y ^ q) *
            (N : ℝ) ^ d := mul_le_mul_of_nonneg_right h hV.le
      _ = (∑ y ∈ (cornerCube x N).vertices, e y ^ q) * ((N : ℝ) ^ d) ^ q := by
          rw [mul_comm (((N : ℝ) ^ d) ^ (q - 1)), mul_assoc,
            ← Real.rpow_add_one hV.ne', sub_add_cancel]
  have hshift : ∀ x ∈ A, ∀ o ∈ (cornerCube 0 N).vertices, x + o ∈ B := by
    intro x hx o ho
    apply hB x hx
    rw [IntegerCube.mem_vertices] at ho ⊢
    simp only [cornerCube, Pi.zero_apply, zero_add, Pi.add_apply] at ho ⊢
    intro i
    constructor <;> linarith [(ho i).1, (ho i).2]
  have htrans := sum_translates_le A B N (fun x => e x ^ q)
    (fun x => Real.rpow_nonneg (he x) _) hshift
  calc ∑ x ∈ A, cubeAverage N e x ^ q
      ≤ ∑ x ∈ A, (∑ y ∈ (cornerCube x N).vertices, e y ^ q) / (N : ℝ) ^ d :=
        Finset.sum_le_sum fun x _ => hjensen x
    _ = (∑ x ∈ A, ∑ y ∈ (cornerCube x N).vertices, e y ^ q) / (N : ℝ) ^ d := by
        rw [Finset.sum_div]
    _ ≤ ((N : ℝ) ^ d * ∑ y ∈ B, e y ^ q) / (N : ℝ) ^ d :=
        div_le_div_of_nonneg_right htrans hV.le
    _ = ∑ y ∈ B, e y ^ q := by field_simp

/-- Summing a pointwise estimate by a moving cube average preserves coefficient one in the
linear estimate and gives the standard two-term real-power estimate. -/
theorem sum_of_le_cubeAverage_add (A B : Finset (Vertex d)) {N : ℕ} (hN : 0 < N)
    (e F : Vertex d → ℝ) (he : ∀ x, 0 ≤ e x) (hF : ∀ x ∈ A, 0 ≤ F x)
    {c J q : ℝ} (hc : 0 < c) (hJ : 0 ≤ J) (hq : 1 ≤ q)
    (hB : ∀ x ∈ A, (cornerCube x N).vertices ⊆ B)
    (hpoint : ∀ x ∈ A, c * F x ≤ cubeAverage N e x + J) :
    c * (∑ x ∈ A, F x) ≤ (∑ y ∈ B, e y) + A.card * J ∧
      (∑ x ∈ A, F x ^ q) ≤ c ^ (-q) * (2 : ℝ) ^ (q - 1) *
        ((∑ y ∈ B, e y ^ q) + A.card * J ^ q) := by
  have havg : ∀ x, 0 ≤ cubeAverage N e x := fun x =>
    div_nonneg (Finset.sum_nonneg fun y _ => he y) (by positivity)
  have havg1 : (∑ x ∈ A, cubeAverage N e x) ≤ ∑ y ∈ B, e y := by
    simpa only [Real.rpow_one] using sum_cubeAverage_rpow_le A B hN e he (q := 1) le_rfl hB
  have havgq := sum_cubeAverage_rpow_le A B hN e he hq hB
  constructor
  · calc c * (∑ x ∈ A, F x) = ∑ x ∈ A, c * F x := Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ A, (cubeAverage N e x + J) := Finset.sum_le_sum hpoint
      _ = (∑ x ∈ A, cubeAverage N e x) + A.card * J := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add_left havg1 _
  · have hq0 : 0 ≤ q := by linarith
    have hpt (x : Vertex d) (hx : x ∈ A) : F x ^ q ≤
        c ^ (-q) * ((2 : ℝ) ^ (q - 1) * (cubeAverage N e x ^ q + J ^ q)) := by
      have hbound : F x ≤ (cubeAverage N e x + J) / c := by
        apply (le_div_iff₀ hc).2
        simpa only [mul_comm] using hpoint x hx
      calc F x ^ q ≤ ((cubeAverage N e x + J) / c) ^ q :=
            Real.rpow_le_rpow (hF x hx) hbound hq0
        _ = c ^ (-q) * (cubeAverage N e x + J) ^ q := by
            rw [Real.div_rpow (add_nonneg (havg x) hJ) hc.le, Real.rpow_neg hc.le]
            ring
        _ ≤ c ^ (-q) * ((2 : ℝ) ^ (q - 1) * (cubeAverage N e x ^ q + J ^ q)) :=
            mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow_mul (havg x) hJ hq) (by positivity)
    calc ∑ x ∈ A, F x ^ q ≤
          ∑ x ∈ A, c ^ (-q) * ((2 : ℝ) ^ (q - 1) * (cubeAverage N e x ^ q + J ^ q)) :=
            Finset.sum_le_sum hpt
      _ = c ^ (-q) * (2 : ℝ) ^ (q - 1) *
          ((∑ x ∈ A, cubeAverage N e x ^ q) + A.card * J ^ q) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left havgq _) (by positivity)

end Rigidity.Dirichlet
