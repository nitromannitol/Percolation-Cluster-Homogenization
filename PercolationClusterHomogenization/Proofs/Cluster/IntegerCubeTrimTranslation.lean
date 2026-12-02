import PercolationClusterHomogenization.Proofs.Cluster.GeneralInnerCells
import PercolationClusterHomogenization.Proofs.Partition.Translation
import PercolationClusterHomogenization.Proofs.Partition.LambdaScale

/-!
# The trim of a translated integer cube

A side-aligned translation of a triadic cell is valid even when the
ambient integer box is translated off the triadic lattice at its own
scale. This preserves the geometry of the trim for cells at the cap scale.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- The integer cube trimmed by the width `3^n` at each face. -/
def IntegerCube.triadicTrim (B : IntegerCube d) (n : ℕ) : IntegerCube d :=
  ⟨fun i => B.corner i + (3 : ℤ) ^ n, B.size - 2 * 3 ^ n⟩

theorem innerCube_eq_triadicTrim (U : TriadicCube d) (n : ℕ) :
    innerCube U n = U.toIntegerCube.triadicTrim n := rfl

theorem IntegerCube.triadicTrim_shift (B : IntegerCube d) (z : Vertex d) (n : ℕ) :
    (B.shift z).triadicTrim n = (B.triadicTrim n).shift z := by
  unfold IntegerCube.triadicTrim IntegerCube.shift
  congr 1
  funext i
  simp only [Pi.add_apply]
  ring

/-- The trim is contained in the original box. -/
theorem IntegerCube.triadicTrim_vertices_subset (B : IntegerCube d) (n : ℕ)
    (hsize : 2 * 3 ^ n ≤ B.size) :
    (B.triadicTrim n).vertices ⊆ B.vertices := by
  intro x hx
  rw [IntegerCube.mem_vertices]
  intro i
  have hxi := (IntegerCube.mem_vertices _ x).1 hx i
  change B.corner i + (3 : ℤ) ^ n ≤ x i ∧
    x i < B.corner i + (3 : ℤ) ^ n + ((B.size - 2 * 3 ^ n : ℕ) : ℤ) at hxi
  rw [Nat.cast_sub hsize] at hxi
  push_cast at hxi
  have hnonneg : 0 ≤ (3 : ℤ) ^ n := by positivity
  omega

/-- A point in the trim and a point outside the box differ by at least the
trim width in some coordinate. -/
theorem IntegerCube.exists_coord_distance_le_of_mem_triadicTrim (B : IntegerCube d) (n : ℕ)
    (hsize : 2 * 3 ^ n ≤ B.size) {x : Vertex d} (hx : x ∈ (B.triadicTrim n).vertices)
    {y : Vertex d} (hy : y ∉ B.vertices) :
    ∃ i, (3 : ℤ) ^ n ≤ |x i - y i| := by
  rw [IntegerCube.mem_vertices] at hy
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have hxi := (IntegerCube.mem_vertices _ x).1 hx i
  change B.corner i + (3 : ℤ) ^ n ≤ x i ∧
    x i < B.corner i + (3 : ℤ) ^ n + ((B.size - 2 * 3 ^ n : ℕ) : ℤ) at hxi
  rw [Nat.cast_sub hsize] at hxi
  push_cast at hxi
  refine ⟨i, ?_⟩
  by_cases hlo : B.corner i ≤ y i
  · have hhi := hi hlo
    rw [abs_sub_comm]
    exact (show (3 : ℤ) ^ n ≤ y i - x i by omega).trans (le_abs_self _)
  · exact (show (3 : ℤ) ^ n ≤ x i - y i by omega).trans (le_abs_self _)

/-- A cell of scale at most `n` meeting the trimmed part of a box
translated by a vector of `3^n ℤ^d` lies wholly in that trim. -/
theorem TriadicCube.vertices_subset_triadicTrim_shift {m n : ℕ} (hn : n < m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    {Q : TriadicCube d} (hQ : Q.scale ≤ n) {x : Vertex d} (hxQ : x ∈ Q.vertices)
    (hx : x ∈ (((originCube d m).toIntegerCube.shift z).triadicTrim n).vertices) :
    Q.vertices ⊆ ↑(((originCube d m).toIntegerCube.shift z).triadicTrim n).vertices := by
  let P := Q.shift (-z)
  let U := originCube d m
  have hP : P.scale ≤ n := hQ
  have hzQ : ∀ i, Q.side ∣ (-z) i :=
    fun i => dvd_neg.mpr (TriadicCube.side_dvd_of_scale_le hz hQ i)
  have hxP : x - z ∈ P.vertices := by
    simpa only [P, sub_eq_add_neg] using (TriadicCube.add_mem_shift_iff hzQ x).2 hxQ
  rw [IntegerCube.triadicTrim_shift, ← innerCube_eq_triadicTrim] at hx ⊢
  have htrans := (innerCube U n).isTranslate_shift_vertices z
  have hxU : x - z ∈ (innerCube U n).vertices := (htrans.sub_mem_iff x).2 hx
  obtain ⟨T, ⟨hT, hxT⟩, -⟩ := TriadicCube.existsUnique_mem d n (x - z)
  have hPT := TriadicCube.vertices_subset_of_mem_of_scale_le hxP hxT (hP.trans hT.ge)
  have hTU := TriadicCube.subset_innerCube (V := U) hn hT hxT hxU
  intro y hyQ
  have hyP : y - z ∈ P.vertices := by
    simpa only [P, sub_eq_add_neg] using (TriadicCube.add_mem_shift_iff hzQ y).2 hyQ
  exact (htrans.sub_mem_iff y).1 (hTU (hPT hyP))

/-- Below the cap scale, the threefold support of a cell meeting a point
with the cap margin is contained in the localization region. -/
theorem TriadicCube.centeredTriple_subset_of_coord_margin
    {Q : TriadicCube d} {U : Set (Vertex d)} {x : Vertex d} {n : ℕ}
    (hxQ : x ∈ Q.vertices) (hQ : Q.scale < n)
    (hdist : ∀ y ∉ U, ∃ i, (3 : ℤ) ^ n ≤ |x i - y i|) :
    Q.centeredTriple ⊆ U := by
  have hside : 3 * Q.side ≤ (3 : ℤ) ^ n := by
    calc
      3 * Q.side = (3 : ℤ) ^ (Q.scale + 1) := by
        change 3 * (3 : ℤ) ^ Q.scale = (3 : ℤ) ^ (Q.scale + 1)
        rw [pow_succ, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hQpos := Q.side_pos
  intro y hy
  by_contra! hnot
  obtain ⟨i, hi⟩ := hdist y hnot
  let a : ℤ := 2 * (y i - Q.center i)
  let b : ℤ := 2 * (Q.center i - x i)
  have ha : |a| < 3 * Q.side := hy i
  have hb : |b| < Q.side := by
    dsimp only [b]
    rw [show 2 * (Q.center i - x i) = -(2 * (x i - Q.center i)) by ring, abs_neg]
    exact hxQ i
  have heq : 2 * (y i - x i) = a + b := by dsimp only [a, b]; ring
  have hdiff : |2 * (y i - x i)| ≤ |a| + |b| := by
    rw [heq]
    exact abs_add_le a b
  rw [abs_sub_comm] at hi
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at hdiff
  linarith only [ha, hb, hi, hdiff, hside, hQpos]

/-- If the trim width fits strictly inside the box there is a trimmed
vertex. -/
theorem IntegerCube.triadicTrim_vertices_nonempty (B : IntegerCube d) (n : ℕ)
    (hsize : 2 * 3 ^ n < B.size) : (B.triadicTrim n).vertices.Nonempty := by
  refine ⟨(B.triadicTrim n).corner, (IntegerCube.mem_vertices _ _).2 fun i => ⟨le_rfl, ?_⟩⟩
  have hpos : 0 < (B.triadicTrim n).size := Nat.sub_pos_of_lt hsize
  exact lt_add_of_pos_right _ (by exact_mod_cast hpos)

/-- A cell at scale at most the cap that meets the translated box stays
in that box. The shift only has to be aligned with the cap scale. -/
theorem TriadicCube.vertices_subset_integerCube_shift {m n : ℕ} (hn : n ≤ m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    {Q : TriadicCube d} (hQ : Q.scale ≤ n) {x : Vertex d} (hxQ : x ∈ Q.vertices)
    (hx : x ∈ ((originCube d m).toIntegerCube.shift z).vertices) :
    Q.vertices ⊆ ↑((originCube d m).toIntegerCube.shift z).vertices := by
  let P := Q.shift (-z)
  let U := originCube d m
  have hP : P.scale ≤ U.scale := hQ.trans hn
  have hzQ : ∀ i, Q.side ∣ (-z) i :=
    fun i => dvd_neg.mpr (TriadicCube.side_dvd_of_scale_le hz hQ i)
  have hxP : x - z ∈ P.vertices := by
    simpa only [P, sub_eq_add_neg] using (TriadicCube.add_mem_shift_iff hzQ x).2 hxQ
  have htrans := U.toIntegerCube.isTranslate_shift_vertices z
  have hxU : x - z ∈ U.vertices :=
    (U.mem_toIntegerCube_vertices _).1 ((htrans.sub_mem_iff x).2 hx)
  have hPU := TriadicCube.vertices_subset_of_mem_of_scale_le hxP hxU hP
  intro y hyQ
  have hyP : y - z ∈ P.vertices := by
    simpa only [P, sub_eq_add_neg] using (TriadicCube.add_mem_shift_iff hzQ y).2 hyQ
  exact (htrans.sub_mem_iff y).1 ((U.mem_toIntegerCube_vertices _).2 (hPU hyP))

end Rigidity.Percolation
