import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxTailSupport
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuClosureMajorants
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalMajorants

/-!
# Deterministic discrepancy bounds on translated cubes

The energy and coarsened-gradient discrepancies are bounded by global
partition-size moments throughout the partition event.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {m n : ℕ} {z : Vertex d}

private theorem finiteClusterForm_sub_le {S : Finset (Vertex d)} (u v : FiniteClusterFun S) :
    finiteClusterForm ω S (u - v) (u - v) ≤
      2 * finiteClusterForm ω S u u + 2 * finiteClusterForm ω S v v := by
  have h := finiteClusterForm_self_nonneg (ω := ω) (u + v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
  rw [finiteClusterForm_symm v u] at h ⊢
  linarith

private theorem gradNormIn_sub_le (D : Finset (Vertex d)) (f g : Vertex d → ℝ) (x : Vertex d) :
    gradNormIn (nearestNeighborGraph d) D (f - g) x ≤
      gradNormIn (nearestNeighborGraph d) D f x + gradNormIn (nearestNeighborGraph d) D g x := by
  let a (y : Vertex d) := if (nearestNeighborGraph d).Adj x y then f x - f y else 0
  let b (y : Vertex d) := if (nearestNeighborGraph d).Adj x y then -(g x - g y) else 0
  have h := Real.Lp_add_le D a b (p := 2) (by norm_num)
  have hsum : (∑ y ∈ D, |a y + b y| ^ (2 : ℝ)) =
      ∑ y ∈ D, if (nearestNeighborGraph d).Adj x y then ((f - g) x - (f - g) y) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [a, b]
    split_ifs
    · simp only [Real.rpow_two, sq_abs, Pi.sub_apply]
      congr 1
      ring
    · norm_num
  have ha : (∑ y ∈ D, |a y| ^ (2 : ℝ)) =
      ∑ y ∈ D, if (nearestNeighborGraph d).Adj x y then (f x - f y) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [a]
    split_ifs
    · simp only [Real.rpow_two, sq_abs]
    · norm_num
  have hb : (∑ y ∈ D, |b y| ^ (2 : ℝ)) =
      ∑ y ∈ D, if (nearestNeighborGraph d).Adj x y then (g x - g y) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [b]
    split_ifs
    · simp only [Real.rpow_two, sq_abs, neg_sq]
    · norm_num
  rw [hsum, ha, hb] at h
  simp only [← Real.sqrt_eq_rpow] at h
  unfold gradNormIn
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1 / 2))]

/-- On the partition event, the normalized energy discrepancy is bounded
by the global partition-size moment on the box. -/
theorem translatedCubeMuEnergyDiscrepancy_le_partitionSizeSum
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    translatedCubeMuEnergyDiscrepancy ω z hd hn hz q ≤
      (8 * (d : ℝ)) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        (partitionSizeSum ω (translatedCube m z).vertices (2 * (d - 1)) /
          (translatedCube m z).vertices.card) := by
  let B := translatedCube m z
  let J := partitionClosureClusterVertices ω B.vertices
  let L := boxLocalCrossingClusterVertices ω B n
  let u := partitionClosureMuMinimizer ω B.vertices hd B.latticeConnected q
  let v := translatedCubeLocalMuMinimizer ω z hd hn hz q
  let M := partitionSizeSum ω B.vertices (2 * (d - 1))
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hN : 0 < (B.vertices.card : ℝ) := translatedCube_card_pos z
  by_cases hC : L = J
  · have hJ : J ⊆ B.vertices := by
      rw [← hC]
      exact Finset.filter_subset _ _
    have hmoment : partitionSizeSum ω J (2 * (d - 1)) ≤ M :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ fun x _ _ =>
        pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _
    have hglobal : finiteClusterForm ω J u u ≤ 2 * (d : ℝ) * H ^ 2 * C ^ 2 * M :=
      (finiteClusterForm_partitionClosureMuMinimizer_le hd hP B.vertices B.latticeConnected q).trans
        (mul_le_mul_of_nonneg_left hmoment (by positivity))
    have hlocal : finiteClusterForm ω J (cast (congrArg FiniteClusterFun hC) v)
        (cast (congrArg FiniteClusterFun hC) v) ≤ 2 * (d : ℝ) * H ^ 2 * C ^ 2 * M := by
      exact (finiteClusterForm_cast (ω := ω) hC v v).trans_le
        (finiteClusterForm_translatedCubeLocalMuMinimizer_le hd hn hz hP q)
    have htri := finiteClusterForm_sub_le (ω := ω) u (cast (congrArg FiniteClusterFun hC) v)
    have hbound : finiteClusterForm ω J (u - cast (congrArg FiniteClusterFun hC) v)
        (u - cast (congrArg FiniteClusterFun hC) v) ≤ 8 * (d : ℝ) * H ^ 2 * C ^ 2 * M := by
      nlinarith only [htri, hglobal, hlocal]
    change translatedCubeMuEnergyDiscrepancy ω z hd hn hz q ≤ 8 * (d : ℝ) * H ^ 2 * C ^ 2 *
      (M / (B.vertices.card : ℝ))
    rw [translatedCubeMuEnergyDiscrepancy, dif_pos hC]
    exact (div_le_div_of_nonneg_right hbound hN.le).trans_eq (by ring)
  · rw [translatedCubeMuEnergyDiscrepancy, dif_neg hC]
    positivity

/-- On the partition event, the mean trimmed coarsened-gradient discrepancy
is bounded by a higher global partition-size moment on the box. -/
theorem translatedCubeMuGradientDiscrepancy_le_partitionSizeSum
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    translatedCubeMuGradientDiscrepancy ω z hd hn hz q ≤
      2 * (3 : ℝ) ^ d * √(2 * (d : ℝ)) * (∑ i, |q i|) * coarseGradConstant d ^ 2 *
        (partitionSizeSum ω (translatedCube m z).vertices (2 * (d - 1) + d) /
          (translatedCube m z).vertices.card) := by
  let B := translatedCube m z
  let D := (B.triadicTrim n).vertices
  let J := partitionClosureClusterVertices ω B.vertices
  let T := partitionClosure ω B.vertices
  let u := partitionClosureMuMinimizer ω B.vertices hd B.latticeConnected q
  let v := translatedCubeLocalMuMinimizer ω z hd hn hz q
  let f := partitionClosureCoarsen ω B.vertices u
  let g := boxLocalCoarsen ω B n v
  let M := partitionSizeSum ω B.vertices (2 * (d - 1) + d)
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  let Q := √(2 * (d : ℝ)) * H * C ^ 2
  have hN : 0 < (B.vertices.card : ℝ) := translatedCube_card_pos z
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hQ : 0 ≤ Q := by dsimp [Q, H]; positivity
  have hD : D ⊆ B.vertices :=
    B.triadicTrim_vertices_subset n (two_mul_three_pow_lt_translatedCube_size hn z).le
  have hBT : B.vertices ⊆ T := by
    intro x hx
    exact mem_partitionClosure.2 ⟨x, hx, mem_partitionCube hP x⟩
  have hDT : D ⊆ T := hD.trans hBT
  have hglobalMoment : partitionSizeSum ω J (2 * (d - 1)) ≤ M :=
    partitionSizeSum_partitionClosureClusterVertices_le hP B.vertices (2 * (d - 1))
  have hlocalMoment : partitionSizeSum ω B.vertices (2 * (d - 1)) ≤ M :=
    partitionSizeSum_le_of_exponent_le hP B.vertices (Nat.le_add_right _ _)
  have hglobal : (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D f x) ≤ Q * M := by
    calc _ ≤ ∑ x ∈ T, gradNormIn (nearestNeighborGraph d) T f x :=
          sum_gradNormIn_le_of_subset (nearestNeighborGraph d) hDT f
      _ ≤ Q * partitionSizeSum ω J (2 * (d - 1)) :=
          sum_gradNormIn_partitionClosureCoarsen_minimizer_le hd hP B.vertices B.latticeConnected q
      _ ≤ Q * M := mul_le_mul_of_nonneg_left hglobalMoment hQ
  have hlocal : (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D g x) ≤ Q * M :=
    (sum_gradNormIn_translatedCubeLocalMuMinimizer_le hd hn hz hP q).trans
      (mul_le_mul_of_nonneg_left hlocalMoment hQ)
  have hsum : (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D (f - g) x) ≤ 2 * Q * M := by
    calc _ ≤ ∑ x ∈ D, (gradNormIn (nearestNeighborGraph d) D f x +
          gradNormIn (nearestNeighborGraph d) D g x) :=
        Finset.sum_le_sum fun x _ => gradNormIn_sub_le D f g x
      _ = (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D f x) +
          ∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D g x := Finset.sum_add_distrib
      _ ≤ 2 * Q * M := by linarith
  change (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D (f - g) x) / (D.card : ℝ) ≤ _
  calc _ ≤ (3 : ℝ) ^ d * ((∑ x ∈ D,
        gradNormIn (nearestNeighborGraph d) D (f - g) x) / B.vertices.card) :=
      div_translatedCube_trim_card_le hn z (Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _)
    _ ≤ (3 : ℝ) ^ d * ((2 * Q * M) / B.vertices.card) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hN.le) (by positivity)
    _ = _ := by dsimp [Q, H, C, M, B]; ring

end Rigidity.Percolation
