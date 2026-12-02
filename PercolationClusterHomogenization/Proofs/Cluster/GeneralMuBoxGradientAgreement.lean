import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxComparison
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuCoarsenedGradient
import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureGradientFirstMoment

/-!
# Gradient discrepancy on agreement in a translated cube

On agreement the two coarsenings use one anchor map on the trim.
Their difference is controlled by the common-cluster energy and a
partition-size moment on the original box.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {m n : ℕ}

theorem translatedCube_card_pos (z : Vertex d) :
    0 < ((translatedCube m z).vertices.card : ℝ) := by
  rw [IntegerCube.card_vertices_eq]
  change 0 < (((3 ^ m) ^ d : ℕ) : ℝ)
  positivity

/-- The trim of a translated cube has at least a fraction `3^(-d)` of
its vertices. -/
theorem div_translatedCube_trim_card_le (hn : n < m) (z : Vertex d) {X : ℝ} (hX : 0 ≤ X) :
    X / (((translatedCube m z).triadicTrim n).vertices.card : ℝ) ≤
      (3 : ℝ) ^ d * (X / ((translatedCube m z).vertices.card : ℝ)) := by
  let B := translatedCube m z
  have hm : (3 : ℕ) ^ (n + 1) ≤ 3 ^ m :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at hm
  have hsize : B.size ≤ 3 * (B.triadicTrim n).size := by
    change (3 : ℕ) ^ m ≤ 3 * (3 ^ m - 2 * 3 ^ n)
    omega
  have hsize' : (B.size : ℝ) ≤ 3 * (B.triadicTrim n).size := by exact_mod_cast hsize
  have hcard : (B.vertices.card : ℝ) ≤ (3 : ℝ) ^ d * ((B.triadicTrim n).vertices.card : ℝ) := by
    rw [IntegerCube.card_vertices_eq, IntegerCube.card_vertices_eq, Nat.cast_pow, Nat.cast_pow,
      ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsize' _
  have hB := translatedCube_card_pos (m := m) z
  have hD : 0 < ((B.triadicTrim n).vertices.card : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
      (hB.trans_le hcard)
  apply (div_le_iff₀ hD).2
  calc
    X = (X / (B.vertices.card : ℝ)) * B.vertices.card := (div_mul_cancel₀ _ hB.ne').symm
    _ ≤ (X / (B.vertices.card : ℝ)) * ((3 : ℝ) ^ d * ((B.triadicTrim n).vertices.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard (div_nonneg hX hB.le)
    _ = _ := by ring

/-- On agreement of the partitions the trimmed gradient discrepancy is
bounded by the energy discrepancy and the box partition moment. -/
theorem translatedCubeMuGradientDiscrepancy_le_of_agreement
    {z : Vertex d} (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hP : PartitionEvent ω)
    (hsmall : ∀ x ∈ (translatedCube m z).vertices, (partitionCube ω x).scale < n)
    (hagree : ∀ x ∈ ((translatedCube m z).triadicTrim n).vertices,
      localCappedPartitionCube ω ↑(translatedCube m z).vertices n x = partitionCube ω x)
    (q : Fin d → ℝ) :
    translatedCubeMuGradientDiscrepancy ω z hd hn hz q ≤
      (3 : ℝ) ^ d * coarseGradConstant d *
        √(partitionSizeSum ω (translatedCube m z).vertices (2 * (d - 1)) /
          ((translatedCube m z).vertices.card : ℝ)) *
        √(translatedCubeMuEnergyDiscrepancy ω z hd hn hz q) := by
  let B := translatedCube m z
  let S := B.vertices
  let D := (B.triadicTrim n).vertices
  let V : ℝ := S.card
  let J := partitionClosureClusterVertices ω S
  let G := nearestNeighborGraph d
  have hD : D ⊆ S :=
    B.triadicTrim_vertices_subset n (two_mul_three_pow_lt_translatedCube_size hn z).le
  have hV : 0 < V := translatedCube_card_pos z
  have hcl : partitionClosure ω S = S :=
    partitionClosure_translatedCube_eq_of_cell_scale_le hP hn.le hz (fun x hx => (hsmall x hx).le)
  have hJ : J ⊆ S := by rw [← hcl]; exact Finset.filter_subset _ _
  have hC := boxLocalCrossingClusterVertices_eq_partitionClosureClusterVertices hd hP hn hz hsmall hagree
  let u := partitionClosureMuMinimizer ω S hd B.latticeConnected q
  let v := translatedCubeLocalMuMinimizer ω z hd hn hz q
  let e := u - cast (congrArg FiniteClusterFun hC) v
  let F := partitionClosureCoarsen ω S u - boxLocalCoarsen ω B n v
  let f := partitionClosureCoarsen ω S e
  let M := partitionSizeSum ω S (2 * (d - 1))
  let E := finiteClusterForm ω J e e
  let Y := ∑ x ∈ S, gradNormIn G S f x
  have hF (x : Vertex d) (hx : x ∈ D) : F x = f x := by
    dsimp only [F]
    rw [Pi.sub_apply, boxLocalCoarsen_eq_partitionClosureCoarsen_cast hC v (hagree x hx)]
    simp only [f, partitionClosureCoarsen, e, map_sub]
    rfl
  have heq : (∑ x ∈ D, gradNormIn G D F x) = ∑ x ∈ D, gradNormIn G D f x :=
    Finset.sum_congr rfl fun x hx => gradNormIn_congrOn G D hF hx
  have hY : 0 ≤ Y := Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hE : 0 ≤ E := finiteClusterForm_self_nonneg e
  have hsq := partitionClosure_sq_sum_coarseGradient_le hd hP S B.latticeConnected
    (fun x => finiteClusterEval J x e)
  rw [hcl, sum_gradNormIn_sq_eq_finiteClusterForm] at hsq
  have hmoment : partitionSizeSum ω J (2 * (d - 1)) ≤ M :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ
      (fun x _ _ => pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _)
  have hySq : Y ^ 2 ≤ coarseGradConstant d ^ 2 * M * E :=
    hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)) hE)
  have hYbound : Y / V ≤ coarseGradConstant d * √(M / V) * √(E / V) := by
    have hG := coarseGradConstant_nonneg d
    apply (sq_le_sq₀ (div_nonneg hY hV.le) (by positivity)).1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM hV.le),
      Real.sq_sqrt (div_nonneg hE hV.le)]
    exact (div_le_div_of_nonneg_right hySq (sq_nonneg V)).trans_eq (by ring)
  change (∑ x ∈ D, gradNormIn G D F x) / (D.card : ℝ) ≤ _
  rw [translatedCubeMuEnergyDiscrepancy, dif_pos hC]
  calc
    _ ≤ (3 : ℝ) ^ d * ((∑ x ∈ D, gradNormIn G D F x) / V) :=
      div_translatedCube_trim_card_le hn z (Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _)
    _ ≤ (3 : ℝ) ^ d * (Y / V) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sum_gradNormIn_le_of_subset G hD f) hV.le) (by positivity)
    _ ≤ (3 : ℝ) ^ d * (coarseGradConstant d * √(M / V) * √(E / V)) :=
      mul_le_mul_of_nonneg_left hYbound (by positivity)
    _ = _ := by dsimp only [M, V, S, B, E, J, e, u, v]; ring

end Rigidity.Percolation
