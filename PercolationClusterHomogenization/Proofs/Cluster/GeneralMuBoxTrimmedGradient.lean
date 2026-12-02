import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxTrimmedCoarsening
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeMuUpperBound

/-!
# Coarsened gradients on a trimmed integer box

The local cell pair regions have bounded overlap. Their coarsened lattice
gradients are controlled by local cell sizes and open gradients on the
component grown inside the trim.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {B : IntegerCube d} {n : ℕ}

/-- The pair regions of the trimmed local coarse data have bounded overlap. -/
theorem boxTrimmedLocalCoarseData_pairOverlap (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices) :
    (boxTrimmedLocalCoarseData hd hsize hA hcell).PairOverlap (1 + 3 ^ d) (21 ^ d) 1 :=
  (boxTrimmedLocalCoarseData hd hsize hA hcell).pairOverlap_of_mem
    (fun _ _ _ hz => (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2)
    (fun x _ y _ hnear => by
      obtain ⟨a, ha, b, hb, hab⟩ := hnear
      have hX := TriadicCube.cappedCube_spec
        (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) ↑B.vertices) n a
      have hY := TriadicCube.cappedCube_spec
        (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) ↑B.vertices) n b
      have h := hX.2.1.scales_close_of_near hY.2.1 hX.1 hY.1 hab
      have ha' : localCappedPartitionCube ω ↑B.vertices n a =
          localCappedPartitionCube ω ↑B.vertices n x :=
        TriadicCube.cappedCube_eq ha (TriadicCube.cappedCube_spec _ n x).2
      have hb' : localCappedPartitionCube ω ↑B.vertices n b =
          localCappedPartitionCube ω ↑B.vertices n y :=
        TriadicCube.cappedCube_eq hb (TriadicCube.cappedCube_spec _ n y).2
      change (localCappedPartitionCube ω ↑B.vertices n a).scale ≤
        (localCappedPartitionCube ω ↑B.vertices n b).scale + 1 ∧
        (localCappedPartitionCube ω ↑B.vertices n b).scale ≤
          (localCappedPartitionCube ω ↑B.vertices n a).scale + 1 at h
      rw [ha', hb'] at h
      exact h.1)

/-- The squared first coarsened-gradient moment on the trim is controlled
by local cell sizes and squared open gradients on the trimmed component. -/
theorem boxTrimmedLocal_sq_sum_coarseGradient_le (hd : 0 < d) (hsize : 2 * 3 ^ n ≤ B.size)
    (hA : ω ∈ boxLocalCappedStrictEvent B n)
    (hcell : ∀ x ∈ (B.triadicTrim n).vertices,
      (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑(B.triadicTrim n).vertices)
    (f : Vertex d → ℝ) :
    (∑ x ∈ (B.triadicTrim n).vertices,
      gradNormIn (nearestNeighborGraph d) (B.triadicTrim n).vertices
        (fun x => f (boxLocalCappedAnchor ω B n x)) x) ^ 2 ≤
      coarseGradConstant d ^ 2 *
        (∑ z ∈ boxTrimmedLocalCluster ω B n,
          ((3 : ℝ) ^ (localCappedPartitionCube ω ↑B.vertices n z).scale) ^ (2 * (d - 1))) *
        ∑ z ∈ boxTrimmedLocalCluster ω B n,
          gradNormIn (openGraph ω) (boxTrimmedLocalCluster ω B n) f z ^ 2 := by
  let S := boxTrimmedLocalCluster ω B n
  let g := gradNormIn (openGraph ω) S f
  let a (z : Vertex d) := ((3 : ℝ) ^ (localCappedPartitionCube ω ↑B.vertices n z).scale) ^ (d - 1)
  let G := gradNormIn (nearestNeighborGraph d) (B.triadicTrim n).vertices
    (fun x => f (boxLocalCappedAnchor ω B n x))
  have hL := (boxTrimmedLocalCoarseData hd hsize hA hcell).sum_gradNormIn_coarsen_rpow_le
    (boxTrimmedLocalCoarseData_pairOverlap hd hsize hA hcell) (Nat.le_add_right 1 _)
    (Nat.one_le_pow _ _ (by norm_num)) (by omega) f (le_refl (1 : ℝ))
  change (∑ x ∈ (B.triadicTrim n).vertices, G x ^ (1 : ℝ)) ≤
    coarseGradConstant d ^ (1 : ℝ) * ∑ z ∈ S,
      ((3 : ℝ) ^ (localCappedPartitionCube ω ↑B.vertices n z).scale) ^ ((1 : ℝ) * d - 1) *
        g z ^ (1 : ℝ) at hL
  have hexp : (1 : ℝ) * d - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  simp only [Real.rpow_one, hexp, Real.rpow_natCast] at hL
  have hsum : (∑ x ∈ (B.triadicTrim n).vertices, G x) ≤
      coarseGradConstant d * ∑ z ∈ S, a z * g z := hL
  have hG : 0 ≤ ∑ x ∈ (B.triadicTrim n).vertices, G x :=
    Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hsq := (sq_le_sq₀ hG (hG.trans hsum)).2 hsum
  have ha2 (z : Vertex d) : a z ^ 2 =
      ((3 : ℝ) ^ (localCappedPartitionCube ω ↑B.vertices n z).scale) ^ (2 * (d - 1)) := by
    dsimp only [a]
    rw [← pow_mul, mul_comm (d - 1) 2]
  refine hsq.trans ?_
  rw [mul_pow, mul_assoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a g
  simp only [ha2] at hcs
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

end Rigidity.Percolation
