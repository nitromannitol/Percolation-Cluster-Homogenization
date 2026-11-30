import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicTwoTop
import PercolationClusterHomogenization.Proofs.Regularity.ClusterLatticeNewtonHarmonicPoly

/-!
# Coarsening errors for harmonic Newton polynomials at the outer radius

Partition moments and the polynomial slope bound transfer the cluster excess to an
interior lattice ball.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- A slope estimate at radius `R` gives the top-scale comparison between the
lattice excess of the coarsening and the corresponding cluster excess. -/
theorem latticeNewtonExcess_le_of_coarsening [NeZero d] (k : ℕ)
    (hP : PartitionEvent ω) (h : HasUniqueInfiniteOpenComponent ω)
    (u : uniqueInfiniteComponent h → ℝ) {R T S K₁ K₂ L : ℝ}
    (hR : 1 ≤ R) (hTₘ : meanValueScale d ≤ T) (hT₆ : 6 * Real.sqrt d ≤ T)
    (hT₃ : 3 ≤ T) (hTR : 4 * T ≤ R / 2) (hS₀ : 0 ≤ S) (hS : Real.sqrt d * S ≤ R / 4)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L)
    (hsize : ∀ y : Vertex d,
      dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding 0) < R →
        (3 : ℝ) ^ (partitionCube ω y).scale ≤ S)
    (hm₁ : ∑ y ∈ latticeBallPointsD 0 R, (3 : ℝ) ^ (partitionCube ω y).scale ≤ K₁ * R ^ d)
    (hm₂ : ∑ y ∈ latticeBallPointsD 0 R, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ d ≤ K₂ * R ^ d)
    (hLip : ∀ (c : (Fin d →₀ ℕ) → ℝ) (a : ℝ),
      (∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0) →
      ∀ y z : Vertex d, (∀ i, |(y i : ℝ)| ≤ R) → (∀ i, |(z i : ℝ)| ≤ R) →
        |latticeNewtonSum k c y - latticeNewtonSum k c z| ≤
          (L / R * clusterBallVolumeL2 (uniqueInfiniteComponent h) R
            (fun x => latticeNewtonSum k c x.val - a)) * ∑ i, |(y i : ℝ) - (z i : ℝ)|) :
    let C := uniqueInfiniteComponent h
    let U : latticeComponent d → ℝ := fun x => partitionCoarse C u x.val
    let N := componentBallSeminorm (latticeComponent d) 0
    let q := meanValueConst d * (2 * Real.sqrt d) ^ d * (R / T) ^ d
    let D₀ := ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)
    let Dk := ⨅ w : clusterLatticeNewtonHarmonicPoly C k, clusterBallVolumeL2 C R (u - w)
    ballExcess N (latticeNewtonHarmonicPoly d k) T U ≤
      (q * (d * K₁) * (L / R)) * D₀ + q * (Real.sqrt K₂ + d * K₁ * (L / R)) * Dk +
        coarseTopConstD d * ballDist N (latticeHarmonicClass 0 (4 * T)) (4 * T) U := by
  dsimp only
  let C := uniqueInfiniteComponent h
  let V : Vertex d → ℝ := partitionCoarse C u
  let U : latticeComponent d → ℝ := fun x => V x.val
  let N := componentBallSeminorm (latticeComponent d) 0
  let P := latticeNewtonHarmonicPoly d k
  let H := latticeHarmonicClass (0 : Vertex d) (4 * T)
  let D₀ := ⨅ a : ℝ, clusterBallVolumeL2 C R (u - fun _ => a)
  let Dk := ⨅ w : clusterLatticeNewtonHarmonicPoly C k, clusterBallVolumeL2 C R (u - w)
  let q := meanValueConst d * (2 * Real.sqrt d) ^ d * (R / T) ^ d
  let b₀ := q * (d * K₁) * (L / R)
  let bk := q * (Real.sqrt K₂ + d * K₁ * (L / R))
  let bH := coarseTopConstD d
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hT₀ : 0 < T := by linarith
  have hq : 0 ≤ q := by dsimp [q]; have := meanValueConst_nonneg d; positivity
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hbk : 0 ≤ bk := by dsimp [bk]; positivity
  have hbH : 0 ≤ bH := coarseTopConstD_nonneg d
  change ballExcess N P T U ≤ b₀ * D₀ + bk * Dk + bH * ballDist N H (4 * T) U
  haveI : Nonempty H := ⟨⟨0, zero_mem_latticeHarmonicClass 0 (4 * T)⟩⟩
  unfold ballDist
  apply le_add_mul_iInf hbH
  intro v
  rw [add_right_comm (b₀ * D₀)]
  apply le_add_mul_iInf hbk
  intro w
  rw [add_comm (b₀ * D₀), add_right_comm]
  change ballExcess N P T U ≤
    (bH * N (4 * T) (U - v) + bk * clusterBallVolumeL2 C R (u - w)) + b₀ * D₀
  apply le_add_mul_iInf hb₀
  intro a
  obtain ⟨c, hw, hc⟩ := (mem_clusterLatticeNewtonHarmonicPoly_iff C k w).mp w.property
  let W := latticeNewtonSum k c
  let f : C → ℝ := fun x => W x.val
  have hf : f = w := funext fun x => (hw x).symm
  have hW : (fun x : latticeComponent d => W x.val) ∈ P := ⟨c, fun _ => rfl, hc⟩
  have herror : clusterBallVolumeL2 C R (f - fun _ => a) ≤
      clusterBallVolumeL2 C R (u - fun _ => a) + clusterBallVolumeL2 C R (u - w) := by
    have he : f - (fun _ => a) = (u - fun _ => a) - (u - (w : C → ℝ)) := by
      rw [hf]
      abel
    rw [he]
    exact clusterBallVolumeL2_sub_leD C hR₀.le _ _
  let Λ := L / R * clusterBallVolumeL2 C R (f - fun _ => a)
  have hΛ : 0 ≤ Λ := mul_nonneg (div_nonneg hL hR₀.le) (Real.sqrt_nonneg _)
  have hl₁ := sum_abs_coarse_sub_le_of_partitionMoments hP h u hR₀ hS₀ hS hTR hsize hm₁ hm₂
    hK₂ W hΛ (hLip c a hc)
  have hl₂ := componentBallL2_sub_le_of_latticeHarmonic V hTₘ hT₆ hT₃ v.property W (fun x _ => hc x)
  have hmn : 0 ≤ meanValueConst d * (2 * Real.sqrt d) ^ d / T ^ d := by
    have := meanValueConst_nonneg d
    positivity
  have hmul := mul_le_mul_of_nonneg_left hl₁ hmn
  have hqeq : (meanValueConst d * (2 * Real.sqrt d) ^ d / T ^ d) * R ^ d = q := by
    dsimp [q]
    rw [div_pow]
    ring
  have hsum : (meanValueConst d * (2 * Real.sqrt d) ^ d / T ^ d) *
      (∑ y ∈ latticeBallPointsD 0 (4 * T), |V y - W y|) ≤
      q * (Real.sqrt K₂ * clusterBallVolumeL2 C R (u - f) + d * K₁ * Λ) := by
    refine hmul.trans_eq ?_
    rw [← hqeq]
    ring
  have hLipErr := mul_le_mul_of_nonneg_left herror hb₀
  have hsub := ballExcess_le N P (s := T) (u := U) hW
  rw [componentBallSeminorm_apply] at hsub
  simp only [U] at hsub
  have hfirst : ballExcess N P T U ≤ bH * N (4 * T) (U - v) +
      q * (Real.sqrt K₂ * clusterBallVolumeL2 C R (u - f) + d * K₁ * Λ) := by
    rw [componentBallSeminorm_apply]
    exact hsub.trans (hl₂.trans (add_le_add le_rfl hsum))
  rw [hf] at hfirst
  dsimp only [Λ] at hfirst
  dsimp only [b₀] at hLipErr
  dsimp only [bk, b₀]
  linarith only [hfirst, hLipErr]

end Rigidity.Proofs.Regularity
