import PercolationClusterHomogenization.Proofs.Regularity.ClusterBallGeometry

/-!
# Samples of small value on cluster balls

A local cube-density lower bound supplies a point near each sampling position
with its value controlled by the normalized cluster norm.
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ} {ω : Configuration d}

/-- A point within the inner half of the ball has a nearby sample of a cluster function
whose value is controlled by the normalized cluster norm. -/
theorem exists_componentEuclideanBall_sample_of_cubeDensity (C : OpenComponent ω) (z : Vertex d)
    {M κ a R : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hda : Real.sqrt d * a ≤ 1 / 4)
    (hR : 1 ≤ R) (haR : 1 ≤ a * R) (hMR : M ≤ a * R / 3) (hRR : (3 / a) ^ 2 ≤ R)
    (hcube : ∀ (m : ℕ) (k : Vertex d), M ≤ (3 : ℝ) ^ m →
      (∀ y ∈ triadicCube d m k, dist (latticeEuclideanEmbedding y)
        (latticeEuclideanEmbedding z) < ((3 : ℝ) ^ m) ^ 2) →
      κ * (3 : ℝ) ^ (d * m) ≤ (clusterCubePoints C z (((3 : ℝ) ^ m) ^ 2) m k).card)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : dist w (latticeEuclideanEmbedding z) ≤ R / 2) (f : C → ℝ) :
    ∃ x ∈ componentEuclideanBall C z R,
      dist (latticeEuclideanEmbedding x.val) w ≤ Real.sqrt d * a * R ∧
      |f x| ≤ (Real.sqrt (κ * (a / 15) ^ d))⁻¹ * componentBallL2 C z R f := by
  classical
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near haR (by norm_num : (1 : ℝ) < 3)
  let L : ℝ := 3 ^ m
  have hL : 0 < L := by dsimp [L]; positivity
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hLhi : L ≤ a * R := hm
  have hLlo : a * R / 3 < L := by
    rw [pow_succ] at hm'
    dsimp only [L]
    linarith only [hm']
  have hML : M ≤ L := hMR.trans hLlo.le
  have hRL : R ≤ L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hRR (sq_nonneg (a * R / 3))
    have he : (a * R / 3) ^ 2 * (3 / a) ^ 2 = R ^ 2 := by field_simp
    rw [he] at h
    have h' : R ≤ (a * R / 3) ^ 2 := by
      apply le_of_mul_le_mul_right _ hR0
      calc R * R = R ^ 2 := by ring
        _ ≤ (a * R / 3) ^ 2 * R := h
    exact h'.trans (pow_le_pow_left₀ (by positivity) hLlo.le 2)
  let k : Vertex d := fun i => round (w i / 3 ^ m)
  have hnear : ∀ y ∈ triadicCube d m k,
      dist (latticeEuclideanEmbedding y) w ≤ Real.sqrt d * L := fun y hy =>
    dist_le_of_mem_triadicCube_round m w hy
  have hin : ∀ y ∈ triadicCube d m k,
      dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding z) < R := by
    intro y hy
    have hdist := dist_triangle (latticeEuclideanEmbedding y) w (latticeEuclideanEmbedding z)
    have hsize : Real.sqrt d * L ≤ R / 4 := by
      calc Real.sqrt d * L ≤ Real.sqrt d * (a * R) :=
          mul_le_mul_of_nonneg_left hLhi (Real.sqrt_nonneg _)
        _ ≤ R / 4 := by
          rw [← mul_assoc]
          linarith only [mul_le_mul_of_nonneg_right hda hR0.le]
    linarith only [hdist, hnear y hy, hw, hsize, hR0]
  let S := clusterCubePoints C z R m k
  have hcard := hcube m k hML fun y hy => (hin y hy).trans_le hRL
  have hS : clusterCubePoints C z (L ^ 2) m k ⊆ S := by
    intro x hx
    simp only [S, clusterCubePoints, Finset.mem_filter, mem_componentEuclideanBall] at hx ⊢
    exact ⟨hin x.val hx.2, hx.2⟩
  have hcount : κ * L ^ d ≤ (S.card : ℝ) := by
    have he : (3 : ℝ) ^ (d * m) = L ^ d := by
      rw [mul_comm d m, pow_mul]
    rw [he] at hcard
    exact hcard.trans (Nat.cast_le.mpr (Finset.card_le_card hS))
  have hSpos : 0 < S.card := Nat.cast_pos.mp ((show 0 < κ * L ^ d by positivity).trans_le hcount)
  have hsub : S ⊆ componentEuclideanBall C z R := Finset.filter_subset _ _
  let δ := κ * (a / 15) ^ d
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfrac : δ * ((componentEuclideanBall C z R).card : ℝ) ≤ (S.card : ℝ) := by
    calc
      _ ≤ δ * (2 * R + 3) ^ d :=
        mul_le_mul_of_nonneg_left (card_componentEuclideanBall_le C z hR0.le) hδ.le
      _ ≤ δ * (5 * R) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hR]) d) hδ.le
      _ = κ * (a * R / 3) ^ d := by
        dsimp only [δ]
        rw [mul_assoc, ← mul_pow]
        congr 2
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLlo.le d) hκ.le).trans hcount
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image (fun x => |f x|) (Finset.card_pos.mp hSpos)
  have hball : 0 < (componentEuclideanBall C z R).card :=
    hSpos.trans_le (Finset.card_le_card hsub)
  have hnorm := le_componentBallL2_of_subset C z R (abs_nonneg (f x)) hδ.le hball hsub hmin hfrac
  have hxQ : x.val ∈ triadicCube d m k := (Finset.mem_filter.mp hx).2
  refine ⟨x, hsub hx, ?_, ?_⟩
  · calc
      _ ≤ Real.sqrt d * L := hnear x.val hxQ
      _ ≤ Real.sqrt d * (a * R) := mul_le_mul_of_nonneg_left hLhi (Real.sqrt_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  · rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hδ)]
    rwa [mul_comm] at hnorm

end Rigidity.Proofs.Regularity
