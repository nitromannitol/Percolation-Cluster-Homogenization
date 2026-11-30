import PercolationClusterHomogenization.Proofs.Regularity.UncenteredClusterMoment

/-!
# Normalized higher cluster moments
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- The fixed reach moment and quadratic energy bound the higher cluster moment
relative to any constant for which the quadratic moment is controlled. -/
theorem exists_cluster_moment_le_of_normalized_energy (hd : 2 ≤ d) {B κ : ℝ}
    (hB : 0 ≤ B) (hκ : 0 < κ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (U : TriadicCube d)
      (hU : PartitionResolved ω U) (u : Vertex d → ℝ) (a H : ℝ), 0 ≤ H →
      let S := crossingClusterVertices ω U
      let L := (3 : ℝ) ^ U.scale
      let V := L ^ d
      κ * V ≤ S.card →
      (∑ z ∈ S, ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale z) ^ rhReachExp d) ≤ B * V →
      (∑ z ∈ S, gradNormIn (openGraph ω) S u z ^ 2) ≤ V * (H / L) ^ 2 →
      (∑ z ∈ S, (u z - a) ^ 2) ≤ V * H ^ 2 →
      (∑ z ∈ S, |u z - a| ^ fixedSobolevExponent d) ≤ C₀ * V * H ^ fixedSobolevExponent d := by
  obtain ⟨K, hK, hSob⟩ := exists_partition_sum_rpow_le_of_sum_eq_zero_fixed_reach hd
  let s := fixedSobolevExponent d
  let b := 1 + s / (d : ℝ) - s / 2
  let A := K * B ^ b
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 1 ≤ s := by
    dsimp [s, fixedSobolevExponent]
    linarith [show 0 ≤ (1 : ℝ) / d by positivity]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨(2 : ℝ) ^ (s - 1) * (A + (√κ)⁻¹ ^ s), by positivity, ?_⟩
  intro ω hP U hU u a H hH
  dsimp only
  intro hκV hreach hgrad hmass
  let S := crossingClusterVertices ω U
  let L := (3 : ℝ) ^ U.scale
  let V := L ^ d
  let f (z : Vertex d) := u z - a
  have hL : 0 < L := by dsimp [L]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hcard : (S.card : ℝ) ≤ V := by
    have hsub : S ⊆ U.toIntegerCube.vertices := Finset.filter_subset _ _
    have he : (S.card : ℝ) ≤ (U.toIntegerCube.vertices.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    simpa only [U.card_toIntegerCube_vertices, V, L, TriadicCube.latticeVolume] using he
  refine sum_abs_rpow_le_of_centered_moment S f hs hV hH hκ hκV hcard hmass ?_
  intro c hc
  have hzero : (∑ z ∈ S, (u z - (a + c))) = 0 := by
    convert hc using 1
    exact Finset.sum_congr rfl fun _ _ => by dsimp [f]; ring
  have h := hSob ω hP U hU (fun z => u z - (a + c)) (mul_nonneg hB hV.le) hreach hzero
  dsimp only at h
  simp only [gradNormIn_sub_const] at h
  have hm : (∑ z ∈ S, |f z - c| ^ s) ≤
      K * (B * V) ^ b * (V * (H / L) ^ 2) ^ (s / 2) := by
    have he : (∑ z ∈ S, |f z - c| ^ s) = ∑ z ∈ S, |u z - (a + c)| ^ s :=
      Finset.sum_congr rfl fun z _ => by congr 2; dsimp [f]; ring
    rw [he]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hgrad (by linarith)) (by positivity))
  refine hm.trans_eq ?_
  have hsquare : ((H / L) ^ 2) ^ (s / 2) = (H / L) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hH hL.le)]
    congr 1
    push_cast
    ring
  have hvolume : V ^ b * V ^ (s / 2) = V * L ^ s := by
    rw [← Real.rpow_add hV, show b + s / 2 = 1 + s / (d : ℝ) by dsimp [b]; ring,
      Real.rpow_add hV, Real.rpow_one]
    congr 1
    dsimp only [V]
    rw [← Real.rpow_natCast_mul hL.le, show (d : ℝ) * (s / (d : ℝ)) = s by field_simp]
  rw [Real.mul_rpow hB hV.le, Real.mul_rpow hV.le (sq_nonneg _), hsquare]
  calc
    _ = K * B ^ b * (V ^ b * V ^ (s / 2)) * (H / L) ^ s := by ring
    _ = A * V * H ^ s := by
      rw [hvolume, Real.div_rpow hH hL.le]
      have hne := (Real.rpow_pos_of_pos hL s).ne'
      dsimp only [A]
      field_simp

end Rigidity.Proofs.Regularity
