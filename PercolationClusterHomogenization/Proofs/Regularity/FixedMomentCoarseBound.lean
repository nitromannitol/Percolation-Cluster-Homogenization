import PercolationClusterHomogenization.Proofs.Regularity.ClusterMomentFromEnergy
import PercolationClusterHomogenization.Proofs.Regularity.SmoothingMismatchHighMoment

/-!
# Coarse norm bounds from fixed moments

A fixed reach moment, a fixed partition-size moment, and normalized quadratic
bounds control the coarsened function relative to a constant on an inner cube.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- Fixed reach and partition moments bound the normalized coarsened function on an inner cube. -/
theorem exists_cubeL2_partitionCoarse_sub_le_fixed_moments (hd : 2 ≤ d) {B κ P : ℝ}
    (hB : 0 ≤ B) (hκ : 0 < κ) (hP : 0 ≤ P) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ω : Configuration d) (hPart : PartitionEvent ω) (j : ℕ),
      let U : TriadicCube d := ⟨j + 2, 0⟩
      ∀ (hU : PartitionResolved ω U) (C : OpenComponent ω) (u : C → ℝ) (a H : ℝ),
      let S := crossingClusterVertices ω U
      let L := (3 : ℝ) ^ U.scale
      let V := L ^ d
      let f := Rigidity.Section3.extend C u
      0 ≤ H → κ * V ≤ S.card →
      (∑ z ∈ S, ((3 : ℝ) ^ (partitionCoarseData (by omega) hPart U hU).reachScale z) ^
        rhReachExp d) ≤ B * V →
      (∑ z ∈ S, gradNormIn (openGraph ω) S f z ^ 2) ≤ V * (H / L) ^ 2 →
      (∑ z ∈ S, (f z - a) ^ 2) ≤ V * H ^ 2 →
      (∑ y ∈ triadicCubeFinset d j 0, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (2 * d ^ 2 : ℕ)) ≤
        P * V →
      cubeL2 d j (fun y => partitionCoarse C u y - a) ≤ C₀ * H := by
  obtain ⟨CS, hCS, hSob⟩ := exists_cluster_moment_le_of_normalized_energy hd hB hκ
  let q : ℝ := 2 * d + 1
  let s : ℝ := fixedSobolevExponent d
  let r : ℝ := s / 2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hs : 0 < s := by dsimp [s, fixedSobolevExponent]; positivity
  have hq : 1 < q := by dsimp [q]; linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hqr : q.HolderConjugate r := by
    refine Real.holderConjugate_iff.2 ⟨hq, ?_⟩
    dsimp [q, r, s, fixedSobolevExponent]
    field_simp
    ring
  have hexp : (d : ℝ) * (q - 1) = ((2 * d ^ 2 : ℕ) : ℝ) := by
    dsimp [q]
    push_cast
    ring
  have h2r : (2 : ℝ) * r = s := by dsimp [r]; ring
  have hsr : s * (1 / r) = 2 := by dsimp [r]; field_simp
  have hinv : 1 / q + 1 / r = 1 := by
    rw [one_div, one_div]
    exact hqr.inv_add_inv_eq_one
  let Z : ℝ := (9 : ℝ) ^ d * (P ^ (1 / q) * CS ^ (1 / r))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨Real.sqrt Z, Real.sqrt_nonneg _, ?_⟩
  intro ω hPart j
  dsimp only
  intro hU C u a H hH hκV hreach hgrad hmass hmom
  let U : TriadicCube d := ⟨j + 2, 0⟩
  let S := crossingClusterVertices ω U
  let L : ℝ := (3 : ℝ) ^ U.scale
  let V : ℝ := L ^ d
  let f := Rigidity.Section3.extend C u
  let A := triadicCubeFinset d j 0
  have hV : 0 < V := by dsimp [V, L]; positivity
  have hinnerVol : V = (9 : ℝ) ^ d * ((3 : ℝ) ^ j) ^ d := by
    dsimp only [V, L, U]
    rw [pow_add, show (3 : ℝ) ^ 2 = 9 by norm_num, mul_pow]
    ring
  have hanchor : A.image (partitionAnchor ω) ⊆ S := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have hyU : y ∈ U.vertices :=
      mem_cubeFinset_iff_vertices.1 (mem_cubeFinset_mono (by omega) hy)
    exact mem_crossingClusterVertices.2
      (partitionAnchor_mem_crossingCluster_of_resolved (by omega) hPart hU hyU)
  have hhigh : (∑ z ∈ S, |f z - a| ^ s) ≤ CS * V * H ^ s :=
    hSob ω hPart U hU f a H hH hκV hreach hgrad hmass
  have hpow (z : Vertex d) : ((f z - a) ^ 2) ^ r = |f z - a| ^ s := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    change |f z - a| ^ ((2 : ℝ) * r) = _
    rw [h2r]
  have hmom' : (∑ y ∈ A, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1))) ≤
      P * V := by
    convert hmom using 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [hexp, Real.rpow_natCast]
  have hanch := sum_partitionAnchor_le_moment_of_image_subset hPart A S hanchor hqr
    (fun z => (f z - a) ^ 2) (fun z => sq_nonneg _)
  change (∑ y ∈ A, (f (partitionAnchor ω y) - a) ^ 2) ≤
    (∑ y ∈ A, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1))) ^ (1 / q) *
      (∑ z ∈ S, ((f z - a) ^ 2) ^ r) ^ (1 / r) at hanch
  simp only [hpow] at hanch
  have hbound : (∑ y ∈ A, (f (partitionAnchor ω y) - a) ^ 2) ≤
      (P * V) ^ (1 / q) * (CS * V * H ^ s) ^ (1 / r) := by
    refine hanch.trans (mul_le_mul ?_ ?_ ?_ ?_)
    · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
        hmom' (by positivity)
    · exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        hhigh (by positivity)
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
    · exact Real.rpow_nonneg (mul_nonneg hP hV.le) _
  have hproduct : (P * V) ^ (1 / q) * (CS * V * H ^ s) ^ (1 / r) =
      (P ^ (1 / q) * CS ^ (1 / r)) * V * H ^ 2 := by
    rw [Real.mul_rpow hP hV.le, Real.mul_rpow (mul_nonneg hCS hV.le) (Real.rpow_nonneg hH _),
      Real.mul_rpow hCS hV.le, ← Real.rpow_mul hH, hsr, Real.rpow_two]
    have hv : V ^ (1 / q) * V ^ (1 / r) = V := by
      rw [← Real.rpow_add hV, hinv, Real.rpow_one]
    calc P ^ (1 / q) * V ^ (1 / q) * (CS ^ (1 / r) * V ^ (1 / r) * H ^ 2)
        = (P ^ (1 / q) * CS ^ (1 / r)) * (V ^ (1 / q) * V ^ (1 / r)) * H ^ 2 := by ring
      _ = _ := by rw [hv]
  have hnorm : (∑ y ∈ A, (f (partitionAnchor ω y) - a) ^ 2) /
      ((3 : ℝ) ^ j) ^ d ≤ Z * H ^ 2 := by
    apply (div_le_iff₀ (show (0 : ℝ) < ((3 : ℝ) ^ j) ^ d by positivity)).2
    calc (∑ y ∈ A, (f (partitionAnchor ω y) - a) ^ 2)
        ≤ (P ^ (1 / q) * CS ^ (1 / r)) * V * H ^ 2 := hbound.trans_eq hproduct
      _ = Z * H ^ 2 * ((3 : ℝ) ^ j) ^ d := by rw [hinnerVol]; dsimp [Z]; ring
  have hsqrt := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_mul hZ, Real.sqrt_sq hH] at hsqrt
  exact hsqrt

end Rigidity.Proofs.Regularity
