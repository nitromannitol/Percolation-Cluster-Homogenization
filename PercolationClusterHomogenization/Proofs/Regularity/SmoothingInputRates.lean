import PercolationClusterHomogenization.Proofs.Regularity.SmoothingMismatchRate
import PercolationClusterHomogenization.Proofs.Regularity.NestedClusterEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.FixedDatumVariation

/-!
# Smoothing rates from fixed moments on the parent crossing cluster
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open Rigidity.Dirichlet
open scoped Classical

variable {d : ℕ}

/-- The parent partition and reach moments, together with quadratic and higher
cluster moments, give the two datum inputs for the smoothed comparison. -/
theorem exists_smoothing_input_rates_of_parent_norms (hd : 2 ≤ d) {CM R H : ℝ}
    (hCM : 0 ≤ CM) (hR : 0 ≤ R) (hH : 0 ≤ H) :
    ∃ A G : ℝ, 0 ≤ A ∧ 0 ≤ G ∧
      ∀ (ω : Configuration d) (hP : PartitionEvent ω) (m : ℕ),
        let T : TriadicCube d := ⟨m, 0⟩
        let U : TriadicCube d := ⟨m + 1, 0⟩
        let S := crossingClusterVertices ω U
        let L := (3 : ℝ) ^ m
        let L' := (3 : ℝ) ^ (m + 1)
        let V' := L' ^ d
        let N := (3 : ℕ) ^ smoothingScaleIndex d m
        let r := (3 : ℕ) ^ smoothingCutoffIndex d m
        let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
        ∀ (hU : PartitionResolved ω U) (u : Vertex d → ℝ) (M a : ℝ),
        let Z := L ^ d * M ^ 2
        let f := cubeAverage N (fun x => u (partitionAnchor ω x))
        16 ≤ m → 0 ≤ M → crossingClusterVertices ω T ⊆ S →
        (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ (partitionCube ω x).scale) ^
          (datumPartitionMomentOrder d : ℝ)) / V' ≤ CM →
        (∑ x ∈ S, ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale x) ^ (2 * d)) ≤ R * V' →
        (∑ x ∈ S, gradNormIn (openGraph ω) S u x ^ 2) ≤ V' * M ^ 2 →
        (∑ x ∈ S, |u x - a| ^ fixedSobolevExponent d) ≤ V' * (H * L' * M) ^ fixedSobolevExponent d →
        innerRpowSum U.toIntegerCube (cubeDatum (by omega) hP (m + 1) hU u)
          (datumSubquadraticExponent d) / V' ≤ A * M ^ datumSubquadraticExponent d ∧
        (∑ x ∈ crossingClusterVertices ω T, (u x - f x) ^ 2) ≤ G * ((r : ℝ) ^ 2 * Z) * L ^ (-(2 * ζ)) := by
  let t := datumSubquadraticExponent d
  let A := cubeDatumConst d t 2 CM
  let C := cubeDatumConst d 1 2 CM
  have hA : 0 ≤ A := cubeDatumConst_nonneg hCM
  have hC : 0 ≤ C := cubeDatumConst_nonneg hCM
  obtain ⟨K, hK, hbound⟩ := exists_smoothed_cluster_mismatch_sq_le hd hR hC hH hCM
  refine ⟨A, 81 * (3 : ℝ) ^ d * K, hA, by positivity, ?_⟩
  intro ω hP m
  dsimp only
  intro hU u M a
  try dsimp only
  intro hm hM hSU hmoment hreach hgrad hnorm
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let S := crossingClusterVertices ω U
  let Q := T.toIntegerCube
  let L' := (3 : ℝ) ^ (m + 1)
  let V' := L' ^ d
  let N := (3 : ℕ) ^ smoothingScaleIndex d m
  let B := (cornerCube Q.corner (Q.size + N)).vertices
  have hV' : 0 < V' := by dsimp only [V', L']; positivity
  have hMnorm : cubeGradNorm ω (m + 1) 2 u ≤ M := by
    rw [cubeGradNorm_two_eq, Real.sqrt_le_left hM, div_le_iff₀ hV']
    exact hgrad.trans_eq (by dsimp only [V']; ring)
  have hF := innerRpowSum_cubeDatum_subquadratic_le hd hP hU hmoment u
  have ht : 0 ≤ t := zero_le_one.trans (datumSubquadraticExponent_bounds hd).1
  refine ⟨hF.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (cubeGradNorm_nonneg _ _ _ _) hMnorm ht) hA), ?_⟩
  have hN := (smoothingScaleIndex_bounds hd hm).2.2.1
  have hN₀ : 0 < N := by dsimp only [N]; positivity
  have hBint := enlarged_origin_mem_parent_interior (d := d) (m := m) hN
  have hBU : B ⊆ U.toIntegerCube.vertices :=
    fun x hx => (Finset.mem_filter.1 (hBint x hx).1).1
  have hsamples (x : Vertex d) (hx : x ∈ crossingClusterVertices ω T) : (cornerCube x N).vertices ⊆ B :=
    cornerCube_subset_enlarge_of_mem Q N (Finset.filter_subset _ _ hx)
  have hvariation := sum_interior_anchor_grad_le_of_fixed_datum_moment hd hP hU u B hBint hCM hmoment hMnorm
  have hpart : (∑ z ∈ B, ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (4 * d ^ 2 + d)) ≤ V' * CM := by
    have hp : (4 * d ^ 2 + d : ℕ) ≤ datumPartitionMomentOrder d := by
      dsimp only [datumPartitionMomentOrder]
      omega
    have hP' : ((4 * d ^ 2 + d : ℕ) : ℝ) ≤ datumPartitionMomentOrder d := by exact_mod_cast hp
    calc
      _ ≤ ∑ z ∈ U.toIntegerCube.vertices,
          ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (4 * d ^ 2 + d) :=
        Finset.sum_le_sum_of_subset_of_nonneg hBU fun z _ _ => by positivity
      _ ≤ ∑ z ∈ U.toIntegerCube.vertices,
          ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (datumPartitionMomentOrder d : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hP'
      _ ≤ _ := ((div_le_iff₀ hV').1 hmoment).trans_eq (by ring)
  have hmismatch := hbound ω hP U hU (crossingClusterVertices ω T) B hSU hBU N hN₀ hsamples u a M hM
    hreach hgrad hvariation hnorm hpart
  exact smoothing_mismatch_le_cutoff_rate hd (show 1 ≤ m by omega) hK hmismatch

end Rigidity.Proofs.Regularity
