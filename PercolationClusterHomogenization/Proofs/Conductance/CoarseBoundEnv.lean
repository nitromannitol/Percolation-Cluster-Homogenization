import PercolationClusterHomogenization.Proofs.Regularity.GeneralCoarseBound
import PercolationClusterHomogenization.Proofs.Conductance.CoarseComparisonEnv

/-!
# The bound of the coarsened function on a triadic cube, with conductances

The weighted version of `Proofs/Regularity/GeneralCoarseBound.lean` (Armstrong and Dario, proof of
Lemma 7.1, Step 2) for conductances in `{0} ∪ [λ, 1]`. Of the declarations of the unit file only
`sum_sq_coarse_sub_mean_le_cube` involves the harmonicity of `u` (through the Caccioppoli
inequality); its weighted version `sum_sq_coarse_sub_mean_le_cube_env` is stated here, with the
harmonicity `envLaplacian a (extend C u) x = 0` as in `GradNormBoundEnv.lean` and the factor `λ⁻¹`
of `caccioppoli_env` in the bound. The other declarations of the unit file (the Poincaré
inequality `sum_sq_sub_mean_cube_le`, the Hölder step with the Meyers estimate
`sum_gradNormIn_mul_le_of_meyers_cube`, the bound of the mean `cubeL2_coarse_sub_le`, the
normalization `sum_sq_le_of_clusterCubeL2_le` and the proportion of the crossing cluster
`card_crossingClusterVertices_succ_ge`) do not involve the conductances and are used as they are at
`ω = openEdges a`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open Rigidity.Proofs.Regularity
open scoped Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The bound of `[u]_𝒫` minus its mean on one cube**: from the Poincaré inequality on `□_j`,
Lemma 3.3 for the partition into good cubes, the Hölder inequality with the Meyers estimate `hM`
and the moments `hmom` of the partition sizes, and the Caccioppoli inequality on `𝒞 ∩ □_{j+2}`
    (`caccioppoli_env`). The unit bound
`16 d³ C₃² (C_M^{1/q} K_s^{1/q'}) ∑ (u - c)²` has the factor `λ⁻¹` in addition. -/
theorem sum_sq_coarse_sub_mean_le_cube_env (a : Environment d lam) (hd : 0 < d)
    (hP : PartitionEvent (openEdges a)) (C : OpenComponent (openEdges a)) (u : C → ℝ) {j : ℕ}
        (hres0 : PartitionResolved (openEdges a) ⟨j, 0⟩)
    (h02 : crossingClusterVertices (openEdges a) ⟨j, 0⟩ ⊆ crossingClusterVertices (openEdges a) ⟨j
        + 2, 0⟩)
    (h2C : ∀ x ∈ crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩, x ∈ C.supp)
    (hU3 : ∀ x ∈ triadicCubeFinset d (j + 2) 0, x ∈ C.supp →
      x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩)
    (hharm : ∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0)
    {q CM Ks : ℝ} (hq : 1 < q) (hCM : 0 ≤ CM) (hKs : 0 ≤ Ks)
    (hM : avg (cube j (0 : Vertex d)) (fun x => clusterEnergy (openEdges a)
        (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩) (Rigidity.Section3.extend C u) x ^ q) ≤
      CM * avg (enl 1 j (0 : Vertex d)) (clusterEnergy (openEdges a) (crossingClusterVertices
          (openEdges a) ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u)) ^ q)
    (hmom : ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
        (((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ ((2 : ℝ) * d - 1)) ^ Real.conjExponent
            q ≤
      Ks * ((3 : ℝ) ^ j) ^ d) (c : ℝ) :
    ∑ x ∈ triadicCubeFinset d j 0, (partitionCoarse C u x -
        (∑ y ∈ triadicCubeFinset d j 0, partitionCoarse C u y) / ((3 : ℝ) ^ j) ^ d) ^ 2 ≤
      16 * (d : ℝ) ^ 3 * partitionGradConst d ^ 2 *
        (CM ^ (1 / q) * Ks ^ (1 / Real.conjExponent q)) / lam *
        ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩, (Rigidity.Section3.extend C u x -
            c) ^ 2 := by
  have hPo := sum_sq_sub_mean_cube_le j (partitionCoarse C u)
  have hL3 := partition_sum_gradNormIn_coarseAnchor_rpow_le hd hP hres0
    (Rigidity.Section3.extend C u) (s := 2) (by norm_num)
  rw [toIntegerCube_vertices_zero_eq] at hL3
  have e1 : ∀ x ∈ triadicCubeFinset d j 0, gradNormIn (nearestNeighborGraph d)
      (triadicCubeFinset d j 0) (fun x => Rigidity.Section3.extend C u (partitionAnchor (openEdges
          a) x))
        x ^ (2 : ℝ) =
      gradNormIn (nearestNeighborGraph d) (triadicCubeFinset d j 0) (partitionCoarse C u) x ^ 2 :=
    fun x _ => by rw [Real.rpow_two]; rfl
  have e2 : ∀ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ ((2 : ℝ) * d - 1) *
        gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩)
          (Rigidity.Section3.extend C u) z ^ (2 : ℝ) =
      gradNormIn (openGraph (openEdges a)) (crossingClusterVertices (openEdges a) ⟨j, 0⟩)
          (Rigidity.Section3.extend C u) z ^ 2 *
        ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ ((2 : ℝ) * d - 1) :=
    fun z _ => by rw [Real.rpow_two, mul_comm]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Real.rpow_two] at hL3
  have hW := sum_gradNormIn_mul_le_of_meyers_cube C u h02 hq hCM hKs hM
    (fun z => ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ ((2 : ℝ) * d - 1))
    (fun z => by positivity) hmom
  have hcac := energy_enl_le_caccioppoli_cube_env a C u h2C hU3 hharm c
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ z ∈ enl 1 j (0 : Vertex d),
      clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩)
          (Rigidity.Section3.extend C u) z :=
    ⟨_, rfl⟩
  rw [← hAdef] at hW hcac
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = CM ^ (1 / q) * Ks ^ (1 / Real.conjExponent q) := ⟨_, rfl⟩
  rw [← hPdef] at hW ⊢
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  set C3 := partitionGradConst d with hC3
  have hC30 : 0 ≤ C3 := partitionGradConst_nonneg d
  have hK0 : 0 ≤ C3 ^ 2 := sq_nonneg _
  obtain ⟨Ssum, hSdef⟩ : ∃ S : ℝ, S = ∑ x ∈ crossingClusterVertices (openEdges a) ⟨j + 3, 0⟩,
      (Rigidity.Section3.extend C u x - c) ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hcac ⊢
  have hS0 : 0 ≤ Ssum := by rw [hSdef]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : (0 : ℝ) < 3 ^ j := by positivity
  have hF : (0 : ℝ) < 3 ^ d := by positivity
  have hF1 : (1 : ℝ) ≤ 9 * 3 ^ d := by
    have : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith
  have hl : (0 : ℝ) < lam := lam.2.1
  have hfinal : 16 * (d : ℝ) ^ 3 * C3 ^ 2 * P * Ssum / ((lam : ℝ) * (9 * 3 ^ d)) ≤
      16 * (d : ℝ) ^ 3 * C3 ^ 2 * P * Ssum / lam :=
    div_le_div_of_nonneg_left (by positivity) hl (le_mul_of_one_le_right hl.le hF1)
  calc _ ≤ _ := hPo
    _ ≤ 2 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ j) ^ 2 * (C3 ^ 2 * (P * (A / 3 ^ d))) :=
        mul_le_mul_of_nonneg_left (hL3.trans (mul_le_mul_of_nonneg_left hW hK0)) (by positivity)
    _ = 2 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ j) ^ 2 * C3 ^ 2 * P / 3 ^ d * A := by ring
    _ ≤ 2 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ j) ^ 2 * C3 ^ 2 * P / 3 ^ d *
          (8 * d / ((lam : ℝ) * ((3 : ℝ) ^ (j + 1)) ^ 2) * Ssum) :=
        mul_le_mul_of_nonneg_left hcac (by positivity)
    _ = 16 * (d : ℝ) ^ 3 * C3 ^ 2 * P * Ssum / ((lam : ℝ) * (9 * 3 ^ d)) := by
        rw [pow_succ]; field_simp; ring
    _ ≤ 16 * (d : ℝ) ^ 3 * C3 ^ 2 * P * Ssum / lam := hfinal
    _ = _ := by ring

end Rigidity.Conductance
