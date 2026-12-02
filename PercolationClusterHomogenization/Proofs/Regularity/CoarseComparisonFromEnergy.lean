import PercolationClusterHomogenization.Proofs.Regularity.CoarseComparisonHalfPower
import PercolationClusterHomogenization.Proofs.Regularity.NestedClusterEnergy
import PercolationClusterHomogenization.Proofs.Regularity.ClusterCubeMean

/-!
# Coarsening comparison from quadratic energy
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ}

/-- Caccioppoli gives a bound at every smaller crossing cluster inside the
energy region, with the reference-value bound on the original crossing cluster. -/
theorem sum_gradNormIn_sq_le_of_cube_caccioppoli {ω : Configuration d}
    (C : OpenComponent ω) (u : C → ℝ) {j m : ℕ} (hm : m ≤ j + 2)
    (hinc : crossingClusterVertices ω ⟨m, 0⟩ ⊆ crossingClusterVertices ω ⟨j + 3, 0⟩)
    (h3C : ∀ x ∈ crossingClusterVertices ω ⟨j + 3, 0⟩, x ∈ C.supp)
    (hin : ∀ x, x ∈ C.supp → (∀ k, 2 * |x k| < 17 * 3 ^ j) →
      x ∈ crossingClusterVertices ω ⟨j + 3, 0⟩)
    (hharm : ∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      componentLaplacian C u ⟨x, hx⟩ = 0) (a : ℝ) :
    let S := crossingClusterVertices ω ⟨m, 0⟩
    let f := Rigidity.Section3.extend C u
    (∑ x ∈ S, gradNormIn (openGraph ω) S f x ^ 2) ≤
      (8 * (d : ℝ) * ((3 : ℝ) ^ (j + 3)) ^ d) *
        (clusterCubeL2 ω (j + 3) (fun x => f x - a) / (3 : ℝ) ^ (j + 1)) ^ 2 := by
  dsimp only
  let S := crossingClusterVertices ω ⟨m, 0⟩
  let S' := crossingClusterVertices ω ⟨j + 3, 0⟩
  let f := Rigidity.Section3.extend C u
  have hS : S ⊆ enl 1 (j + 1) (0 : Vertex d) := by
    intro x hx
    rw [enl_one_zero_eq_cube_succ]
    exact mem_cube_zero_of_mem_cubeFinset (mem_cubeFinset_mono hm
      (mem_cubeFinset_of_mem_crossingClusterVertices hx))
  have hgrad := (sum_gradNormIn_sq_le_sum_clusterEnergy hinc hS f).trans
    (energy_enl_succ_le_caccioppoli_cube C u h3C hin hharm a)
  refine hgrad.trans_eq ?_
  rw [clusterCubeL2, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- The inverse-square-root coarsening comparison is a consequence of
quadratic energy and a uniform cap on the partition cubes. -/
theorem exists_clusterCubeComparison_half_power (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (ω : Configuration d) (hP : PartitionEvent ω) (C : OpenComponent ω) (u : C → ℝ) (j k : ℕ)
    (hres : PartitionResolved ω ⟨j, 0⟩), 2 * d * k ≤ j →
    (∀ x ∈ (⟨j, 0⟩ : TriadicCube d).vertices, (partitionCube ω x).scale ≤ k) →
    (crossingClusterVertices ω ⟨j, 0⟩ ⊆ crossingClusterVertices ω ⟨j + 3, 0⟩) →
    (∀ x ∈ crossingClusterVertices ω ⟨j + 3, 0⟩, x ∈ C.supp) →
    (∀ x, x ∈ C.supp → (∀ i, 2 * |x i| < 17 * 3 ^ j) →
      x ∈ crossingClusterVertices ω ⟨j + 3, 0⟩) →
    (∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      componentLaplacian C u ⟨x, hx⟩ = 0) →
    clusterCubeL2 ω j (fun x => Rigidity.Section3.extend C u x - partitionCoarse C u x) ≤
      K / √((3 : ℝ) ^ j) * clusterCubeOsc C u (j + 3) := by
  obtain ⟨K₀, hK₀, h⟩ := exists_clusterCubeL2_sub_partitionCoarse_le_of_cap hd
  let D := √(8 * (d : ℝ) * (27 : ℝ) ^ d)
  refine ⟨K₀ * D, by positivity, ?_⟩
  intro ω hP C u j k hres hk hcap hinc h3C hin hharm
  obtain ⟨a, ha⟩ := exists_clusterCubeL2_eq_clusterCubeOsc C u (j + 3)
  let L := (3 : ℝ) ^ j
  let Γ := clusterCubeOsc C u (j + 3)
  let M := D * Γ / L
  have hL : 0 < L := by dsimp only [L]; positivity
  have hΓ : 0 ≤ Γ := clusterCubeOsc_nonneg C u _
  have hM : 0 ≤ M := by dsimp only [M, D]; positivity
  have hg := sum_gradNormIn_sq_le_of_cube_caccioppoli C u (show j ≤ j + 2 by omega)
    hinc h3C hin hharm a
  dsimp only at hg
  rw [ha] at hg
  have hE : (∑ x ∈ crossingClusterVertices ω ⟨j, 0⟩, gradNormIn (openGraph ω)
      (crossingClusterVertices ω ⟨j, 0⟩) (Rigidity.Section3.extend C u) x ^ 2) ≤ L ^ d * M ^ 2 := by
    refine hg.trans ?_
    have hL' : (3 : ℝ) ^ (j + 1) = 3 * L := by dsimp only [L]; ring
    have hL'' : ((3 : ℝ) ^ (j + 3)) ^ d = (27 : ℝ) ^ d * L ^ d := by
      dsimp only [L]
      rw [pow_add, mul_pow, mul_comm]
      norm_num
    rw [hL', hL'']
    change 8 * (d : ℝ) * ((27 : ℝ) ^ d * L ^ d) * (Γ / (3 * L)) ^ 2 ≤ _
    have hratio : Γ / (3 * L) ≤ Γ / L :=
      div_le_div_of_nonneg_left hΓ hL (le_mul_of_one_le_left hL.le (by norm_num))
    calc
      _ ≤ 8 * (d : ℝ) * ((27 : ℝ) ^ d * L ^ d) * (Γ / L) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity)
      _ = _ := by
        dsimp only [M, D]
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
  refine (h ω hP C u j k hres hk hcap hM hE).trans_eq ?_
  change K₀ * √L * (D * Γ / L) = (K₀ * D) / √L * Γ
  have hLroot : 0 < √L := Real.sqrt_pos.2 hL
  calc
    _ = K₀ * √L * (D * Γ / (√L) ^ 2) := by rw [Real.sq_sqrt hL.le]
    _ = _ := by field_simp [hLroot.ne']

end Rigidity.Proofs.Regularity
