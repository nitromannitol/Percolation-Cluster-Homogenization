import PercolationClusterHomogenization.Proofs.Regularity.FixedMeyersInnerCells
import PercolationClusterHomogenization.Proofs.Regularity.GeneralGradNormBound
import PercolationClusterHomogenization.Proofs.Regularity.DirectedClusterEnergy

/-!
# Parent-cube energy bounds for harmonic functions

Caccioppoli's inequality and the fixed-moment inner-cell Meyers estimate
control the quadratic and higher energy moments by the same oscillation bound.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- Caccioppoli and fixed-moment Meyers estimates on a parent cube for a harmonic component
function, with both energy moments controlled by one reference-value bound. -/
theorem exists_parent_clusterEnergy_bounds (hd : 1 ≤ d) (A₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (ω : Configuration d) (C : OpenComponent ω) (u : C → ℝ) (j : ℕ)
        (s : Vertex d → ℕ) (B : Finset (Vertex d)) (c M : ℝ),
        let U : TriadicCube d := ⟨j + 2, 0⟩
        let S := crossingClusterVertices ω ⟨j + 3, 0⟩
        let f := Rigidity.Section3.extend C u
        B ⊆ (innerCube U j).vertices →
        (∀ x ∈ S, x ∈ C.supp) →
        (∀ x, x ∈ C.supp → (∀ k, 2 * |x k| < 17 * 3 ^ j) → x ∈ S) →
        (∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
          componentLaplacian C u ⟨x, hx⟩ = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ U.toIntegerCube.vertices, s z ≤ j) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ U.toIntegerCube.vertices →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω) →
        (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ)) ≤
          K * U.latticeVolume →
        0 ≤ M →
        (∑ x ∈ S, (f x - c) ^ 2) ≤ U.latticeVolume * ((3 : ℝ) ^ (j + 1)) ^ 2 * M ^ 2 →
        (∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S f x) ≤
            8 * d * U.latticeVolume * M ^ 2 ∧
          (∑ x ∈ B, clusterEnergy ω S f x ^ (1 + ε / 2)) ≤
            D * U.latticeVolume * M ^ (2 * (1 + ε / 2)) := by
  obtain ⟨ε, hε, hMey⟩ := exists_sum_innerCube_clusterEnergy_rpow_le hd A₀
  refine ⟨ε, hε, fun K hK => ?_⟩
  obtain ⟨CM, hCM, hMey⟩ := hMey K hK
  refine ⟨CM * ((8 : ℝ) * d) ^ (1 + ε / 2), by positivity, ?_⟩
  intro ω C u j s B c M
  dsimp only
  intro hB h3C hin hharm hcell hnb hcap hrh hmom hM hnorm
  let U : TriadicCube d := ⟨j + 2, 0⟩
  let S := crossingClusterVertices ω ⟨j + 3, 0⟩
  let f := Rigidity.Section3.extend C u
  have hUeq : U.toIntegerCube.vertices = enl 1 (j + 1) (0 : Vertex d) := by
    rw [enl_one_zero_eq_cube_succ, cube_zero_eq_vertices]
    rfl
  have hUsub : ∀ x ∈ U.toIntegerCube.vertices, x ∈ (⟨j + 3, 0⟩ : TriadicCube d).vertices := by
    intro x hx
    have hx' : x ∈ triadicCubeFinset d (j + 2) 0 :=
      mem_cubeFinset_iff_vertices.2 ((U.mem_toIntegerCube_vertices x).1 hx)
    exact mem_cubeFinset_iff_vertices.1 (mem_cubeFinset_mono (by omega) hx')
  have hcl : ∀ a ∈ S, ∀ b, (openGraph ω).Adj a b → b ∈ U.toIntegerCube.vertices → b ∈ S := by
    intro a ha b hab hb
    exact mem_crossingClusterVertices.2
      (mem_crossingCluster_of_adj (mem_crossingClusterVertices.1 ha) (hUsub b hb) hab)
  have hharmU : ∀ a ∈ S, a ∈ U.toIntegerCube.vertices →
      (∀ b, (openGraph ω).Adj a b → b ∈ S) → openLaplacian ω f a = 0 := by
    intro a ha haU _
    have haC := h3C a ha
    rw [openLaplacian_extend_eq_componentLaplacian C u haC]
    exact hharm a haC (mem_cubeFinset_iff_vertices.2 (hUsub a haU))
  have hE0 : (0 : ℝ) ≤ ∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S f x :=
    Finset.sum_nonneg fun x _ => clusterEnergy_nonneg ω S f x
  have hbase : (∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S f x) ≤
      8 * d * U.latticeVolume * M ^ 2 := by
    have hcac := energy_enl_succ_le_caccioppoli_cube C u h3C hin hharm c
    rw [← hUeq] at hcac
    calc (∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S f x)
        ≤ 8 * d / ((3 : ℝ) ^ (j + 1)) ^ 2 * ∑ x ∈ S, (f x - c) ^ 2 := hcac
      _ ≤ 8 * d / ((3 : ℝ) ^ (j + 1)) ^ 2 *
          (U.latticeVolume * ((3 : ℝ) ^ (j + 1)) ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = _ := by field_simp
  have hhigh := hMey ω U j rfl S f s B hB hcl hharmU hcell hnb hcap hrh hmom
  have havg : (∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω S f x) / U.latticeVolume ≤
      8 * d * M ^ 2 := by
    apply (div_le_iff₀ U.latticeVolume_pos).2
    exact hbase.trans_eq (by ring)
  have hpow := Real.rpow_le_rpow (div_nonneg hE0 U.latticeVolume_pos.le) havg
    (show 0 ≤ 1 + ε / 2 by linarith)
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8 * d) (sq_nonneg M),
    ← Real.rpow_natCast M 2, ← Real.rpow_mul hM] at hpow
  constructor
  · exact hbase
  · calc (∑ x ∈ B, clusterEnergy ω S f x ^ (1 + ε / 2))
        ≤ CM * U.latticeVolume * ((∑ x ∈ U.toIntegerCube.vertices,
          clusterEnergy ω S f x) / U.latticeVolume) ^ (1 + ε / 2) := hhigh
      _ ≤ CM * U.latticeVolume * (((8 : ℝ) * d) ^ (1 + ε / 2) *
          M ^ (2 * (1 + ε / 2))) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hCM U.latticeVolume_pos.le)
      _ = _ := by ring

/-- Subtracting a constant leaves the incident energy unchanged and bounds the directed energy. -/
theorem cubeEnergy_sub_const_le_two_clusterEnergy {ω : Configuration d} (U : TriadicCube d)
    {S : Finset (Vertex d)} (hS : crossingClusterVertices ω U ⊆ S)
    (f : Vertex d → ℝ) (c : ℝ) (x : Vertex d) :
    Rigidity.Dirichlet.cubeEnergy ω U (fun y => f y - c) x ≤ 2 * clusterEnergy ω S f x := by
  have he : clusterEnergy ω S (fun y => f y - c) x = clusterEnergy ω S f x := by
    unfold clusterEnergy
    split_ifs
    · exact clusterGradSq_sub_const_eq S f c x
    · rfl
  rw [← he]
  exact cubeEnergy_le_two_clusterEnergy U hS (fun y => f y - c) x

end Rigidity.Proofs.Regularity
