import PercolationClusterHomogenization.Proofs.Cluster.GeneralInnerCells
import PercolationClusterHomogenization.Proofs.Cluster.MeyersFixedCellMoment
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuMonotone

/-!
# Fixed-moment Meyers estimates on inner cells

Local estimates on the triadic cells meeting the inner cube can be summed
using the partition of the parent cube into its subcubes.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- Local power-average bounds on inner cells sum to a bound on any subset of the inner cube. -/
theorem sum_innerCube_rpow_le_of_cell_avg (U : TriadicCube d) {j : ℕ} (hj : j < U.scale)
    (B : Finset (Vertex d)) (hB : B ⊆ (innerCube U j).vertices)
    (E : Vertex d → ℝ) (hE : ∀ x, 0 ≤ E x) {q C : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ x ∈ (innerCube U j).vertices,
      avg (cube j x) (fun y => E y ^ q) ≤
        C * ((∑ y ∈ U.toIntegerCube.vertices, E y) / U.latticeVolume) ^ q) :
    ∑ x ∈ B, E x ^ q ≤ C * U.latticeVolume *
      ((∑ y ∈ U.toIntegerCube.vertices, E y) / U.latticeVolume) ^ q := by
  have hn : j ≤ U.scale := hj.le
  have hBU : B ⊆ U.toIntegerCube.vertices := hB.trans (innerCube_subset hj)
  set L : ℝ := ((3 : ℝ) ^ j) ^ d with hL
  set X : ℝ := ((∑ y ∈ U.toIntegerCube.vertices, E y) / U.latticeVolume) ^ q with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => hE x)
    U.latticeVolume_pos.le) _
  have hterm : ∀ T ∈ U.subcubesAt j,
      (∑ x ∈ T.toIntegerCube.vertices, if x ∈ B then E x ^ q else 0) ≤ L * (C * X) := by
    intro T hT
    by_cases hmeet : ∃ z ∈ T.toIntegerCube.vertices, z ∈ B
    · obtain ⟨z, hzT, hzB⟩ := hmeet
      have hTs : T.scale = j := TriadicCube.scale_of_mem_subcubesAt hT
      have hzT' : z ∈ T.vertices := (T.mem_toIntegerCube_vertices z).1 hzT
      have hTeq : T = ⟨j, idx j z⟩ :=
        TriadicCube.eq_of_mem_of_scale_eq (by simpa using hTs) hzT'
          (mem_triadicCube_idx_iff.2 (mem_cube_self j z))
      have hQ : T.toIntegerCube.vertices = cube j z := by
        ext x
        rw [T.mem_toIntegerCube_vertices, hTeq, mem_triadicCube_idx_iff]
      have hloc := hlocal z (hB hzB)
      have hcard : ((cube j z).card : ℝ) = L := by rw [card_cube, hL]
      have hsum : ∑ x ∈ cube j z, E x ^ q ≤ L * (C * X) := by
        rw [avg, div_le_iff₀ (card_cube_pos j z), hcard] at hloc
        exact hloc.trans_eq (by ring)
      calc (∑ x ∈ T.toIntegerCube.vertices, if x ∈ B then E x ^ q else 0)
          ≤ ∑ x ∈ T.toIntegerCube.vertices, E x ^ q :=
            Finset.sum_le_sum fun x _ => by
              split_ifs
              · exact le_rfl
              · exact Real.rpow_nonneg (hE x) _
        _ = ∑ x ∈ cube j z, E x ^ q := by rw [hQ]
        _ ≤ _ := hsum
    · have hz : ∑ x ∈ T.toIntegerCube.vertices, (if x ∈ B then E x ^ q else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxB : x ∉ B := fun h => hmeet ⟨x, hx, h⟩
        simp only [hxB, if_false]
      rw [hz]
      positivity
  have hsum : ∑ x ∈ B, E x ^ q =
      ∑ T ∈ U.subcubesAt j, ∑ x ∈ T.toIntegerCube.vertices,
        if x ∈ B then E x ^ q else 0 := by
    rw [← sum_triadicCubeAt_eq hn (fun _ x => if x ∈ B then E x ^ q else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hBU]
  rw [hsum]
  calc (∑ T ∈ U.subcubesAt j, ∑ x ∈ T.toIntegerCube.vertices,
          (if x ∈ B then E x ^ q else 0)) ≤ ∑ _T ∈ U.subcubesAt j, L * (C * X) :=
        Finset.sum_le_sum hterm
    _ = U.latticeVolume * (C * X) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hL, card_subcubesAt_mul_general U hn]
    _ = _ := by ring

/-- A fixed cell-size moment on the parent cube yields a Meyers bound on every subset of its
inner cube, with the energy averaged only over the parent. -/
theorem exists_sum_innerCube_clusterEnergy_rpow_le (hd : 1 ≤ d) (A₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ω : Configuration d) (U : TriadicCube d) (j : ℕ), U.scale = j + 2 →
      ∀ (C₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (s : Vertex d → ℕ)
        (B : Finset (Vertex d)), B ⊆ (innerCube U j).vertices →
        (∀ a ∈ C₀, ∀ b, (openGraph ω).Adj a b → b ∈ U.toIntegerCube.vertices → b ∈ C₀) →
        (∀ a ∈ C₀, a ∈ U.toIntegerCube.vertices →
          (∀ b, (openGraph ω).Adj a b → b ∈ C₀) → openLaplacian ω u a = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ U.toIntegerCube.vertices, s z ≤ j) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ U.toIntegerCube.vertices →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω) →
        (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ)) ≤
          K * U.latticeVolume →
        ∑ x ∈ B, clusterEnergy ω C₀ u x ^ (1 + ε / 2) ≤ C * U.latticeVolume *
          ((∑ x ∈ U.toIntegerCube.vertices, clusterEnergy ω C₀ u x) /
            U.latticeVolume) ^ (1 + ε / 2) := by
  obtain ⟨ε, hε, hMey⟩ := meyers_rh_fixed_cell_moment hd A₀
  refine ⟨ε, hε, fun K hK => ?_⟩
  obtain ⟨CM, hCM, hMey⟩ := hMey ((9 : ℝ) ^ d * K) (by positivity)
  refine ⟨CM * ((3 : ℝ) ^ d) ^ (1 + ε / 2), by positivity, ?_⟩
  intro ω U j hscale C₀ u s B hB hcl hharm hcell hnb hcap hrh hmom
  have hj : j < U.scale := by rw [hscale]; omega
  let E : Vertex d → ℝ := clusterEnergy ω C₀ u
  have hE : ∀ x, 0 ≤ E x := fun x => clusterEnergy_nonneg ω C₀ u x
  have hvol : U.latticeVolume = (9 : ℝ) ^ d * ((3 : ℝ) ^ j) ^ d := by
    rw [TriadicCube.latticeVolume, hscale, pow_add, show (3 : ℝ) ^ 2 = 9 by norm_num, mul_pow]
    ring
  apply sum_innerCube_rpow_le_of_cell_avg U hj B hB E hE (by positivity)
  intro x hx
  have henl : enl 1 j x ⊆ U.toIntegerCube.vertices := enl_subset_of_mem_innerCube hj hx
  have hinner : cube j x ⊆ U.toIntegerCube.vertices := (cube_subset_enl 1 j x).trans henl
  have houterCells : ∀ z ∈ enl 1 j x, cube (s z) z ⊆ enl 1 j x := by
    intro z hz
    exact (cube_mono (hcap z (henl hz)) z).trans (cube_subset_enl_of_mem hz)
  have hinnerCells : ∀ z ∈ cube j x, cube (s z) z ⊆ cube j x := by
    intro z hz
    have h := cube_mono (hcap z (hinner hz)) z
    rwa [cube_eq_of_mem hz] at h
  have hQ : (∑ z ∈ cube j x, ((3 : ℝ) ^ s z) ^ (2 * d : ℕ)) ≤
      ((9 : ℝ) ^ d * K) * (cube j x).card := by
    calc (∑ z ∈ cube j x, ((3 : ℝ) ^ s z) ^ (2 * d : ℕ))
        ≤ ∑ z ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ s z) ^ (2 * d : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hinner fun z _ _ => by positivity
      _ ≤ K * U.latticeVolume := hmom
      _ = _ := by rw [hvol, card_cube]; ring
  have hlocal := hMey ω C₀ u j x s
    (fun a ha b hab hb => hcl a ha b hab (henl hb))
    (fun a ha haE hall => hharm a ha (henl haE) hall)
    hcell hnb houterCells hinnerCells
    (fun k y hsy hsub => hrh k y hsy (hsub.trans henl)) hQ
  have hEC : (0 : ℝ) ≤ ∑ y ∈ U.toIntegerCube.vertices, E y :=
    Finset.sum_nonneg fun y _ => hE y
  have hEavg : 0 ≤ avg (enl 1 j x) E :=
    div_nonneg (Finset.sum_nonneg fun y _ => hE y) (Nat.cast_nonneg _)
  have hsumE : ∑ y ∈ enl 1 j x, E y ≤ ∑ y ∈ U.toIntegerCube.vertices, E y :=
    Finset.sum_le_sum_of_subset_of_nonneg henl fun y _ _ => hE y
  have hcard : ((enl 1 j x).card : ℝ) = (3 : ℝ) ^ d * ((3 : ℝ) ^ j) ^ d := by
    rw [card_enl, pow_succ, mul_pow]
    ring
  have hvol' : U.latticeVolume = (3 : ℝ) ^ d * (enl 1 j x).card := by
    rw [hvol, hcard, show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
    ring
  have hcard0 : (0 : ℝ) < (enl 1 j x).card := by rw [card_enl]; positivity
  have havg : avg (enl 1 j x) E ≤ (3 : ℝ) ^ d *
      ((∑ y ∈ U.toIntegerCube.vertices, E y) / U.latticeVolume) := by
    rw [avg, hvol']
    have heq : (3 : ℝ) ^ d * ((∑ y ∈ U.toIntegerCube.vertices, E y) /
        ((3 : ℝ) ^ d * (enl 1 j x).card)) =
        (∑ y ∈ U.toIntegerCube.vertices, E y) / (enl 1 j x).card := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hsumE hcard0.le
  have hpow := Real.rpow_le_rpow hEavg havg (show 0 ≤ 1 + ε / 2 by linarith)
  rw [Real.mul_rpow (by positivity) (div_nonneg hEC U.latticeVolume_pos.le)] at hpow
  exact hlocal.trans ((mul_le_mul_of_nonneg_left hpow hCM).trans_eq (by ring))

end Rigidity.Proofs.Regularity
