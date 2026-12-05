import PercolationClusterHomogenization.Proofs.Conductance.CubeMuNuComparison
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuUpperBound
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuLowerBound

/-!
# Deterministic lower bound for `ν` on triadic cubes of `ℤ^d` with conductances

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeNuLowerBound.lean`. For a resolved
triadic cube `U` of side `L` on the partition event, the comparison of `μ(U, κ p)` and `ν(U, p)`
(Corollary 4.6, `exists_envCubeMu_le_envCubeNu_sub`), the upper bound for `-μ` (Lemma 4.4,
`neg_envCubeMu_le`) and the bound on the boundary error (proof of Lemma 4.5, `cubeBoundaryError_le`)
give, for every `κ > 0`,

`κ |p|² ≤ ν(U, p) + d C₃² λ⁻¹ κ² |p|₁² S₁ / |U| + κ |p|² / L +
  κ |p|₁² (S₂ / |U| + 3^d (4 d S₃ √L / |U|) / 2 + 2 d λ⁻¹ / √L)`,

with `S₁ = ∑_{x ∈ U} s_x^{2d-2}`, `S₂` the sum of the partition sizes over the faces of `U` and
`S₃ = ∑_{z ∈ U} ∑_i s_z^{2d-2} 1{margin_i(z) < s_z}`, `s_x` the partition sizes. This is the
deterministic step of the proof of Lemma 4.7 of Armstrong and Dario, (4.31). The conductances
change two constants with respect to the unit-conductance statement: the first error term carries
the factor `λ⁻¹` of `neg_envCubeMu_le`, and the last term `3^d / (2 √L)` becomes `2 d λ⁻¹ / √L`,
because the boundary error is controlled by the unweighted energy
`B(v, v) ≤ λ⁻¹ B_a(v, v) ≤ 2 λ⁻¹ |U| ν(U, p) ≤ 2 d λ⁻¹ |U| |p|₁²`
(`lam_mul_cubeForm_le_envForm`, `envForm_le_of_envCubeNu_variation`, `envCubeNu_le`).
-/

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Deterministic lower bound for `ν`** (Armstrong and Dario, proof of Lemma 4.7, with
conductances). The first error term has the extra factor `λ⁻¹` and the last term `3^d / (2 √L)` of
the unit statement is replaced by `2 d λ⁻¹ / √L`. -/
theorem le_envCubeNu_add_of_resolved (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ)
    (hp : 0 < ∑ i, |p i|) {κ : ℝ} (hκ : 0 < κ) :
    κ * ∑ i, p i ^ 2 ≤ envCubeNu a U p +
      d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * (∑ i, |p i|) ^ 2 *
        (∑ z ∈ U.toIntegerCube.vertices,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1))) /
          U.latticeVolume +
      κ * (∑ i, p i ^ 2) / (3 : ℝ) ^ U.scale +
      κ * (∑ i, |p i|) ^ 2 * ((∑ i : Fin d,
        (∑ x ∈ U.toIntegerCube.upperFace i,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x +
          ∑ x ∈ U.toIntegerCube.lowerFace i,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x)) / U.latticeVolume +
        3 ^ d * (4 * d * (∑ z ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
            (if (U.margin z i : ℝ) <
                TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
              then 1 else 0)) * √((3 : ℝ) ^ U.scale) / U.latticeVolume) / 2 +
          2 * d * (lam : ℝ)⁻¹ / √((3 : ℝ) ^ U.scale)) := by
  -- the quantities of the statement
  obtain ⟨S₁, hS₁⟩ : ∃ x : ℝ, x = ∑ z ∈ U.toIntegerCube.vertices,
      TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ x : ℝ, x = ∑ i : Fin d,
      (∑ x ∈ U.toIntegerCube.upperFace i,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x +
        ∑ x ∈ U.toIntegerCube.lowerFace i,
          TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) x) := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃⟩ : ∃ x : ℝ, x = ∑ z ∈ U.toIntegerCube.vertices, ∑ i : Fin d,
      TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
        (if (U.margin z i : ℝ) <
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
          then 1 else 0) := ⟨_, rfl⟩
  rw [← hS₁, ← hS₂, ← hS₃]
  obtain ⟨P, hPdef⟩ : ∃ x : ℝ, x = ∑ i, |p i| := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = ∑ i, p i ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = (3 : ℝ) ^ U.scale := ⟨_, rfl⟩
  rw [← hPdef, ← hSdef, ← hL]
  rw [← hPdef] at hp
  have hvol := U.latticeVolume_pos
  have hL0 : 0 < L := by rw [hL]; positivity
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  obtain ⟨v, hv, hvar, hle⟩ := exists_envCubeMu_le_envCubeNu_sub hd hP hU p (κ • p)
  have hs : ∑ i, (κ • p) i * p i = κ * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hP' : ∑ i, |(κ • p) i| = κ * P := by
    rw [hPdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hκ]
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hsize : (U.toIntegerCube.size : ℝ) = L := by
    rw [hL]
    change ((3 ^ U.scale : ℕ) : ℝ) = _
    push_cast
    rfl
  rw [hs, hP', abs_of_nonneg (by positivity : 0 ≤ κ * S), hsize] at hle
  -- the upper bound for `-μ`
  have hmu := neg_envCubeMu_le hd hP hU (κ • p)
  rw [hP'] at hmu
  have hC1 : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      ((3 : ℝ) ^ (partitionCube (openEdges a) z).scale) ^ (2 * (d - 1)) ≤ S₁ := by
    rw [hS₁]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun z _ _ => by positivity).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    rw [stoppingSize_goodCubes_eq hP z]
  have hmu' : -envCubeMu a U (κ • p) ≤
      d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 * S₁ / U.latticeVolume := by
    refine hmu.trans (div_le_div_of_nonneg_right ?_ hvol.le)
    rw [show (d : ℝ) * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (κ * P) ^ 2 =
      d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * κ ^ 2 * P ^ 2 by ring]
    have hli : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.2 lam.2.1.le
    exact mul_le_mul_of_nonneg_left hC1 (by positivity)
  -- the boundary error
  have hτ0 : 0 < 1 / (P * √L) := by positivity
  have hBE := cubeBoundaryError_le hd hP hU p v hτ0
  have hW : ∑ z ∈ crossingClusterVertices (openEdges a) U,
      cubeBoundaryWeight (openEdges a) U z ^ 2 ≤ 4 * d * S₃ := by
    calc ∑ z ∈ crossingClusterVertices (openEdges a) U, cubeBoundaryWeight (openEdges a) U z ^ 2
        ≤ ∑ z ∈ crossingClusterVertices (openEdges a) U, 4 * d * ∑ i : Fin d,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
              (if (U.margin z i : ℝ) <
                  TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
                then 1 else 0) :=
          Finset.sum_le_sum fun z _ => cubeBoundaryWeight_sq_le hP U z
      _ ≤ ∑ z ∈ U.toIntegerCube.vertices, 4 * d * ∑ i : Fin d,
            TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z ^ (2 * (d - 1)) *
              (if (U.margin z i : ℝ) <
                  TriadicCube.stoppingSize (TriadicCube.goodCubes (openEdges a)) z
                then 1 else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun z _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
          exact mul_nonneg (pow_nonneg (stoppingSize_nonneg _ _) _) (by split_ifs <;> norm_num)
      _ = 4 * d * S₃ := by rw [hS₃, Finset.mul_sum]
  have hfaces : ∑ i, (∑ x ∈ U.toIntegerCube.upperFace i,
      (∑ j, |p j|) * 3 ^ (partitionCube (openEdges a) x).scale + ∑ x ∈ U.toIntegerCube.lowerFace i,
        (∑ j, |p j|) * 3 ^ (partitionCube (openEdges a) x).scale) = P * S₂ := by
    rw [hS₂, hPdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
      rw [stoppingSize_goodCubes_eq hP x]
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hB : 2 * cubeForm (openEdges a) U v v ≤ 4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * P ^ 2 := by
    have h1 := envForm_le_of_envCubeNu_variation a p hv hvar
    have h2 := envCubeNu_le a U p
    rw [← hPdef] at h2
    have h3 := lam_mul_cubeForm_le_envForm a U v
    have h4 : (lam : ℝ) * (2 * cubeForm (openEdges a) U v v) ≤
        4 * d * U.latticeVolume * P ^ 2 := by
      have : U.latticeVolume * envCubeNu a U p ≤ U.latticeVolume * (d * P ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hvol.le
      nlinarith
    have h5 : 2 * cubeForm (openEdges a) U v v =
        (lam : ℝ)⁻¹ * ((lam : ℝ) * (2 * cubeForm (openEdges a) U v v)) := by
      field_simp
    rw [h5]
    calc (lam : ℝ)⁻¹ * ((lam : ℝ) * (2 * cubeForm (openEdges a) U v v))
        ≤ (lam : ℝ)⁻¹ * (4 * d * U.latticeVolume * P ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hlam.le)
      _ = 4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * P ^ 2 := by ring
  rw [hfaces] at hBE
  have hBE' : cubeBoundaryError (openEdges a) U p v ≤ P * S₂ +
      (3 ^ d * (4 * d * S₃) / (1 / (P * √L)) +
        1 / (P * √L) * (4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * P ^ 2)) / 2 := by
    refine hBE.trans ?_
    have h1 : (3 ^ d * ∑ z ∈ crossingClusterVertices (openEdges a) U,
        cubeBoundaryWeight (openEdges a) U z ^ 2) / (1 / (P * √L)) ≤
        3 ^ d * (4 * d * S₃) / (1 / (P * √L)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hτ0.le
    have h2 : 1 / (P * √L) * (2 * cubeForm (openEdges a) U v v) ≤
        1 / (P * √L) * (4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * P ^ 2) :=
      mul_le_mul_of_nonneg_left hB hτ0.le
    linarith
  -- assembling
  have hkey : κ * P * (P * S₂ + (3 ^ d * (4 * d * S₃) / (1 / (P * √L)) + 1 / (P * √L) *
      (4 * d * (lam : ℝ)⁻¹ * U.latticeVolume * P ^ 2)) / 2) / U.latticeVolume = κ * P ^ 2 *
        (S₂ / U.latticeVolume + 3 ^ d * (4 * d * S₃ * √L / U.latticeVolume) / 2 +
          2 * d * (lam : ℝ)⁻¹ / √L) := by
    field_simp
    ring
  have hBEterm : κ * P * cubeBoundaryError (openEdges a) U p v / U.latticeVolume ≤
      κ * P ^ 2 * (S₂ / U.latticeVolume +
        3 ^ d * (4 * d * S₃ * √L / U.latticeVolume) / 2 + 2 * d * (lam : ℝ)⁻¹ / √L) := by
    rw [← hkey]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBE' (by positivity)) hvol.le
  linarith

end Rigidity.Conductance
