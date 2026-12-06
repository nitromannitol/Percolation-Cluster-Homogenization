import PercolationClusterHomogenization.Proofs.Conductance.MinimalSet
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSubaddTail

/-!
# Bounds on the event of small partition cubes with conductances

The weighted version of the two bounds of `Proofs/Cluster/GeneralSubaddTail.lean` that depend on
the conductances. On the event `PartitionSizeLe (openEdges a) U ℓ`, with `w = 3^ℓ` and
`L = 3^{scale U}`, the sums of the partition sizes on the faces and near the faces of `U` are those
of the unit file (`faceSizeSum_le_of_sizeLe`, `marginSizeSum_le_of_sizeLe`, used as they are at
`ω = openEdges a`). The two conductance-dependent quantities are then bounded as follows.

* **The comparison error** `envCubeComparisonError a U ≤ Yc(ℓ) L^{-1/2}`
  (`envCubeComparisonError_le_of_sizeLe`), with the weighted constant
  `envComparisonCap d lam ℓ = 1 + 2 d w + 4 d (3^d λ⁻¹ w^{2(d-1)} d e 2 (w + 1))^{1/2}`, in place of
  the unit `comparisonCap d ℓ = 1 + 2 d w + 2 · 3^d (d w^{2(d-1)} d e 2 (w + 1))^{1/2}`: the margin
  term of `envCubeComparisonError` is `4 d (3^d λ⁻¹ M / |U|)^{1/2}` instead of
  `2 · 3^d (d M / |U|)^{1/2}`.
* **The bound of `-μ`** `envCubeMuBound a V ≤ λ⁻¹ d² K² w^{2(d-1)}`
  (`envCubeMuBound_le_of_sizeLe`): the unit bound `cubeMuBound_le_of_sizeLe` multiplied by `λ⁻¹`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The constant of the bound of the weighted comparison error on the event of small partition
cubes: the unit `comparisonCap` with `2 · 3^d √(d ·)` replaced by `4 d √(3^d λ⁻¹ ·)`. -/
noncomputable def envComparisonCap (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (ℓ : ℕ) : ℝ :=
  1 + 2 * d * (3 : ℝ) ^ ℓ + 4 * d * √(3 ^ d * (lam : ℝ)⁻¹ * (((3 : ℝ) ^ ℓ) ^ (2 * (d - 1)) *
    (d * (Real.exp 1 * (2 * ((3 : ℝ) ^ ℓ + 1))))))

/-- The comparison cap is nonnegative. -/
theorem envComparisonCap_nonneg (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (ℓ : ℕ) :
    0 ≤ envComparisonCap d lam ℓ := by
  unfold envComparisonCap
  positivity

/-- **The weighted comparison error on the event of small partition cubes**:
`Y(U) ≤ Yc(ℓ) 3^{-scale U / 2}` with `Yc = envComparisonCap d lam ℓ`. -/
theorem envCubeComparisonError_le_of_sizeLe (hd : 0 < d) {a : Environment d lam}
    {U : TriadicCube d} {ℓ : ℕ} (hS : PartitionSizeLe (openEdges a) U ℓ) :
    envCubeComparisonError a U ≤ envComparisonCap d lam ℓ * (1 / √((3 : ℝ) ^ U.scale)) := by
  set L : ℝ := (3 : ℝ) ^ U.scale with hL
  have hlam : 0 < (lam : ℝ) := lam.2.1
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := by positivity
  set t : ℝ := √L with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hL0
  have htt : t ^ 2 = L := Real.sq_sqrt hL0.le
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hL1
  have hV : U.latticeVolume = L ^ d := rfl
  have hLd : L ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hLdm : 0 < L ^ (d - 1) := by positivity
  set w : ℝ := (3 : ℝ) ^ ℓ with hw
  have hw0 : 0 ≤ w := by positivity
  set Z : ℝ := 3 ^ d * (lam : ℝ)⁻¹ * (w ^ (2 * (d - 1)) *
    (d * (Real.exp 1 * (2 * (w + 1))))) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hF := faceSizeSum_le_of_sizeLe hS
  have hM := marginSizeSum_le_of_sizeLe hS
  rw [← hL, ← hw] at hF hM
  have hF' : faceSizeSum (openEdges a) U / U.latticeVolume ≤ 2 * d * w * (1 / t) := by
    rw [hV, div_le_iff₀ (by positivity)]
    have : 2 * d * w * (1 / t) * L ^ d = 2 * d * w * L ^ (d - 1) * (L / t) := by
      rw [hLd]
      ring
    rw [this]
    have hLt : 1 ≤ L / t := by
      rw [le_div_iff₀ ht0, one_mul, ← htt]
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Nat.cast_nonneg d)) hw0) hLdm.le]
  have hM' : 3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume ≤ Z / L := by
    rw [hV, div_le_div_iff₀ (by positivity) hL0, hLd]
    have h := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 3 ^ d * (lam : ℝ)⁻¹)
    have e : (3 : ℝ) ^ d * (lam : ℝ)⁻¹ * (w ^ (2 * (d - 1)) *
        (d * (Real.exp 1 * (2 * L ^ (d - 1) * (w + 1))))) = Z * L ^ (d - 1) := by
      rw [hZ]
      ring
    rw [e] at h
    nlinarith [hL0]
  have hsq : √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume) ≤
      √Z * (1 / t) := by
    calc √(3 ^ d * (lam : ℝ)⁻¹ * marginSizeSum (openEdges a) U / U.latticeVolume)
        ≤ √(Z / L) := Real.sqrt_le_sqrt hM'
      _ = √Z * (1 / t) := by rw [Real.sqrt_div' _ hL0.le, ht, div_eq_mul_one_div]
  have h1L : 1 / L ≤ 1 / t := by
    rw [div_le_div_iff₀ hL0 ht0, one_mul, one_mul, ← htt]
    nlinarith
  unfold envCubeComparisonError
  rw [← hL]
  have e : envComparisonCap d lam ℓ * (1 / t) = 1 * (1 / t) + 2 * d * w * (1 / t) +
      4 * d * (√Z * (1 / t)) := by
    rw [envComparisonCap, ← hw, ← hZ]
    ring
  rw [e]
  have k := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * d)
  linarith

/-- **The bound of `-μ` on the event of small partition cubes, with conductances**: the unit
`cubeMuBound_le_of_sizeLe` multiplied by `λ⁻¹`. -/
theorem envCubeMuBound_le_of_sizeLe {a : Environment d lam} {U V : TriadicCube d} {ℓ : ℕ}
    (hS : PartitionSizeLe (openEdges a) U ℓ) (hVU : V.vertices ⊆ U.vertices) :
    envCubeMuBound a V ≤
      (lam : ℝ)⁻¹ * (d * d * coarseGradConstant d ^ 2 * ((3 : ℝ) ^ ℓ) ^ (2 * (d - 1))) :=
  mul_le_mul_of_nonneg_left (cubeMuBound_le_of_sizeLe hS hVU) (inv_nonneg.2 lam.2.1.le)

end Rigidity.Conductance
