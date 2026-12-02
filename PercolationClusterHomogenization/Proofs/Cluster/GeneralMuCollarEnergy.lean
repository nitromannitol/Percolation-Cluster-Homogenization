import PercolationClusterHomogenization.Proofs.Cluster.GeneralCoarsenedGradientMoment
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuCollarGeometry
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuPairingSupport
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuVariationalDifference
import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocCompare

/-!
# Energy discrepancy for a restricted pairing

When both variations use the same cluster and anchors, restricting the
pairing to interior edges changes the solution by an energy controlled by
the fraction of sites on the collar and a moment of partition cell sizes.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.Dirichlet

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d}

/-- If every edge starting outside `T` stays inside `D`, the energy
discrepancy from restricting the pairing to `D` is bounded by the
square root of the volume fraction of `T`. -/
theorem cubeForm_sub_self_div_le_of_restricted_variation
    (hd : 0 < d) (hP : PartitionEvent ω) (hU : PartitionResolved ω U)
    {T D : Finset (Vertex d)} (hT : T ⊆ U.toIntegerCube.vertices)
    (hcover : ∀ x ∈ U.toIntegerCube.vertices, x ∉ T → ∀ i : Fin d,
      x + unit i ∈ U.toIntegerCube.vertices → x ∈ D ∧ x + unit i ∈ D)
    (q : Fin d → ℝ) {u v : CubeFun ω U}
    (hu : u ∈ cubeHarmonic ω U) (hv : v ∈ cubeHarmonic ω U)
    (hf : ∀ w ∈ cubeHarmonic ω U, cubeForm ω U w u = cubeCoarsePairing ω U q w)
    (hg : ∀ w ∈ cubeHarmonic ω U,
      cubeForm ω U w v = cubeFieldPairing ω U (cubeRestrictField D (fun _ => q)) w) :
    cubeForm ω U (u - v) (u - v) / U.latticeVolume ≤
      ((∑ i, |q i|) * √(2 * (d : ℝ)) * ((T.card : ℝ) / U.latticeVolume) ^ (1 / 4 : ℝ) *
        coarseGradConstant d *
        (partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume) ^
          (1 / 4 : ℝ)) ^ 2 := by
  classical
  let V := U.latticeVolume
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  let M := partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / V
  let t := ((T.card : ℝ) / V) ^ (1 / 4 : ℝ)
  let A := H * √(2 * (d : ℝ)) * t * C * M ^ (1 / 4 : ℝ)
  have hV : 0 < V := U.latticeVolume_pos
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hC : 0 ≤ C := coarseGradConstant_nonneg d
  have hM : 0 ≤ M :=
    div_nonneg (partitionSizeSum_nonneg _ _) hV.le
  have ht : 0 ≤ t := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hV.le) _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  change cubeForm ω U (u - v) (u - v) / V ≤ A ^ 2
  apply cubeForm_sub_self_div_le_sq_of_variational_difference hu hv hf hg hA
  intro w _
  let g : Vertex d → Fin d → ℝ := (fun _ => q) - cubeRestrictField D (fun _ => q)
  have hgb (x : Vertex d) (i : Fin d) : |g x i| ≤ H := by
    simp only [g, Pi.sub_apply, cubeRestrictField]
    split_ifs
    · simpa only [sub_self, abs_zero] using hH
    · simpa only [sub_zero] using abs_le_sum_abs q i
  have hzero (x : Vertex d) (hx : x ∈ U.toIntegerCube.vertices) (hxT : x ∉ T)
      (i : Fin d) (hi : x + unit i ∈ U.toIntegerCube.vertices) : g x i = 0 := by
    simp only [g, Pi.sub_apply, cubeRestrictField, if_pos (hcover x hx hxT i hi), sub_self]
  let E := cubeForm ω U w w / V
  let F := gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices (cubeCoarsen ω U w)
  let X := (∑ x ∈ U.toIntegerCube.vertices, F x ^ (4 / 3 : ℝ)) / V
  have hE : 0 ≤ E := div_nonneg (cubeForm_self_nonneg w) hV.le
  have hX : 0 ≤ X := div_nonneg (Finset.sum_nonneg fun x _ =>
    Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _) hV.le
  have hFour : X ≤ C ^ (4 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) :=
    sum_gradNormIn_cubeCoarsen_four_thirds_div_le hd hP hU w
  have hPower : X ^ (3 / 4 : ℝ) ≤ C * M ^ (1 / 4 : ℝ) * √E := by
    refine (Real.rpow_le_rpow hX hFour (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg hE _), Real.mul_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM _),
      ← Real.rpow_mul hC, ← Real.rpow_mul hM, ← Real.rpow_mul hE, Real.sqrt_eq_rpow]
    norm_num
  rw [cubeCoarsePairing_eq_cubeFieldPairing_const, cubeFluxPairing_zero_slope, add_zero,
    ← cubeFieldPairing_sub]
  change cubeFieldPairing ω U g w / V ≤ A * √E
  calc
    _ ≤ |cubeFieldPairing ω U g w| / V :=
      div_le_div_of_nonneg_right (le_abs_self _) hV.le
    _ ≤ H * √(2 * (d : ℝ)) * (t * X ^ (3 / 4 : ℝ)) :=
      abs_cubeFieldPairing_div_le_of_support_four_thirds hT g hH hgb hzero w
    _ ≤ H * √(2 * (d : ℝ)) * (t * (C * M ^ (1 / 4 : ℝ) * √E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower ht) (by positivity)
    _ = A * √E := by dsimp only [A]; ring

/-- The energy change for the interior pairing has the square-root collar
rate for the global optimizer and any solution of the trimmed variation
on the same harmonic space with the same anchors. -/
theorem cubeForm_cubeMuMinimizer_sub_self_div_le_of_innerCube_variation
    (hd : 0 < d) (hP : PartitionEvent ω) (hU : PartitionResolved ω U) {n : ℕ}
    (hn : n < U.scale) (q : Fin d → ℝ) {v : CubeFun ω U}
    (hv : v ∈ cubeHarmonic ω U)
    (hg : ∀ w ∈ cubeHarmonic ω U,
      cubeForm ω U w v =
        cubeFieldPairing ω U (cubeRestrictField (innerCube U n).vertices (fun _ => q)) w) :
    cubeForm ω U (cubeMuMinimizer ω U q - v) (cubeMuMinimizer ω U q - v) / U.latticeVolume ≤
      (∑ i, |q i|) ^ 2 * (2 * (d : ℝ)) * coarseGradConstant d ^ 2 * √(4 * (d : ℝ)) *
        √(((1 : ℝ) / 3) ^ (U.scale - n)) *
        √(partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume) := by
  let T := cubeLayer U.toIntegerCube (3 ^ n + 1)
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  let a := (T.card : ℝ) / U.latticeVolume
  let b := 4 * (d : ℝ) * ((1 : ℝ) / 3) ^ (U.scale - n)
  let M := partitionSizeSum ω U.toIntegerCube.vertices (4 * d - 3) / U.latticeVolume
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) U.latticeVolume_pos.le
  have hab : a ≤ b := card_cubeLayer_pow_add_one_div_le hn.le
  have hM : 0 ≤ M := div_nonneg (partitionSizeSum_nonneg _ _) U.latticeVolume_pos.le
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hC : 0 ≤ C := coarseGradConstant_nonneg d
  obtain ⟨hu, hf⟩ := cubeMuMinimizer_spec hd hP hU q
  have hEnergy :
      cubeForm ω U (cubeMuMinimizer ω U q - v) (cubeMuMinimizer ω U q - v) / U.latticeVolume ≤
        (H * √(2 * (d : ℝ)) * a ^ (1 / 4 : ℝ) * C * M ^ (1 / 4 : ℝ)) ^ 2 :=
    cubeForm_sub_self_div_le_of_restricted_variation hd hP hU (cubeLayer_subset _ _)
      (fun x hx hT i _ => mem_innerCube_vertices_and_add_unit_of_not_mem_cubeLayer hn hx hT i)
      q hu hv hf hg
  have hrpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    norm_num
  refine hEnergy.trans ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow a ha, hrpow M hM]
  calc
    _ ≤ H ^ 2 * (2 * (d : ℝ)) * √b * C ^ 2 * √M := by
      gcongr
    _ = _ := by
      rw [show √b = √(4 * (d : ℝ)) * √(((1 : ℝ) / 3) ^ (U.scale - n)) from
        Real.sqrt_mul (by positivity) _]
      ring

end Rigidity.Percolation
