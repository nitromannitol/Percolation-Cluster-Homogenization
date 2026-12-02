import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxComparison
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuPairingSupport
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuVariationalDifference
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRestrictMajorant
import PercolationClusterHomogenization.Proofs.Cluster.IntegerCubeCollarGeometry
import PercolationClusterHomogenization.Proofs.Partition.PartitionClosureFourThirds

/-!
# Collar energy on translated cubes

On the agreement event the two optimizers have the same energy space
and their pairings differ on just the enlarged collar. The four-thirds
coarsened-gradient moment controls this restricted difference.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Dirichlet
open scoped Classical

variable {d : ℕ}

private theorem latticeEdgePairing_restrict {S D : Finset (Vertex d)} (hD : D ⊆ S)
    (g : Vertex d → Fin d → ℝ) (f : Vertex d → ℝ) :
    latticeEdgePairing S (cubeRestrictField D g) f = latticeEdgePairing D g f := by
  let F (x : Vertex d) (i : Fin d) :=
    if x + unit i ∈ S then cubeRestrictField D g x i * (f (x + unit i) - f x) else 0
  have hzero (x : Vertex d) (hx : x ∉ D) : ∑ i, F x i = 0 := by
    exact Finset.sum_eq_zero fun i _ => by simp [F, cubeRestrictField, hx]
  unfold latticeEdgePairing
  change (∑ x ∈ S, ∑ i, F x i) = _
  rw [← Finset.sum_subset hD (fun x _ hx => hzero x hx)]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x + unit i ∈ D
  · have hpair : x ∈ D ∧ x + unit i ∈ D := ⟨hx, hi⟩
    simp only [F, if_pos (hD hi), cubeRestrictField, if_pos hpair, if_pos hi]
  · simp [F, cubeRestrictField, hi]

private theorem latticeEdgePairing_sub_left (D : Finset (Vertex d))
    (f : Vertex d → ℝ) (g h : Vertex d → Fin d → ℝ) :
    latticeEdgePairing D (g - h) f = latticeEdgePairing D g f - latticeEdgePairing D h f := by
  simp only [latticeEdgePairing, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [Pi.sub_apply, sub_mul]

/-- On agreement, the normalized energy difference on the translated
cube is controlled by the collar rate and the partition size moment. -/
theorem translatedCubeMuEnergyDiscrepancy_le_of_agreement
    {ω : Configuration d} {m n : ℕ} {z : Vertex d}
    (hd : 0 < d) (hn : n < m) (hz : ∀ i, (3 : ℤ) ^ n ∣ z i)
    (hP : PartitionEvent ω)
    (hsmall : ∀ x ∈ (translatedCube m z).vertices, (partitionCube ω x).scale < n)
    (hagree : ∀ x ∈ ((translatedCube m z).triadicTrim n).vertices,
      localCappedPartitionCube ω ↑(translatedCube m z).vertices n x = partitionCube ω x)
    (q : Fin d → ℝ) :
    translatedCubeMuEnergyDiscrepancy ω z hd hn hz q ≤
      (∑ i, |q i|) ^ 2 * (2 * (d : ℝ)) * coarseGradConstant d ^ 2 * √(4 * (d : ℝ)) *
        √(((1 : ℝ) / 3) ^ (m - n)) *
        √(partitionSizeSum ω (translatedCube m z).vertices (4 * d - 3) /
          ((translatedCube m z).vertices.card : ℝ)) := by
  let B := translatedCube m z
  let S := B.vertices
  let D := (B.triadicTrim n).vertices
  let T := cubeLayer B (3 ^ n + 1)
  let J := partitionClosureClusterVertices ω S
  let V : ℝ := S.card
  let C := coarseGradConstant d
  let M := partitionSizeSum ω S (4 * d - 3) / V
  let H := ∑ i, |q i|
  let a := (T.card : ℝ) / V
  let b := 4 * (d : ℝ) * ((1 : ℝ) / 3) ^ (m - n)
  let A := H * √(2 * (d : ℝ)) * a ^ (1 / 4 : ℝ) * C * M ^ (1 / 4 : ℝ)
  have hsize : 2 * 3 ^ n ≤ B.size := (two_mul_three_pow_lt_translatedCube_size hn z).le
  have hBsize : B.size = 3 ^ m := rfl
  have hD : D ⊆ S := B.triadicTrim_vertices_subset n hsize
  have hV : 0 < V := by
    dsimp only [V, S]
    rw [IntegerCube.card_vertices_eq, hBsize]
    positivity
  have hC : 0 ≤ C := coarseGradConstant_nonneg d
  have hM : 0 ≤ M := div_nonneg (partitionSizeSum_nonneg _ _) hV.le
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hV.le
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hab : a ≤ b := B.card_cubeLayer_pow_add_one_div_le hBsize hn.le
  have hcl : partitionClosure ω S = S :=
    partitionClosure_translatedCube_eq_of_cell_scale_le hP hn.le hz (fun x hx => (hsmall x hx).le)
  have hJ : J ⊆ S := by rw [← hcl]; exact Finset.filter_subset _ _
  have hjM : partitionSizeSum ω J (4 * d - 3) / V ≤ M :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hJ
      (fun x _ _ => pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _)) hV.le
  have hboxA := mem_boxLocalCappedStrictEvent_of_partitionCube_scale_lt hd hP hsmall
  have hCJ := boxLocalCrossingClusterVertices_eq_partitionClosureClusterVertices hd hP hn hz hsmall hagree
  let u := partitionClosureMuMinimizer ω S hd B.latticeConnected q
  let v := cast (congrArg FiniteClusterFun hCJ) (translatedCubeLocalMuMinimizer ω z hd hn hz q)
  obtain ⟨hu, hglobal⟩ := partitionClosureMuMinimizer_spec hd hP B.latticeConnected q
  obtain ⟨hv, hlocal⟩ := translatedCubeLocalMuMinimizer_cast_spec hd hn hz hboxA hcl hCJ hagree q
  have hf : ∀ w ∈ partitionClosureHarmonic ω S,
      finiteClusterForm ω J w u =
        latticeEdgePairing S (fun _ => q) (partitionClosureCoarsen ω S w) := by
    intro w hw
    rw [hglobal w hw, partitionClosureMuPairing_apply, hcl]
  have henergy :
      finiteClusterForm ω J (u - v) (u - v) / V ≤ A ^ 2 := by
    apply bilinForm_sub_self_div_le_sq_of_variational_difference (finiteClusterForm ω J)
      (partitionClosureHarmonic ω S) finiteClusterForm_symm finiteClusterForm_self_nonneg hV
      hu hv hf hlocal hA
    intro w _
    let f := partitionClosureCoarsen ω S w
    let g : Vertex d → Fin d → ℝ := (fun _ => q) - cubeRestrictField D (fun _ => q)
    let E := finiteClusterForm ω J w w / V
    let X := (∑ x ∈ S, gradNormIn (nearestNeighborGraph d) S f x ^ (4 / 3 : ℝ)) / V
    have hg (x : Vertex d) (i : Fin d) : |g x i| ≤ H := by
      simp only [g, Pi.sub_apply, cubeRestrictField]
      split_ifs
      · simpa only [sub_self, abs_zero] using hH
      · simpa only [sub_zero] using abs_le_sum_abs q i
    have hzero (x : Vertex d) (hx : x ∈ S) (hxT : x ∉ T) (i : Fin d)
        (_ : x + unit i ∈ S) : g x i = 0 := by
      have hpair : x ∈ D ∧ x + unit i ∈ D :=
        B.mem_triadicTrim_vertices_and_add_unit_of_not_mem_cubeLayer n hsize hx hxT i
      simp only [g, Pi.sub_apply, cubeRestrictField, if_pos hpair, sub_self]
    have hFour := partitionClosure_sum_coarseGradient_four_thirds_div_le hd hP S
      B.latticeConnected (fun x => finiteClusterEval J x w) V hV
    rw [hcl, sum_gradNormIn_sq_eq_finiteClusterForm] at hFour
    have hXbound : X ≤ C ^ (4 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * E ^ (2 / 3 : ℝ) := by
      refine hFour.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
        (div_nonneg (finiteClusterForm_self_nonneg w) hV.le) _))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg (partitionSizeSum_nonneg _ _) hV.le) hjM (by norm_num))
        (Real.rpow_nonneg hC _)
    have hE : 0 ≤ E := div_nonneg (finiteClusterForm_self_nonneg w) hV.le
    have hX : 0 ≤ X := div_nonneg (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _) hV.le
    have hquarter : X ^ (3 / 4 : ℝ) ≤ C * M ^ (1 / 4 : ℝ) * √E := by
      refine (Real.rpow_le_rpow hX hXbound (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM _))
        (Real.rpow_nonneg hE _), Real.mul_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg hM _),
        ← Real.rpow_mul hC, ← Real.rpow_mul hM, ← Real.rpow_mul hE, Real.sqrt_eq_rpow]
      norm_num
    change (latticeEdgePairing S (fun _ => q) f - latticeEdgePairing D (fun _ => q) f) / V ≤ A * √E
    rw [← latticeEdgePairing_restrict hD (fun _ => q) f, ← latticeEdgePairing_sub_left]
    change latticeEdgePairing S g f / V ≤ A * √E
    calc
      _ ≤ |latticeEdgePairing S g f| / V := div_le_div_of_nonneg_right (le_abs_self _) hV.le
      _ ≤ H * √(2 * (d : ℝ)) * (a ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) :=
        abs_latticeEdgePairing_div_le_of_support_four_thirds (cubeLayer_subset _ _)
          g hH hg hzero hV f
      _ ≤ H * √(2 * (d : ℝ)) * (a ^ (1 / 4 : ℝ) * (C * M ^ (1 / 4 : ℝ) * √E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquarter (Real.rpow_nonneg ha _))
          (by positivity)
      _ = _ := by dsimp only [A]; ring
  dsimp only [translatedCubeMuEnergyDiscrepancy]
  rw [dif_pos hCJ]
  change finiteClusterForm ω J (u - v) (u - v) / V ≤ _
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]
    norm_num
  calc
    _ ≤ A ^ 2 := henergy
    _ = H ^ 2 * (2 * (d : ℝ)) * √a * C ^ 2 * √M := by
      dsimp only [A]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hroot a ha, hroot M hM]
    _ ≤ H ^ 2 * (2 * (d : ℝ)) * √b * C ^ 2 * √M := by gcongr
    _ = _ := by
      rw [show √b = √(4 * (d : ℝ)) * √(((1 : ℝ) / 3) ^ (m - n)) from
        Real.sqrt_mul (by positivity) _]
      dsimp only [H, C, M, S, B, V]
      ring

end Rigidity.Percolation
