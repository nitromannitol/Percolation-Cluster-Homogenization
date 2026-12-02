import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuCoarsenedGradient

/-!
# Discrepancy of the coarsened gradients on the trim

The lattice gradient uses the edges of the induced nearest-neighbor
graph on the trimmed cube. The weight in the energy-to-gradient
estimate is the partition size power average of order `2(d - 1)`.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {U : TriadicCube d} {n : ℕ}

private theorem div_le_mul_sqrt_of_sq_le {V X A M E : ℝ}
    (hV : 0 < V) (hX : 0 ≤ X) (hA : 0 ≤ A) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (h : X ^ 2 ≤ A ^ 2 * M * E) :
    X / V ≤ A * √(M / V) * √(E / V) := by
  apply (sq_le_sq₀ (div_nonneg hX hV.le) (by positivity)).1
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM hV.le),
    Real.sq_sqrt (div_nonneg hE hV.le)]
  calc
    _ ≤ A ^ 2 * M * E / V ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

private theorem div_innerCube_card_le (hn : n < U.scale) {X : ℝ} (hX : 0 ≤ X) :
    X / ((innerCube U n).vertices.card : ℝ) ≤ (3 : ℝ) ^ d * (X / U.latticeVolume) := by
  have hvol := latticeVolume_le_innerCube_card_mul hn
  have hD : 0 < ((innerCube U n).vertices.card : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
      (U.latticeVolume_pos.trans_le hvol)
  apply (div_le_iff₀ hD).2
  calc
    X = (X / U.latticeVolume) * U.latticeVolume :=
      (div_mul_cancel₀ _ U.latticeVolume_pos.ne').symm
    _ ≤ (X / U.latticeVolume) * ((3 : ℝ) ^ d * ((innerCube U n).vertices.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hvol (div_nonneg hX U.latticeVolume_pos.le)
    _ = _ := by ring

/-- Mean norm on the trimmed cube of the difference of the two coarsened
lattice gradients. -/
noncomputable def cubeMuLocalGradientDiscrepancy (ω : Configuration d) (U : TriadicCube d)
    (n : ℕ) (q : Fin d → ℝ) : ℝ :=
  let D := (innerCube U n).vertices
  (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D
    (cubeCoarsen ω U (cubeMuMinimizer ω U q) -
      localCubeCoarsen ω U n (localCubeMuMinimizer ω U n q)) x) / D.card

/-- On agreement of the cells, the gradient discrepancy is controlled by
the energy discrepancy and the global partition power average. -/
theorem cubeMuLocalGradientDiscrepancy_le_of_agreement (hd : 0 < d)
    (hP : PartitionEvent ω) (hn : n < U.scale)
    (hsmall : ∀ x ∈ U.vertices, (partitionCube ω x).scale < n)
    (hagree : ∀ x ∈ U.boundaryInterior n,
      localCappedPartitionCube ω U.vertices n x = partitionCube ω x) (q : Fin d → ℝ) :
    cubeMuLocalGradientDiscrepancy ω U n q ≤ (3 : ℝ) ^ d * coarseGradConstant d *
      √(partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) / U.latticeVolume) *
        √(cubeMuLocalEnergyDiscrepancy ω U n q) := by
  let D := (innerCube U n).vertices
  let S := U.toIntegerCube.vertices
  let u := cubeMuMinimizer ω U q
  let v := localCubeMuMinimizer ω U n q
  have hC := localCrossingClusterVertices_eq_crossingClusterVertices hd hP hn hsmall hagree
  let e := u - cast (congrArg FiniteClusterFun hC) v
  let G := nearestNeighborGraph d
  let M := partitionSizeSum ω S (2 * (d - 1))
  let F := cubeCoarsen ω U u - localCubeCoarsen ω U n v
  have hres : PartitionResolved ω U := fun x hx => (hsmall x hx).le.trans hn.le
  have hF (x : Vertex d) (hx : x ∈ D) : F x = cubeCoarsen ω U e x := by
    have hxI := (mem_innerCube_vertices_iff_mem_boundaryInterior hn x).1 hx
    dsimp only [F]
    rw [Pi.sub_apply, localCubeCoarsen_eq_cubeCoarsen_cast hC v (hagree x hxI)]
    simp only [cubeCoarsen, e, map_sub, Pi.sub_apply]
  have heq : (∑ x ∈ D, gradNormIn G D F x) =
      ∑ x ∈ D, gradNormIn G D (cubeCoarsen ω U e) x :=
    Finset.sum_congr rfl fun x hx => gradNormIn_congrOn G D hF hx
  have hX : 0 ≤ ∑ x ∈ D, gradNormIn G D F x :=
    Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hY : 0 ≤ ∑ x ∈ S, gradNormIn G S (cubeCoarsen ω U e) x :=
    Finset.sum_nonneg fun x _ => gradNormIn_nonneg _ _ _ _
  have hYbound := div_le_mul_sqrt_of_sq_le U.latticeVolume_pos hY (coarseGradConstant_nonneg d)
    (partitionSizeSum_nonneg (ω := ω) S _) (cubeForm_self_nonneg e)
    (sq_sum_gradNormIn_cubeCoarsen_le hd hP hres e)
  change (∑ x ∈ D, gradNormIn G D F x) / (D.card : ℝ) ≤ _
  rw [cubeMuLocalEnergyDiscrepancy, dif_pos hC]
  calc
    _ ≤ (3 : ℝ) ^ d * ((∑ x ∈ D, gradNormIn G D F x) / U.latticeVolume) :=
      div_innerCube_card_le hn hX
    _ ≤ (3 : ℝ) ^ d * ((∑ x ∈ S, gradNormIn G S (cubeCoarsen ω U e) x) / U.latticeVolume) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sum_gradNormIn_le_of_subset G (innerCube_subset hn) _) U.latticeVolume_pos.le) (by positivity)
    _ ≤ (3 : ℝ) ^ d *
        (coarseGradConstant d * √(M / U.latticeVolume) *
          √(cubeForm ω U e e / U.latticeVolume)) :=
      mul_le_mul_of_nonneg_left hYbound (by positivity)
    _ = _ := by
      dsimp only [M, S, e, u, v]
      ring

private theorem div_le_partitionMajorant_of_sq_le {V X C M E R H : ℝ}
    (hV : 0 < V) (hX : 0 ≤ X) (hC : 0 ≤ C) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSq : X ^ 2 ≤ C ^ 2 * M * E) (hEner : E / V ≤ R ^ 2 * H ^ 2 * C ^ 2 * (M / V)) :
    X / V ≤ R * H * C ^ 2 * (M / V) := by
  have hMV := div_nonneg hM hV.le
  calc
    _ ≤ C * √(M / V) * √(E / V) := div_le_mul_sqrt_of_sq_le hV hX hC hM hE hSq
    _ ≤ C * √(M / V) * √(R ^ 2 * H ^ 2 * C ^ 2 * (M / V)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEner) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg H)) (sq_nonneg C)),
        Real.sqrt_mul (mul_nonneg (sq_nonneg R) (sq_nonneg H)), Real.sqrt_mul (sq_nonneg R),
        Real.sqrt_sq hR, Real.sqrt_sq hH, Real.sqrt_sq hC]
      calc
        _ = R * H * C ^ 2 * (√(M / V)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hMV]

private theorem gradNormIn_zero_fun (G : SimpleGraph (Vertex d)) (D : Finset (Vertex d))
    (x : Vertex d) : gradNormIn G D 0 x = 0 := by
  simp [gradNormIn]

/-- The separate coarsened gradients bound the discrepancy regardless of
cell agreement, through the partition size power average of order
`2(d - 1)`. -/
theorem cubeMuLocalGradientDiscrepancy_le_partitionSizeSum (hd : 0 < d)
    (hP : PartitionEvent ω) (hn : n < U.scale) (q : Fin d → ℝ) :
    cubeMuLocalGradientDiscrepancy ω U n q ≤
      4 * (3 : ℝ) ^ d * √(d : ℝ) * √(2 * (d : ℝ)) * coarseGradConstant d ^ 2 *
        (∑ i, |q i|) *
        (partitionSizeSum ω U.toIntegerCube.vertices (2 * (d - 1)) / U.latticeVolume) := by
  let D := (innerCube U n).vertices
  let S := U.toIntegerCube.vertices
  let G := nearestNeighborGraph d
  let u := cubeMuMinimizer ω U q
  let v := localCubeMuMinimizer ω U n q
  let f := cubeCoarsen ω U u
  let g := localCubeCoarsen ω U n v
  let V := U.latticeVolume
  let M := partitionSizeSum ω S (2 * (d - 1))
  let H := ∑ i, |q i|
  let K := coarseGradConstant d
  let R := √(2 * (d : ℝ))
  let P := R * H * K ^ 2 * (M / V)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => abs_nonneg (q i)
  have hK : 0 ≤ K := coarseGradConstant_nonneg d
  have hM : 0 ≤ M := partitionSizeSum_nonneg _ _
  have hP0 : 0 ≤ P := by dsimp only [P]; positivity [U.latticeVolume_pos]
  have hf : (∑ x ∈ S, gradNormIn G S f x) / V ≤ P := by
    by_cases hu : PartitionResolved ω U
    · have hEner := cubeForm_cubeMuMinimizer_div_le_partitionSizeSum (U := U) hd hP q
      have hEner' : cubeForm ω U u u / V ≤ R ^ 2 * H ^ 2 * K ^ 2 * (M / V) := by
        rw [hR2]
        exact hEner
      exact div_le_partitionMajorant_of_sq_le U.latticeVolume_pos
        (Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _) hK hM
        (cubeForm_self_nonneg u) hR hH (sq_sum_gradNormIn_cubeCoarsen_le hd hP hu u) hEner'
    · have hf0 : f = 0 := by
        funext x
        simp [f, u, cubeCoarsen, cubeMuMinimizer, hu]
      rw [hf0]
      simpa only [gradNormIn_zero_fun, Finset.sum_const_zero, zero_div] using hP0
  have hg : (∑ x ∈ D, gradNormIn G D g x) / V ≤ P := by
    by_cases hv : ω ∈ localCappedStrictEvent U n
    · have hEner := finiteClusterForm_localCubeMuMinimizer_div_le hd hn hP q
      have hEner' : finiteClusterForm ω (localCrossingClusterVertices ω U n) v v / V ≤
          R ^ 2 * H ^ 2 * K ^ 2 * (M / V) := by
        rw [hR2]
        exact hEner
      exact div_le_partitionMajorant_of_sq_le U.latticeVolume_pos
        (Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _) hK hM
        (finiteClusterForm_self_nonneg v) hR hH (sq_sum_gradNormIn_localCubeCoarsen_le hd hn hP hv v)
        hEner'
    · have hg0 : g = 0 := by
        funext x
        simp [g, v, localCubeCoarsen, localCubeMuMinimizer, hv]
      rw [hg0]
      simpa only [gradNormIn_zero_fun, Finset.sum_const_zero, zero_div] using hP0
  have htrim : (∑ x ∈ D, gradNormIn G D f x) / V ≤ P :=
    (div_le_div_of_nonneg_right (sum_gradNormIn_le_of_subset G (innerCube_subset hn) f)
      U.latticeVolume_pos.le).trans hf
  have htri : (∑ x ∈ D, gradNormIn G D (f - g) x) ≤
      2 * √(d : ℝ) * ((∑ x ∈ D, gradNormIn G D f x) + ∑ x ∈ D, gradNormIn G D g x) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => gradNormIn_lattice_sub_le D f g x
  have hX : 0 ≤ ∑ x ∈ D, gradNormIn G D (f - g) x :=
    Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _
  change (∑ x ∈ D, gradNormIn G D (f - g) x) / (D.card : ℝ) ≤ _
  calc
    _ ≤ (3 : ℝ) ^ d * ((∑ x ∈ D, gradNormIn G D (f - g) x) / V) :=
      div_innerCube_card_le hn hX
    _ ≤ (3 : ℝ) ^ d * ((2 * √(d : ℝ) * ((∑ x ∈ D, gradNormIn G D f x) +
        ∑ x ∈ D, gradNormIn G D g x)) / V) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri U.latticeVolume_pos.le) (by positivity)
    _ = (3 : ℝ) ^ d * (2 * √(d : ℝ)) *
        ((∑ x ∈ D, gradNormIn G D f x) / V + (∑ x ∈ D, gradNormIn G D g x) / V) := by ring
    _ ≤ (3 : ℝ) ^ d * (2 * √(d : ℝ)) * (P + P) :=
      mul_le_mul_of_nonneg_left (add_le_add htrim hg) (by positivity)
    _ = _ := by
      dsimp only [P, R, H, K, M, V, S]
      ring

end Rigidity.Percolation
