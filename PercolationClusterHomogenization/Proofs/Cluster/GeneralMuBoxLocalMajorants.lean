import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxLocalOptimizer
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuBoxTrimmedGradient
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuPairingSupport
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuSubadditiveMoments

/-!
# Majorants for the local optimizer on a translated cube

Global partition-size moments control the energy and the coarsened gradient
of the local optimizer on a cap-scale translated cube.
-/

namespace Rigidity.Percolation

open LatticeProb LatticeProb.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d} {m n : ℕ}

/-- The squared coarsened-gradient sum on the trim is bounded by the global
partition moment times the energy of a local-cluster function. -/
theorem boxLocal_sq_sum_coarsenedGradient_le (hd : 0 < d) (hn : n < m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (hP : PartitionEvent ω)
    (hA : ω ∈ boxLocalCappedStrictEvent (translatedCube m z) n)
    (u : FiniteClusterFun (boxLocalCrossingClusterVertices ω (translatedCube m z) n)) :
    (∑ x ∈ ((translatedCube m z).triadicTrim n).vertices,
      gradNormIn (nearestNeighborGraph d) ((translatedCube m z).triadicTrim n).vertices
        (boxLocalCoarsen ω (translatedCube m z) n u) x) ^ 2 ≤
      coarseGradConstant d ^ 2 *
        partitionSizeSum ω (translatedCube m z).vertices (2 * (d - 1)) *
        finiteClusterForm ω (boxLocalCrossingClusterVertices ω (translatedCube m z) n) u u := by
  let B := translatedCube m z
  let T := boxTrimmedLocalCluster ω B n
  let S := boxLocalCrossingClusterVertices ω B n
  let D := (B.triadicTrim n).vertices
  let k := 2 * (d - 1)
  let f (x : Vertex d) := finiteClusterEval S x u
  let a (x : Vertex d) := ((3 : ℝ) ^ (localCappedPartitionCube ω ↑B.vertices n x).scale) ^ (d - 1)
  let g := gradNormIn (openGraph ω) T f
  have hsize : 2 * 3 ^ n ≤ B.size := (two_mul_three_pow_lt_translatedCube_size hn z).le
  have hcell : ∀ x ∈ D, (localCappedPartitionCube ω ↑B.vertices n x).vertices ⊆ ↑D :=
    fun _ hx => boxLocalCappedPartitionCube_vertices_subset_triadicTrim hn hz hx
  have hsets : T ⊆ S := boxTrimmedLocalCluster_subset_boxLocalCrossingClusterVertices hsize hA
  have hTB : T ⊆ B.vertices := (Finset.filter_subset _ _).trans (B.triadicTrim_vertices_subset n hsize)
  have hE : (∑ x ∈ T, g x ^ 2) ≤ finiteClusterForm ω S u u := by
    rw [← sum_gradNormIn_sq_eq_finiteClusterForm]
    calc _ ≤ ∑ x ∈ T, gradNormIn (openGraph ω) S f x ^ 2 :=
          Finset.sum_le_sum fun x _ => gradNormIn_sq_le_of_subset _ hsets f x
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsets fun _ _ _ => sq_nonneg _
  have hM : (∑ x ∈ T, a x ^ 2) ≤ partitionSizeSum ω B.vertices k := by
    calc _ ≤ ∑ x ∈ T, TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x ^ k := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [stoppingSize_goodCubes_eq hP]
          dsimp only [a, k]
          rw [← pow_mul, mul_comm (d - 1) 2]
          exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
            (localCappedPartitionCube_scale_le_partitionCube hd hP ↑B.vertices n x)) _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTB fun x _ _ =>
        pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _
  have hM₀ : 0 ≤ partitionSizeSum ω B.vertices k :=
    Finset.sum_nonneg fun x _ => pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _
  have hnorm := boxTrimmedLocal_sq_sum_coarseGradient_le hd hsize hA hcell f
  have ha2 (x : Vertex d) : a x ^ 2 =
      ((3 : ℝ) ^ (localCappedPartitionCube ω ↑B.vertices n x).scale) ^ (2 * (d - 1)) := by
    dsimp only [a]
    rw [← pow_mul, mul_comm (d - 1) 2]
  simp only [← ha2] at hnorm
  change (∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D (boxLocalCoarsen ω B n u) x) ^ 2 ≤
    coarseGradConstant d ^ 2 * (∑ x ∈ T, a x ^ 2) * ∑ x ∈ T, g x ^ 2 at hnorm
  refine hnorm.trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul hM hE (Finset.sum_nonneg fun x _ => sq_nonneg (g x)) hM₀)
      (sq_nonneg (coarseGradConstant d))

/-- The energy of the translated local optimizer is controlled by the global
partition-size moment, with the zero convention off the strict cap event. -/
theorem finiteClusterForm_translatedCubeLocalMuMinimizer_le (hd : 0 < d) (hn : n < m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    finiteClusterForm ω (boxLocalCrossingClusterVertices ω (translatedCube m z) n)
        (translatedCubeLocalMuMinimizer ω z hd hn hz q)
        (translatedCubeLocalMuMinimizer ω z hd hn hz q) ≤
      2 * (d : ℝ) * (∑ i, |q i|) ^ 2 * coarseGradConstant d ^ 2 *
        partitionSizeSum ω (translatedCube m z).vertices (2 * (d - 1)) := by
  let B := translatedCube m z
  let v := translatedCubeLocalMuMinimizer ω z hd hn hz q
  let S := boxLocalCrossingClusterVertices ω B n
  let D := (B.triadicTrim n).vertices
  let E := finiteClusterForm ω S v v
  let M := partitionSizeSum ω B.vertices (2 * (d - 1))
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ =>
    pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _
  change E ≤ 2 * (d : ℝ) * H ^ 2 * C ^ 2 * M
  by_cases hA : ω ∈ boxLocalCappedStrictEvent B n
  · obtain ⟨hv, heq⟩ := translatedCubeLocalMuMinimizer_spec hd hn hz hA q
    have hℓ : E = latticeEdgePairing D (fun _ => q) (boxLocalCoarsen ω B n v) :=
      (heq _ hv).trans (boxLocalMuPairing_apply q v)
    have hE : 0 ≤ E := finiteClusterForm_self_nonneg v
    have hpair := abs_latticeEdgePairing_le_sum_gradNormIn_of_support (S := D) (T := D)
      (fun _ hx => hx) (fun _ => q) (H := H) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun _ i => abs_le_sum_abs q i) (fun x hx hnot => (hnot hx).elim) (boxLocalCoarsen ω B n v)
    rw [← hℓ, abs_of_nonneg hE] at hpair
    have hs := (sq_le_sq₀ hE (hE.trans hpair)).2 hpair
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
    have hnorm := boxLocal_sq_sum_coarsenedGradient_le hd hn hz hP hA v
    have hbound : E ^ 2 ≤ ((2 * (d : ℝ)) * H ^ 2 * C ^ 2 * M) * E := by
      refine hs.trans ?_
      calc _ ≤ (H ^ 2 * (2 * (d : ℝ))) * (C ^ 2 * M * E) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = _ := by ring
    rcases hE.eq_or_lt with he | he
    · rw [← he]
      positivity
    · rw [sq] at hbound
      exact (mul_le_mul_iff_left₀ he).1 hbound
  · have hv : v = 0 := by dsimp [v]; rw [translatedCubeLocalMuMinimizer, dif_neg hA]
    have hzero : E = 0 := by dsimp only [E]; rw [hv, map_zero]
    rw [hzero]
    positivity

/-- The absolute coarsened-gradient sum of the translated local optimizer is
controlled by the same global partition-size moment. -/
theorem sum_gradNormIn_translatedCubeLocalMuMinimizer_le (hd : 0 < d) (hn : n < m)
    {z : Vertex d} (hz : ∀ i, (3 : ℤ) ^ n ∣ z i) (hP : PartitionEvent ω) (q : Fin d → ℝ) :
    (∑ x ∈ ((translatedCube m z).triadicTrim n).vertices,
      gradNormIn (nearestNeighborGraph d) ((translatedCube m z).triadicTrim n).vertices
        (boxLocalCoarsen ω (translatedCube m z) n (translatedCubeLocalMuMinimizer ω z hd hn hz q)) x) ≤
      √(2 * (d : ℝ)) * (∑ i, |q i|) * coarseGradConstant d ^ 2 *
        partitionSizeSum ω (translatedCube m z).vertices (2 * (d - 1)) := by
  let B := translatedCube m z
  let v := translatedCubeLocalMuMinimizer ω z hd hn hz q
  let D := (B.triadicTrim n).vertices
  let E := finiteClusterForm ω (boxLocalCrossingClusterVertices ω B n) v v
  let M := partitionSizeSum ω B.vertices (2 * (d - 1))
  let H := ∑ i, |q i|
  let C := coarseGradConstant d
  let G := ∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D (boxLocalCoarsen ω B n v) x
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ =>
    pow_nonneg (TriadicCube.stoppingSize_nonneg _ x) _
  have hC : 0 ≤ C := coarseGradConstant_nonneg d
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => gradNormIn_nonneg _ _ _ _
  have henergy : E ≤ 2 * (d : ℝ) * H ^ 2 * C ^ 2 * M :=
    finiteClusterForm_translatedCubeLocalMuMinimizer_le hd hn hz hP q
  by_cases hA : ω ∈ boxLocalCappedStrictEvent B n
  · have hnorm : G ^ 2 ≤ C ^ 2 * M * E := boxLocal_sq_sum_coarsenedGradient_le hd hn hz hP hA v
    let R : ℝ := √(2 * (d : ℝ)) * H * C ^ 2 * M
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hsq : G ^ 2 ≤ R ^ 2 := by
      calc G ^ 2 ≤ C ^ 2 * M * E := hnorm
        _ ≤ C ^ 2 * M * (2 * (d : ℝ) * H ^ 2 * C ^ 2 * M) :=
          mul_le_mul_of_nonneg_left henergy (by positivity)
        _ = R ^ 2 := by
          dsimp [R]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
    exact (sq_le_sq₀ hG hR).1 hsq
  · have hv : v = 0 := by dsimp [v]; rw [translatedCubeLocalMuMinimizer, dif_neg hA]
    have hzero : G = 0 := by
      dsimp only [G]
      rw [hv]
      simp [boxLocalCoarsen, gradNormIn, finiteClusterEval]
    change G ≤ √(2 * (d : ℝ)) * H * C ^ 2 * M
    rw [hzero]
    positivity

end Rigidity.Percolation
