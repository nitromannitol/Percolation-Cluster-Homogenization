import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDist

/-!
# Partition moment bounds for coarsening

Hölder's inequality and the sizes of partition cells control the multiplicities of their anchors
on a triadic cube, including cells which intersect that cube only partially.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The fibre of an anchor has at most the volume of its partition cell. -/
theorem card_partitionAnchor_fibre_le (hP : PartitionEvent ω) (A : Finset (Vertex d))
    (z : Vertex d) :
    (((A.filter fun y => partitionAnchor ω y = z).card : ℕ) : ℝ) ≤
      ((3 : ℝ) ^ (partitionCube ω z).scale) ^ d := by
  have hle : (A.filter fun y => partitionAnchor ω y = z) ⊆
      (partitionCube ω z).toIntegerCube.vertices := by
    intro y hy
    obtain ⟨_, hyz⟩ := Finset.mem_filter.1 hy
    have hzQ : z ∈ (partitionCube ω y).vertices := by
      rw [← hyz]
      exact partitionAnchor_mem hP y
    rw [TriadicCube.mem_toIntegerCube_vertices, partitionCube_eq_of_mem hP hzQ]
    exact mem_partitionCube hP y
  have hc := Finset.card_le_card hle
  rw [IntegerCube.card_vertices_eq] at hc
  have hc' : (((A.filter fun y => partitionAnchor ω y = z).card : ℕ) : ℝ) ≤
      (((partitionCube ω z).toIntegerCube.size ^ d : ℕ) : ℝ) := by exact_mod_cast hc
  have h2 : (((partitionCube ω z).toIntegerCube.size ^ d : ℕ) : ℝ) =
      ((3 : ℝ) ^ (partitionCube ω z).scale) ^ d := by
    change (((3 ^ (partitionCube ω z).scale : ℕ) ^ d : ℕ) : ℝ) = _
    push_cast; rfl
  rwa [h2] at hc'

/-- The sum of anchor-fibre multiplicities to power `q` is bounded by the corresponding
partition-size moment, even when cells are cut by the cube. -/
theorem sum_partitionAnchor_fibre_rpow_le (hP : PartitionEvent ω) (A : Finset (Vertex d))
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ z ∈ A.image (partitionAnchor ω),
      (((A.filter fun y => partitionAnchor ω y = z).card : ℕ) : ℝ) ^ q ≤
    ∑ y ∈ A, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1)) := by
  have hcell (y : Vertex d) : partitionCube ω (partitionAnchor ω y) = partitionCube ω y :=
    partitionCube_eq_of_mem hP (partitionAnchor_mem hP y)
  have hbound : ∀ z ∈ A.image (partitionAnchor ω),
      (((A.filter fun y => partitionAnchor ω y = z).card : ℕ) : ℝ) ^ q ≤
      ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) *
        ((3 : ℝ) ^ (partitionCube ω z).scale) ^ ((d : ℝ) * (q - 1)) := by
    intro z hz
    have hm : (0 : ℝ) ≤ ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) := by positivity
    have hmpos : (0 : ℝ) < ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) := by
      obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 hz
      exact_mod_cast Finset.card_pos.mpr ⟨y, Finset.mem_filter.2 ⟨hy, hyz⟩⟩
    have hq0 : 0 ≤ q - 1 := by linarith
    have hpow := Real.rpow_le_rpow hm (card_partitionAnchor_fibre_le hP A z) hq0
    calc _ = ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) *
          (((A.filter fun y => partitionAnchor ω y = z).card : ℝ) ^ (q - 1)) := by
            conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add hmpos, Real.rpow_one]
      _ ≤ ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) *
          (((3 : ℝ) ^ (partitionCube ω z).scale) ^ d) ^ (q - 1) :=
            mul_le_mul_of_nonneg_left hpow hm
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  calc ∑ z ∈ A.image (partitionAnchor ω),
        (((A.filter fun y => partitionAnchor ω y = z).card : ℕ) : ℝ) ^ q ≤
      ∑ z ∈ A.image (partitionAnchor ω),
        ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) *
          ((3 : ℝ) ^ (partitionCube ω z).scale) ^ ((d : ℝ) * (q - 1)) :=
        Finset.sum_le_sum hbound
    _ = ∑ y ∈ A, ((3 : ℝ) ^ (partitionCube ω (partitionAnchor ω y)).scale) ^
        ((d : ℝ) * (q - 1)) := by
        let f : Vertex d → ℝ := fun z => ((3 : ℝ) ^ (partitionCube ω z).scale) ^
          ((d : ℝ) * (q - 1))
        change _ = ∑ y ∈ A, f (partitionAnchor ω y)
        rw [Finset.sum_comp]
        simp only [nsmul_eq_mul]
        rfl
    _ = _ := by simp only [hcell]

/-- Hölder's inequality for the values at the anchors in a resolved cube. -/
theorem sum_partitionAnchor_le_moment (hd : 0 < d) (hP : PartitionEvent ω) {i : ℕ}
    (hres : PartitionResolved ω ⟨i + 3, 0⟩) {q r : ℝ} (hqr : q.HolderConjugate r)
    (φ : Vertex d → ℝ) (hφ : ∀ z, 0 ≤ φ z) :
    ∑ y ∈ triadicCubeFinset d (i + 2) 0, φ (partitionAnchor ω y) ≤
      (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1))) ^ (1 / q) *
      (∑ z ∈ crossingClusterVertices ω ⟨i + 3, 0⟩, φ z ^ r) ^ (1 / r) := by
  let A := triadicCubeFinset d (i + 2) 0
  let Z := crossingClusterVertices ω ⟨i + 3, 0⟩
  let B := A.image (partitionAnchor ω)
  have hsub : B ⊆ Z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have hyU : y ∈ (⟨i + 3, 0⟩ : TriadicCube d).vertices :=
      mem_cubeFinset_iff_vertices.1 (mem_cubeFinset_mono (by omega) hy)
    exact mem_crossingClusterVertices.2
      (partitionAnchor_mem_crossingCluster_of_resolved hd hP hres hyU)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg B hqr
    (f := fun z => ((A.filter fun y => partitionAnchor ω y = z).card : ℝ)) (g := φ)
    (fun _ _ => Nat.cast_nonneg _) (fun z _ => hφ z)
  have hM := sum_partitionAnchor_fibre_rpow_le hP A hqr.lt.le
  have hF : ∑ z ∈ B, φ z ^ r ≤ ∑ z ∈ Z, φ z ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => Real.rpow_nonneg (hφ z) _
  have hp : 0 ≤ 1 / q := by positivity [hqr.left_pos]
  have hr : 0 ≤ 1 / r := by positivity [hqr.right_pos]
  calc ∑ y ∈ A, φ (partitionAnchor ω y) =
        ∑ z ∈ B, ((A.filter fun y => partitionAnchor ω y = z).card : ℝ) * φ z := by
          rw [Finset.sum_comp]
          simp only [nsmul_eq_mul]
          rfl
    _ ≤ _ := hH
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) hM hp)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hφ _) _) hF hr)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hφ _) _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) _)

/-- A squared coarsening error bound using partition moments. The pointwise hypothesis controls
variation of the comparison function between a vertex and the anchor of its cell. -/
theorem sum_sq_coarse_sub_le_partition_moment (hd : 0 < d) (hP : PartitionEvent ω) {i : ℕ}
    (hres : PartitionResolved ω ⟨i + 3, 0⟩) {q r : ℝ} (hqr : q.HolderConjugate r)
    (C : OpenComponent ω) (u : C → ℝ) (w : Vertex d → ℝ) {G : ℝ}
    (hw : ∀ y ∈ triadicCubeFinset d (i + 2) 0,
      |w (partitionAnchor ω y) - w y| ≤ G * (3 : ℝ) ^ (partitionCube ω y).scale) :
    ∑ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCoarse C u y - w y) ^ 2 ≤
      2 * ((∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1))) ^ (1 / q) *
        (∑ z ∈ crossingClusterVertices ω ⟨i + 3, 0⟩,
          ((Rigidity.Section3.extend C u z - w z) ^ 2) ^ r) ^ (1 / r)) +
      2 * G ^ 2 * ∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2 := by
  have hpoint : ∀ y ∈ triadicCubeFinset d (i + 2) 0,
      (partitionCoarse C u y - w y) ^ 2 ≤
        2 * (Rigidity.Section3.extend C u (partitionAnchor ω y) - w (partitionAnchor ω y)) ^ 2 +
        2 * G ^ 2 * ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2 := by
    intro y hy
    have hb := hw y hy
    have hb2 : (w (partitionAnchor ω y) - w y) ^ 2 ≤
        G ^ 2 * ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs, mul_pow] at h
      exact h
    have e : partitionCoarse C u y - w y =
        (Rigidity.Section3.extend C u (partitionAnchor ω y) - w (partitionAnchor ω y)) +
          (w (partitionAnchor ω y) - w y) := by
      unfold partitionCoarse
      ring
    rw [e]
    nlinarith [sq_nonneg ((Rigidity.Section3.extend C u (partitionAnchor ω y) -
      w (partitionAnchor ω y)) - (w (partitionAnchor ω y) - w y))]
  have hm := sum_partitionAnchor_le_moment hd hP hres hqr
    (fun z => (Rigidity.Section3.extend C u z - w z) ^ 2) (fun _ => sq_nonneg _)
  calc ∑ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCoarse C u y - w y) ^ 2 ≤
      ∑ y ∈ triadicCubeFinset d (i + 2) 0,
        (2 * (Rigidity.Section3.extend C u (partitionAnchor ω y) - w (partitionAnchor ω y)) ^ 2 +
          2 * G ^ 2 * ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2) := Finset.sum_le_sum hpoint
    _ = 2 * (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        (Rigidity.Section3.extend C u (partitionAnchor ω y) - w (partitionAnchor ω y)) ^ 2) +
        2 * G ^ 2 * ∑ y ∈ triadicCubeFinset d (i + 2) 0,
          ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by gcongr


end Rigidity.Proofs.Regularity
