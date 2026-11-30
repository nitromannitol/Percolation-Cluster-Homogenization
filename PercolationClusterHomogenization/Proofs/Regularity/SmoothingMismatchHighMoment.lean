import PercolationClusterHomogenization.Proofs.Regularity.PartitionMomentCoarsening
import PercolationClusterHomogenization.Proofs.Regularity.FixedReachSobolev
import PercolationClusterHomogenization.Proofs.Dirichlet.MovingSlopeEnergySums

/-!
# Higher moments of the smoothed anchored mismatch

Partition-cell multiplicities and the contraction of moving averages transfer
an above-quadratic cluster moment to a moment of the anchored mismatch.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- The moment exponent for the smoothed anchored mismatch. -/
noncomputable def fixedMismatchExponent (d : ℕ) : ℝ := 2 + 1 / (2 * (d : ℝ))

/-- The Hölder exponent used for partition-anchor multiplicities. -/
noncomputable def fixedMismatchHolderExponent (d : ℕ) : ℝ := 4 * (d : ℝ) + 2

/-- Hölder's inequality for anchor values on a finite set whose anchors lie in a given set. -/
theorem sum_partitionAnchor_le_moment_of_image_subset (hP : PartitionEvent ω)
    (B C : Finset (Vertex d)) (hBC : B.image (partitionAnchor ω) ⊆ C)
    {q r : ℝ} (hqr : q.HolderConjugate r) (φ : Vertex d → ℝ) (hφ : ∀ z, 0 ≤ φ z) :
    ∑ y ∈ B, φ (partitionAnchor ω y) ≤
      (∑ y ∈ B, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1))) ^ (1 / q) *
      (∑ z ∈ C, φ z ^ r) ^ (1 / r) := by
  let Z := B.image (partitionAnchor ω)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg Z hqr
    (f := fun z => ((B.filter fun y => partitionAnchor ω y = z).card : ℝ)) (g := φ)
    (fun _ _ => Nat.cast_nonneg _) (fun z _ => hφ z)
  have hM := sum_partitionAnchor_fibre_rpow_le hP B hqr.lt.le
  have hF : ∑ z ∈ Z, φ z ^ r ≤ ∑ z ∈ C, φ z ^ r :=
    Finset.sum_le_sum_of_subset_of_nonneg hBC fun z _ _ => Real.rpow_nonneg (hφ z) _
  have hp : 0 ≤ 1 / q := by positivity [hqr.left_pos]
  have hr : 0 ≤ 1 / r := by positivity [hqr.right_pos]
  calc ∑ y ∈ B, φ (partitionAnchor ω y) =
        ∑ z ∈ Z, ((B.filter fun y => partitionAnchor ω y = z).card : ℝ) * φ z := by
          rw [Finset.sum_comp]
          simp only [nsmul_eq_mul]
          rfl
    _ ≤ _ := hH
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) hM hp)
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hφ _) _) hF hr)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (hφ _) _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) _)

/-- The chosen exponents are conjugate and require partition moment `4d² + d`. -/
theorem fixedMismatch_exponents (hd : 2 ≤ d) :
    1 ≤ fixedMismatchExponent d ∧ 0 < fixedSobolevExponent d ∧
    (fixedMismatchHolderExponent d).HolderConjugate
      (fixedSobolevExponent d / fixedMismatchExponent d) ∧
    (d : ℝ) * (fixedMismatchHolderExponent d - 1) = ((4 * d ^ 2 + d : ℕ) : ℝ) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hb : 1 ≤ fixedMismatchExponent d := by
    unfold fixedMismatchExponent
    have h : 0 ≤ (1 : ℝ) / (2 * d) := by positivity
    linarith
  have hs : 0 < fixedSobolevExponent d := by unfold fixedSobolevExponent; positivity
  have hq : 1 < fixedMismatchHolderExponent d := by unfold fixedMismatchHolderExponent; linarith
  refine ⟨hb, hs, ?_, ?_⟩
  · refine Real.holderConjugate_iff.2 ⟨hq, ?_⟩
    have hb0 : 0 < fixedMismatchExponent d := by linarith
    unfold fixedMismatchHolderExponent fixedSobolevExponent fixedMismatchExponent
    field_simp
    ring
  · unfold fixedMismatchHolderExponent
    push_cast
    ring

/-- A higher cluster moment and a fixed partition moment bound the smoothed anchored mismatch. -/
theorem sum_abs_sub_cubeAverage_partitionAnchor_rpow_le (hd : 2 ≤ d) (hP : PartitionEvent ω)
    (U : TriadicCube d) (hU : PartitionResolved ω U) (A B : Finset (Vertex d))
    (hA : A ⊆ crossingClusterVertices ω U) (hBU : B ⊆ U.toIntegerCube.vertices)
    {N : ℕ} (hN : 0 < N) (hB : ∀ x ∈ A, (cornerCube x N).vertices ⊆ B)
    (u : Vertex d → ℝ) {H P : ℝ} (hH : 0 ≤ H) (hP0 : 0 ≤ P)
    (hu : ∑ x ∈ crossingClusterVertices ω U, |u x| ^ fixedSobolevExponent d ≤
      U.latticeVolume * H ^ fixedSobolevExponent d)
    (hmom : ∑ y ∈ B, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (4 * d ^ 2 + d : ℕ) ≤
      U.latticeVolume * P) :
    ∑ x ∈ A, |u x - cubeAverage N (fun y => u (partitionAnchor ω y)) x| ^
        fixedMismatchExponent d ≤
      (2 : ℝ) ^ (fixedMismatchExponent d - 1) *
        (1 + P ^ (1 / fixedMismatchHolderExponent d)) * U.latticeVolume *
          H ^ fixedMismatchExponent d := by
  let b := fixedMismatchExponent d
  let s := fixedSobolevExponent d
  let q := fixedMismatchHolderExponent d
  let r := s / b
  let V := U.latticeVolume
  let C := crossingClusterVertices ω U
  obtain ⟨hb1, hs0, hqr, hexp⟩ := fixedMismatch_exponents hd
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hs0' : 0 < s := hs0
  have hq0 : 0 < q := hqr.left_pos
  have hr0 : 0 < r := hqr.right_pos
  have hV : 0 < V := by dsimp [V, TriadicCube.latticeVolume]; positivity
  have hcardC : (C.card : ℝ) ≤ V := by
    have hsub : C ⊆ U.toIntegerCube.vertices := Finset.filter_subset _ _
    have h := Finset.card_le_card hsub
    have h' : (C.card : ℝ) ≤ (U.toIntegerCube.vertices.card : ℝ) := by exact_mod_cast h
    simpa only [U.card_toIntegerCube_vertices] using h'
  have hcardA : (A.card : ℝ) ≤ V := by
    have h := Finset.card_le_card hA
    have h' : (A.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast h
    exact h'.trans hcardC
  have hbr : b * r = s := by dsimp [r]; field_simp
  have hinv : 1 / q + 1 / r = 1 := by
    rw [one_div, one_div]
    exact hqr.inv_add_inv_eq_one
  have heval (T : ℝ) (hT : 0 ≤ T) :
      (V * T) ^ (1 / q) * (V * H ^ s) ^ (1 / r) = V * T ^ (1 / q) * H ^ b := by
    rw [Real.mul_rpow hV.le hT, Real.mul_rpow hV.le (Real.rpow_nonneg hH _),
      ← Real.rpow_mul hH]
    have hsr : s * (1 / r) = b := by rw [← hbr]; field_simp
    rw [hsr]
    have hvol : V ^ (1 / q) * V ^ (1 / r) = V := by
      rw [← Real.rpow_add hV, hinv, Real.rpow_one]
    calc V ^ (1 / q) * T ^ (1 / q) * (V ^ (1 / r) * H ^ b)
        = (V ^ (1 / q) * V ^ (1 / r)) * T ^ (1 / q) * H ^ b := by ring
      _ = _ := by rw [hvol]
  have hbrpow (x : Vertex d) : (|u x| ^ b) ^ r = |u x| ^ s := by
    rw [← Real.rpow_mul (abs_nonneg _), hbr]
  have hAhu : ∑ x ∈ A, |u x| ^ s ≤ V * H ^ s :=
    (Finset.sum_le_sum_of_subset_of_nonneg hA fun x _ _ => Real.rpow_nonneg (abs_nonneg _) _).trans hu
  have hsmall : ∑ x ∈ A, |u x| ^ b ≤ V * H ^ b := by
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg A hqr (f := fun _ => (1 : ℝ))
      (g := fun x => |u x| ^ b) (fun _ _ => by norm_num)
      (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
    simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    change (∑ x ∈ A, |u x| ^ b) ≤ (A.card : ℝ) ^ (1 / q) *
      (∑ x ∈ A, (|u x| ^ b) ^ r) ^ (1 / r) at hh
    simp only [hbrpow] at hh
    have hh' := mul_le_mul
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hcardA (by positivity : 0 ≤ 1 / q))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) hAhu
        (by positivity : 0 ≤ 1 / r))
      (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _) _)
      (Real.rpow_nonneg hV.le _)
    have he := heval 1 (by norm_num)
    simp only [mul_one, Real.one_rpow] at he
    exact hh.trans (hh'.trans_eq he)
  have hanchor : B.image (partitionAnchor ω) ⊆ C := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact mem_crossingClusterVertices.2 (partitionAnchor_mem_crossingCluster_of_resolved
      (by omega) hP hU ((TriadicCube.mem_toIntegerCube_vertices _ _).1 (hBU hy)))
  have hmom' : ∑ y ∈ B, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1)) ≤
      V * P := by
    convert hmom using 1
    apply Finset.sum_congr rfl
    intro y hy
    rw [hexp, Real.rpow_natCast]
  have hanch : ∑ y ∈ B, |u (partitionAnchor ω y)| ^ b ≤ V * P ^ (1 / q) * H ^ b := by
    have hh := sum_partitionAnchor_le_moment_of_image_subset hP B C hanchor hqr
      (fun z => |u z| ^ b) (fun z => Real.rpow_nonneg (abs_nonneg _) _)
    change (∑ y ∈ B, |u (partitionAnchor ω y)| ^ b) ≤
      (∑ y ∈ B, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ ((d : ℝ) * (q - 1))) ^ (1 / q) *
      (∑ z ∈ C, (|u z| ^ b) ^ r) ^ (1 / r) at hh
    simp only [hbrpow] at hh
    have hh' := mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) hmom'
        (by positivity : 0 ≤ 1 / q))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hu
        (by positivity : 0 ≤ 1 / r))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
      (Real.rpow_nonneg (mul_nonneg hV.le hP0) _)
    exact hh.trans (hh'.trans_eq (heval P hP0))
  let f : Vertex d → ℝ := fun y => u (partitionAnchor ω y)
  have havg (x : Vertex d) : |cubeAverage N f x| ≤ cubeAverage N (fun y => |f y|) x := by
    unfold cubeAverage
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (N : ℝ) ^ d by positivity)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hsm : ∑ x ∈ A, |cubeAverage N f x| ^ b ≤ V * P ^ (1 / q) * H ^ b := by
    calc ∑ x ∈ A, |cubeAverage N f x| ^ b ≤
        ∑ x ∈ A, cubeAverage N (fun y => |f y|) x ^ b :=
          Finset.sum_le_sum fun x _ => Real.rpow_le_rpow (abs_nonneg _) (havg x) (by linarith)
      _ ≤ ∑ y ∈ B, |f y| ^ b := sum_cubeAverage_rpow_le A B hN _ (fun _ => abs_nonneg _) hb1 hB
      _ ≤ _ := hanch
  have hpoint (x : Vertex d) : |u x - cubeAverage N f x| ^ b ≤
      (2 : ℝ) ^ (b - 1) * (|u x| ^ b + |cubeAverage N f x| ^ b) := by
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by linarith)).trans
      (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hb1)
  calc ∑ x ∈ A, |u x - cubeAverage N f x| ^ b ≤
      ∑ x ∈ A, (2 : ℝ) ^ (b - 1) * (|u x| ^ b + |cubeAverage N f x| ^ b) :=
        Finset.sum_le_sum fun x _ => hpoint x
    _ = (2 : ℝ) ^ (b - 1) * ((∑ x ∈ A, |u x| ^ b) +
        ∑ x ∈ A, |cubeAverage N f x| ^ b) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 : ℝ) ^ (b - 1) * (V * H ^ b + V * P ^ (1 / q) * H ^ b) :=
        mul_le_mul_of_nonneg_left (add_le_add hsmall hsm) (by positivity)
    _ = _ := by ring

end Rigidity.Proofs.Regularity
