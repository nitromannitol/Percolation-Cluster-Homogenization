import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonInterpolation
import PercolationClusterHomogenization.Proofs.Regularity.CenteredLatticeRemainder
import PercolationClusterHomogenization.Proofs.Regularity.IteratedLatticeBallEstimates
import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonHarmonicPoly
import PercolationClusterHomogenization.Proofs.Regularity.ClusterKIteration

/-!
# Harmonic excess decay for lattice Newton polynomials
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation

variable {d : ℕ}

private theorem centeredLatticeDifference_sub (a : Fin d →₀ ℕ)
    (f g : Vertex d → ℝ) (x : Vertex d) :
    centeredLatticeDifference a (f - g) x =
      centeredLatticeDifference a f x - centeredLatticeDifference a g x := by
  have h := centeredLatticeDifference_add a (f - g) g x
  rw [sub_add_cancel] at h
  linarith only [h]

private theorem mem_supBox_latticeDifferenceCenter {z y : Vertex d} {m n : ℕ}
    (hy : y ∈ supBox z m) {a : Fin d →₀ ℕ} (ha : a.sum (fun _ n => n) ≤ n) :
    latticeDifferenceCenter a y ∈ supBox z (m + n) := by
  rw [Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)] at ha
  simp only [supBox, Fintype.mem_piFinset, mem_Icc] at hy ⊢
  intro i
  have hai : a i ≤ n :=
    (single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)).trans ha
  obtain ⟨hlo, hhi⟩ := hy i
  simp only [latticeDifferenceCenter, Nat.cast_add]
  omega

/-- A harmonic lattice function is approximated by its harmonic Newton interpolant on an
interior subball, with error of order `(s / R) ^ (k + 1)` in the normalized norm. -/
theorem exists_latticeNewtonInterpolant_abs_sub_le [NeZero d] (k : ℕ) :
    ∃ A X C : ℝ, 0 < A ∧ 1 ≤ X ∧ 0 < C ∧
      ∀ (R s : ℝ) (f : Vertex d → ℝ), X ≤ R → 1 ≤ s → s ≤ R / (2 * A) →
        (∀ y : Vertex d, dist (latticeEuclideanEmbedding y)
          (latticeEuclideanEmbedding 0) < R → latticeLaplacian f y = 0) →
        (∀ y, latticeLaplacian (latticeNewtonInterpolant k f) y = 0) ∧
        ∀ x ∈ componentEuclideanBall (latticeComponent d) 0 s,
          |f x.val - latticeNewtonInterpolant k f x.val| ≤
            C * (s / R) ^ (k + 1) *
              componentBallL2 (latticeComponent d) 0 R (fun y => f y.val) := by
  let n := k + 1
  obtain ⟨A, X, hA, hX, hradius⟩ := exists_differenceRadius_le_ball (d := d) n
  obtain ⟨K, hK, hdiff⟩ := exists_iteratedFwd_le_componentBallL2 (d := d) hA n
  let C : ℝ := ((2 : ℝ) * d * ((n : ℝ) + 1)) ^ n * K
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨A, X, C, hA, hX, by dsimp [C]; positivity, ?_⟩
  intro R s f hR hs hA_s hf
  have hR0 : 0 < R := zero_lt_one.trans_le (hX.trans hR)
  obtain ⟨m, hm, hmn, hAR, hbox⟩ := hradius R hR
  have hmρ : m ≤ differenceRadius n (4 ^ d * (2 * m)) := by
    calc
      m ≤ 2 * m := by omega
      _ ≤ 4 ^ d * (2 * m) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := le_trans (Nat.le_add_right _ _) (add_le_differenceRadius _ _)
  have hkR : Real.sqrt d * (k : ℝ) < R := by
    have hkm : k ≤ m := by dsimp only [n] at hmn; omega
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hkm.trans hmρ))
      (Real.sqrt_nonneg _)).trans_lt hbox
  have hP := latticeLaplacian_latticeNewtonInterpolant_eq_zero k f
    (fun y hy => hf y ((dist_le_of_mem_supBox hy).trans_lt hkR))
  refine ⟨hP, fun x hx => ?_⟩
  let l := ⌊s⌋₊
  have hls : (l : ℝ) ≤ s := Nat.floor_le (by linarith)
  have hlsn : l + n + n ≤ m := by
    have hmhalf : 2 * s ≤ (m : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)] at hA_s
      apply le_of_mul_le_mul_left _ hA
      calc
        A * (2 * s) = s * (2 * A) := by ring
        _ ≤ R := hA_s
        _ ≤ A * m := hAR
    have h4n : (4 : ℝ) * n ≤ m := by exact_mod_cast hmn
    exact_mod_cast (show ((l + n + n : ℕ) : ℝ) ≤ m by push_cast; linarith)
  have hxl : x.val ∈ supBox (0 : Vertex d) l := by
    simp only [supBox, Fintype.mem_piFinset, mem_Icc, Pi.zero_apply, zero_sub, zero_add]
    intro i
    have hi := abs_sub_le_floor_of_mem_ball hx i
    simp only [Pi.zero_apply, sub_zero] at hi
    exact abs_le.mp hi
  let E := f - latticeNewtonInterpolant k f
  have hzero (a : Fin d →₀ ℕ) (ha : a.sum (fun _ t => t) < n) :
      centeredLatticeDifference a E 0 = 0 := by
    have hak : a.sum (fun _ t => t) ≤ k := by dsimp only [n] at ha; omega
    change centeredLatticeDifference a (f - latticeNewtonInterpolant k f) 0 = 0
    rw [centeredLatticeDifference_sub, centeredLatticeDifference_latticeNewtonInterpolant k f a hak,
      sub_self]
  let V := componentBallL2 (latticeComponent d) 0 R (fun y => f y.val)
  let M := K / R ^ n * V
  have hV : 0 ≤ V := componentBallL2_nonneg _ _ _ _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbound (a : Fin d →₀ ℕ) (ha : a.sum (fun _ t => t) = n)
      (y : Vertex d) (hy : y ∈ supBox 0 (l + n)) :
      |centeredLatticeDifference a E y| ≤ M := by
    have hak : k < a.sum (fun _ t => t) := by rw [ha]; exact Nat.lt_succ_self _
    change |centeredLatticeDifference a (f - latticeNewtonInterpolant k f) y| ≤ M
    rw [centeredLatticeDifference_sub,
      centeredLatticeDifference_latticeNewtonInterpolant_eq_zero k f a hak y, sub_zero]
    have hc := mem_supBox_latticeDifferenceCenter hy ha.le
    have hc' : latticeDifferenceCenter a y ∈ supBox 0 m := by
      rw [mem_supBox_iff_supDist_le] at hc ⊢
      omega
    exact hdiff (latticeDirectionList a) ((latticeDirectionList_length a).trans ha) f 0 m R
      hm (hX.trans hR) hAR hbox hf _ hc'
  have hres := abs_le_of_centeredLatticeDifference_zero_at E 0 hzero hM hbound hxl
  have hscale : ((l + n : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * s := by
    push_cast
    have hsn := le_mul_of_one_le_right (Nat.cast_nonneg n) hs
    linarith only [hls, hsn]
  have hpow : ((2 : ℝ) * d * (l + n : ℕ)) ^ n ≤
      ((2 : ℝ) * d * ((n : ℝ) + 1) * s) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc (2 * (d : ℝ))]
    exact mul_le_mul_of_nonneg_left hscale (by positivity)
  calc
    _ ≤ ((2 : ℝ) * d * (l + n : ℕ)) ^ n * M := hres
    _ ≤ ((2 : ℝ) * d * ((n : ℝ) + 1) * s) ^ n * M :=
      mul_le_mul_of_nonneg_right hpow hM
    _ = _ := by dsimp only [C, M, n, V]; rw [mul_pow, div_pow]; ring

/-- Lattice harmonic functions have normalized excess decay in every polynomial degree. -/
theorem exists_harmonicRegularity_latticeNewtonHarmonicPoly [NeZero d] (k : ℕ) :
    ∃ X C : ℝ, 1 ≤ X ∧ 0 < C ∧ ∀ R : ℝ,
      HarmonicRegularity (componentBallSeminorm (latticeComponent d) 0)
        (latticeHarmonicClass 0) (latticeNewtonHarmonicPoly d k) k X R C := by
  obtain ⟨A, X₀, C₀, hA, hX₀, hC₀, hinterp⟩ :=
    exists_latticeNewtonInterpolant_abs_sub_le (d := d) k
  let X := max X₀ (6 * Real.sqrt d)
  let K : ℝ := (5 * (6 * Real.sqrt d)) ^ d / 1
  let C : ℝ := max C₀ (Real.sqrt K * (2 * A) ^ ((d : ℝ) / 2) * (2 * A) ^ (k + 1))
  have hX : 1 ≤ X := hX₀.trans (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨X, C, hX, hC, fun R r hr v hv s hs hsr => ?_⟩
  have hs1 : 1 ≤ s := hX.trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hr0 : 0 < r := by linarith
  have hsr' : s ≤ r := by linarith
  have hratio : 0 ≤ (s / r) ^ (k + 1) := by positivity
  let N := componentBallSeminorm (latticeComponent d) 0
  let P := latticeNewtonHarmonicPoly d k
  change ballExcess N P s v ≤ C * (s / r) ^ (k + 1) * ballExcess N P r v
  rcases le_or_gt s (r / (2 * A)) with hsmall | hlarge
  · obtain ⟨F, hF, hharF⟩ := hv
    have hcoef : 0 ≤ C * (s / r) ^ (k + 1) := by positivity
    rw [show C * (s / r) ^ (k + 1) * ballExcess N P r v =
      ⨅ w : P, C * (s / r) ^ (k + 1) * N r (v - w) from Real.mul_iInf_of_nonneg hcoef _]
    apply le_ciInf
    intro w
    obtain ⟨c, hc, hharc⟩ := w.2
    let f := F - latticeNewtonSum k c
    have hf : ∀ y : Vertex d, dist (latticeEuclideanEmbedding y)
        (latticeEuclideanEmbedding 0) < r → latticeLaplacian f y = 0 := by
      intro y hy
      change latticeLaplacian (fun z => F z - latticeNewtonSum k c z) y = 0
      rw [latticeLaplacian_sub, hharF y hy, hharc y, sub_zero]
    have hrX : X₀ ≤ r := (le_max_left _ _).trans (hs.trans hsr')
    obtain ⟨hP, hpt⟩ := hinterp r s f hrX hs1 hsmall hf
    let p : latticeComponent d → ℝ := fun x => latticeNewtonInterpolant k f x.val
    have hp : p ∈ P := ⟨fun a => centeredLatticeDifference a f 0, fun _ => rfl, hP⟩
    have hf_restrict : (fun y : latticeComponent d => f y.val) = v - ↑w := by
      funext y
      simp only [f, Pi.sub_apply, hF y, hc y]
    have hptnorm : N s ((v - ↑w) - p) ≤ C₀ * (s / r) ^ (k + 1) * N r (v - ↑w) := by
      rw [show (v - ↑w) - p = fun x : latticeComponent d => f x.val - p x from
        congrArg (fun g : latticeComponent d → ℝ => g - p) hf_restrict.symm]
      rw [componentBallSeminorm_apply, componentBallSeminorm_apply, ← hf_restrict]
      exact componentBallL2_le_of_abs_le _ _ _
        (mul_nonneg (mul_nonneg hC₀.le hratio) (componentBallL2_nonneg _ _ _ _)) hpt
    calc
      ballExcess N P s v = ballExcess N P s (v - ↑w) := (ballExcess_sub_mem N P s v w.2).symm
      _ ≤ N s ((v - ↑w) - p) := ballExcess_le N P hp
      _ ≤ C₀ * (s / r) ^ (k + 1) * N r (v - ↑w) := hptnorm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hratio) (apply_nonneg _ _)
  · have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hvol : ClusterBallVolumeComparison (latticeComponent d) 0 X R K := by
      apply (clusterBallVolumeComparison_of_clusterCubeDensity (latticeComponent d) 0 R hd0
        one_pos (clusterCubeDensity_latticeComponent 0 (24 * Real.sqrt d) 1)).of_le
      simpa only [max_self, mul_one] using (le_max_right X₀ (6 * Real.sqrt d))
    have hmono := radiusMonotone_componentBallSeminorm (latticeComponent d) 0
      (zero_lt_one.trans_le hX) hK hvol
    have hA0 : 0 < 2 * A := by positivity
    rw [div_lt_iff₀ hA0] at hlarge
    have h1 : r / s ≤ 2 * A := by rw [div_le_iff₀ hs0]; linarith only [hlarge]
    have h2 : 1 ≤ (2 * A) ^ (k + 1) * (s / r) ^ (k + 1) := by
      rw [← mul_pow]
      apply one_le_pow₀
      rw [← mul_div_assoc, le_div_iff₀ hr0]
      linarith only [hlarge]
    have h3 := Real.rpow_le_rpow (by positivity : 0 ≤ r / s) h1 (by positivity : 0 ≤ (d : ℝ) / 2)
    have hD := ballExcess_nonneg N P r v
    calc
      _ ≤ Real.sqrt K * (r / s) ^ ((d : ℝ) / 2) * ballExcess N P r v :=
        ballExcess_le_of_radiusMonotone N P (Real.sqrt_nonneg _) hmono hs hsr' hr hs0 v
      _ ≤ Real.sqrt K * (2 * A) ^ ((d : ℝ) / 2) * ballExcess N P r v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)) hD
      _ ≤ (Real.sqrt K * (2 * A) ^ ((d : ℝ) / 2) * ballExcess N P r v) *
          ((2 * A) ^ (k + 1) * (s / r) ^ (k + 1)) :=
        le_mul_of_one_le_right (by positivity) h2
      _ = (Real.sqrt K * (2 * A) ^ ((d : ℝ) / 2) * (2 * A) ^ (k + 1)) *
          (s / r) ^ (k + 1) * ballExcess N P r v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hratio) hD

end Rigidity.Proofs.Regularity
