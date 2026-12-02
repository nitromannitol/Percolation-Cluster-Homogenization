import PercolationClusterHomogenization.Proofs.Cluster.SobolevMeanZero
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralInterpolation
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The finite boundary datum in Lemma 6.4 (iv)

The lattice Poincaré inequality controls the mean-zero coarsened datum.
The open-cluster coarsening bound controls the correction on the boundary.
A moment of the partition sizes bounds both weighted gradient sums.
-/

open Finset LatticeProb LatticeProb.Percolation
open Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open scoped Classical NNReal

namespace Rigidity.Continuum

noncomputable section

variable {d : ℕ} {ω : Configuration d}

private theorem abs_add_rpow_le (a b : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    |a + b| ^ s ≤ (2 : ℝ) ^ (s - 1) * (|a| ^ s + |b| ^ s) := by
  let a' : ℝ≥0 := ⟨|a|, abs_nonneg a⟩
  let b' : ℝ≥0 := ⟨|b|, abs_nonneg b⟩
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow a' b' hs
  calc |a + b| ^ s ≤ (|a| + |b|) ^ s :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)
    _ ≤ (2 : ℝ) ^ (s - 1) * (|a| ^ s + |b| ^ s) := by exact_mod_cast h

/-- The lattice datum is controlled by the mean-zero coarsening and its correction on the
cluster vertices of the boundary. The same estimate holds for correction on a subset of the
cluster. -/
theorem sum_abs_boundaryInterpolation_rpow_le (hd : 0 < d) (hP : PartitionEvent ω)
    {U : TriadicCube d} (hU : PartitionResolved ω U) {B : Finset (Vertex d)}
    (hB : B ⊆ crossingClusterVertices ω U) (u : Vertex d → ℝ)
    (hmean : ∑ x ∈ U.toIntegerCube.vertices, u (partitionAnchor ω x) = 0)
    {s : ℝ} (hs : 1 ≤ s) :
    ∑ x ∈ U.toIntegerCube.vertices,
      |boundaryInterpolation (partitionCoarseData hd hP U hU) B u x| ^ s ≤
      (2 : ℝ) ^ (s - 1) *
        ((d : ℝ) ^ (s - 1) * (d * √2 ^ s) * (U.toIntegerCube.size : ℝ) ^ s *
          (∑ x ∈ U.toIntegerCube.vertices,
            gradNormIn (nearestNeighborGraph d) U.toIntegerCube.vertices
              (fun y => u (partitionAnchor ω y)) x ^ s) +
          ∑ x ∈ crossingClusterVertices ω U, |u x - u (partitionAnchor ω x)| ^ s) := by
  let D := U.toIntegerCube.vertices
  let g : Vertex d → ℝ := fun x => u (partitionAnchor ω x)
  let e : Vertex d → ℝ := fun x => if x ∈ B then u x - g x else 0
  have hsize : 0 < U.toIntegerCube.size := by
    change 0 < (3 : ℕ) ^ U.scale
    positivity
  have hPoincare := U.toIntegerCube.sum_abs_sub_mean_rpow_le hsize g hs
  have hmean' : ∑ x ∈ D, g x = 0 := hmean
  rw [show (∑ x ∈ D, g x) / (D.card : ℝ) = 0 by rw [hmean', zero_div]] at hPoincare
  simp only [sub_zero] at hPoincare
  have he : ∀ x, boundaryInterpolation (partitionCoarseData hd hP U hU) B u x = g x + e x := by
    intro x
    by_cases hx : x ∈ B
    · rw [boundaryInterpolation_of_mem _ u hx]
      simp only [e, if_pos hx]
      ring
    · rw [boundaryInterpolation_of_not_mem _ u hx]
      simp only [e, if_neg hx, add_zero]
      rfl
  have herr : ∑ x ∈ D, |e x| ^ s ≤ ∑ x ∈ crossingClusterVertices ω U, |u x - g x| ^ s := by
    calc ∑ x ∈ D, |e x| ^ s = ∑ x ∈ D.filter (· ∈ B), |u x - g x| ^ s := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ B
          · simp only [e, if_pos hx]
          · simp only [e, if_neg hx, abs_zero, Real.zero_rpow (show s ≠ 0 by linarith)]
      _ ≤ ∑ x ∈ crossingClusterVertices ω U, |u x - g x| ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => hB (Finset.mem_filter.mp hx).2)
            (fun _ _ _ => by positivity)
  simp only [he]
  calc ∑ x ∈ D, |g x + e x| ^ s ≤
      ∑ x ∈ D, (2 : ℝ) ^ (s - 1) * (|g x| ^ s + |e x| ^ s) :=
        Finset.sum_le_sum fun x _ => abs_add_rpow_le (g x) (e x) hs
    _ = (2 : ℝ) ^ (s - 1) * ((∑ x ∈ D, |g x| ^ s) + ∑ x ∈ D, |e x| ^ s) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hPoincare herr) (by positivity)

/-- A partition moment of order at least `sd p / (p-s) + d` bounds the normalized
`s`-moment of the lattice boundary datum. The normalization is the number of lattice points. -/
theorem sum_abs_boundaryInterpolation_rpow_div_le_of_partitionMoment (hd : 0 < d)
    (hP : PartitionEvent ω) {U : TriadicCube d} (hU : PartitionResolved ω U)
    {B : Finset (Vertex d)} (hB : B ⊆ crossingClusterVertices ω U) (u : Vertex d → ℝ)
    (hmean : ∑ x ∈ U.toIntegerCube.vertices, u (partitionAnchor ω x) = 0)
    {s p τ H : ℝ} (hs : 1 ≤ s) (hsp : s < p) (hH : 1 ≤ H)
    (hτ : s * d * (p / (p - s)) + d ≤ τ)
    (hmoment : (∑ x ∈ U.toIntegerCube.vertices,
      ((3 : ℝ) ^ (partitionCube ω x).scale) ^ τ) / U.toIntegerCube.vertices.card ≤ H) :
    (∑ x ∈ U.toIntegerCube.vertices,
      |boundaryInterpolation (partitionCoarseData hd hP U hU) B u x| ^ s) /
      U.toIntegerCube.vertices.card ≤
      (2 : ℝ) ^ (s - 1) *
        ((d : ℝ) ^ (s - 1) * (d * √2 ^ s) * cubeConstThree d ^ s + cubeConstTwo d ^ s) *
        ((7 : ℝ) ^ d * H) * (U.toIntegerCube.size : ℝ) ^ s *
        ((∑ z ∈ crossingClusterVertices ω U,
          gradNormIn (openGraph ω) (crossingClusterVertices ω U) u z ^ p) /
          U.toIntegerCube.vertices.card) ^ (s / p) := by
  let D := U.toIntegerCube.vertices
  let C := crossingClusterVertices ω U
  let P := partitionCoarseData hd hP U hU
  let R (z : Vertex d) := (3 : ℝ) ^ P.reachScale z
  let L : ℝ := U.toIntegerCube.size
  let N : ℝ := D.card
  let G (z : Vertex d) := gradNormIn (openGraph ω) C u z
  let M := ((∑ z ∈ C, G z ^ p) / N) ^ (s / p)
  let A := (d : ℝ) ^ (s - 1) * (d * √2 ^ s)
  let K := (7 : ℝ) ^ d * H
  let S := ∑ z ∈ C, R z ^ (s * d) * G z ^ s
  have hg (z : Vertex d) : 0 ≤ G z := gradNormIn_nonneg _ _ _ _
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := hs0.trans hsp
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (((3 : ℕ) ^ U.scale : ℕ) : ℝ)
    exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (n := U.scale))
  have hN : 0 < N := by
    dsimp only [N, D]
    rw [U.card_toIntegerCube_vertices]
    unfold TriadicCube.latticeVolume
    positivity
  have hK : 1 ≤ K := by
    change 1 ≤ (7 : ℝ) ^ d * H
    calc
      1 ≤ (7 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      _ ≤ (7 : ℝ) ^ d * H := le_mul_of_one_le_right (by positivity) hH
  have hR (z : Vertex d) : 1 ≤ R z := one_le_pow₀ (by norm_num)
  have hmomentR : (∑ z ∈ C, R z ^ (s * d * (p / (p - s)))) / N ≤ K := by
    apply (div_le_div_of_nonneg_right
      (sum_three_pow_reachScale_partition_rpow_le hd hP hU (s * d * (p / (p - s))))
      hN.le).trans
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hN.le).trans hmoment
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hτ
  have hS : S / N ≤ K * M := by
    have hw := sum_mul_rpow_div_le C (fun z => R z ^ (s * d)) G
      (fun z _ => Real.rpow_nonneg ((hR z).trans' (by norm_num)) _) hs0 hsp hN
    have hpow (z : Vertex d) :
        (R z ^ (s * d)) ^ (p / (p - s)) = R z ^ (s * d * (p / (p - s))) :=
      (Real.rpow_mul ((zero_le_one : (0 : ℝ) ≤ 1).trans (hR z)) _ _).symm
    simp_rw [abs_of_nonneg (hg _), hpow] at hw
    have hM : 0 ≤ M := Real.rpow_nonneg
      (div_nonneg (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hg z) _) hN.le) _
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ hM)
    have hmomentR0 : 0 ≤ (∑ z ∈ C, R z ^ (s * d * (p / (p - s)))) / N :=
      div_nonneg (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (by dsimp [R]; positivity) _) hN.le
    refine (Real.rpow_le_rpow hmomentR0 hmomentR ?_).trans (Real.rpow_le_self_of_one_le hK ?_)
    · exact sub_nonneg.mpr (div_le_one₀ hp0 |>.2 hsp.le)
    · exact sub_le_self _ (div_nonneg hs0.le hp0.le)
  have hW : ∀ z ∈ C, ((3 : ℝ) ^ (partitionCube ω z).scale) ^ (s * d - 1) ≤ R z ^ (s * d) := by
    intro z hz
    have hpart : (partitionCube ω z).scale ≤ P.reachScale z :=
      P.scale_le_reachScale_self hz
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (sub_le_self _ zero_le_one)).trans
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hpart) (by positivity))
  have hgrad := partition_sum_gradNormIn_coarseAnchor_rpow_le hd hP hU u hs
  have hgrad' : ∑ x ∈ D, gradNormIn (nearestNeighborGraph d) D (fun x => u (partitionAnchor ω x)) x ^ s
      ≤ cubeConstThree d ^ s * S :=
    hgrad.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hW z hz) (Real.rpow_nonneg (hg z) _))
      (Real.rpow_nonneg (cubeConstThree_nonneg d) _))
  have herr : ∑ z ∈ C, |u z - u (partitionAnchor ω z)| ^ s ≤ cubeConstTwo d ^ s * S :=
    partition_sum_abs_sub_coarseAnchor_rpow_le hd hP hU u hs
  have hdatum := sum_abs_boundaryInterpolation_rpow_le hd hP hU hB u hmean hs
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hLs : 0 ≤ L ^ s := Real.rpow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hL) _
  have hA3 : 0 ≤ A * cubeConstThree d ^ s :=
    mul_nonneg hA (Real.rpow_nonneg (cubeConstThree_nonneg d) _)
  have hc2 : 0 ≤ cubeConstTwo d ^ s := Real.rpow_nonneg (cubeConstTwo_nonneg d) _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.rpow_nonneg (by dsimp [R]; positivity) _) (Real.rpow_nonneg (hg z) _)
  have herr' : cubeConstTwo d ^ s * S ≤ cubeConstTwo d ^ s * (L ^ s * S) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hS0 (Real.one_le_rpow hL hs0.le)) hc2
  have h2 : 0 ≤ (2 : ℝ) ^ (s - 1) := by positivity
  change (∑ x ∈ D, |boundaryInterpolation P B u x| ^ s) / N ≤
    (2 : ℝ) ^ (s - 1) * (A * cubeConstThree d ^ s + cubeConstTwo d ^ s) * K * L ^ s * M
  calc
    _ ≤ ((2 : ℝ) ^ (s - 1) * (A * L ^ s * (cubeConstThree d ^ s * S) +
        cubeConstTwo d ^ s * (L ^ s * S))) / N := by
      refine div_le_div_of_nonneg_right (hdatum.trans ?_) hN.le
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hgrad' (mul_nonneg hA hLs)) (herr.trans herr')) h2
    _ = (2 : ℝ) ^ (s - 1) * (A * cubeConstThree d ^ s + cubeConstTwo d ^ s) *
        L ^ s * (S / N) := by ring
    _ ≤ (2 : ℝ) ^ (s - 1) * (A * cubeConstThree d ^ s + cubeConstTwo d ^ s) *
        L ^ s * (K * M) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg h2 (add_nonneg hA3 hc2)) hLs)
    _ = _ := by ring

/-- One sufficiently high partition moment gives a common (L^s) bound on the lattice datum
for every (2leq sleq (p+2)/2). The constant is chosen before the cube, configuration and
datum. -/
theorem exists_normalized_boundaryInterpolation_rpow_le_of_partitionMoment
    (hd : 0 < d) {p H : ℝ} (hp : 2 < p) (hH : 1 ≤ H) :
    let q := (p + 2) / 2
    let τ := q * d * (p / (p - q)) + d
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (ω : Configuration d) (hP : PartitionEvent ω) (U : TriadicCube d)
        (hU : PartitionResolved ω U) {B : Finset (Vertex d)}
        (_hB : B ⊆ crossingClusterVertices ω U) (u : Vertex d → ℝ)
        (_hmean : ∑ x ∈ U.toIntegerCube.vertices, u (partitionAnchor ω x) = 0)
        (_hmoment : (∑ x ∈ U.toIntegerCube.vertices,
          ((3 : ℝ) ^ (partitionCube ω x).scale) ^ τ) / U.toIntegerCube.vertices.card ≤ H)
        {s : ℝ}, 2 ≤ s → s ≤ q →
        ((∑ x ∈ U.toIntegerCube.vertices,
          |boundaryInterpolation (partitionCoarseData hd hP U hU) B u x| ^ s) /
          U.toIntegerCube.vertices.card) ^ (1 / s) ≤
        K * (U.toIntegerCube.size : ℝ) *
          ((∑ z ∈ crossingClusterVertices ω U,
            gradNormIn (openGraph ω) (crossingClusterVertices ω U) u z ^ p) /
            U.toIntegerCube.vertices.card) ^ (1 / p) := by
  dsimp only
  let q := (p + 2) / 2
  let A (s : ℝ) := (d : ℝ) ^ (s - 1) * (d * √2 ^ s)
  let T := max 1 (cubeConstThree d)
  let E := max 1 (cubeConstTwo d)
  let F := (2 : ℝ) ^ (q - 1) * (A q * T ^ q + E ^ q) * ((7 : ℝ) ^ d * H)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hT : 1 ≤ T := le_max_left _ _
  have hE : 1 ≤ E := le_max_left _ _
  have hF : 0 ≤ F := by dsimp only [F, A]; positivity
  let K := 1 + F
  have hK : 1 ≤ K := le_add_of_nonneg_right hF
  refine ⟨K, hK, ?_⟩
  intro ω hP U hU B hB u hmean hmoment s hs hsq
  have hq : q < p := by dsimp [q]; linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsp : s < p := hsq.trans_lt hq
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ : s * d * (p / (p - s)) + d ≤ q * d * (p / (p - q)) + d := by
    refine add_le_add (mul_le_mul
      (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_left hp0.le (sub_pos.mpr hq) (sub_le_sub_left hsq p))
      (div_nonneg hp0.le (sub_nonneg.mpr hsp.le)) (by positivity)) le_rfl
  have hmain := sum_abs_boundaryInterpolation_rpow_div_le_of_partitionMoment
    hd hP hU hB u hmean hs1 hsp hH hτ hmoment
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (sub_le_sub_right hsq 1)
  have hA : A s ≤ A q := by
    have hroot : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by positivity) (by positivity)]; norm_num
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hd1 (sub_le_sub_right hsq 1))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hroot hsq) (Nat.cast_nonneg _))
      (by positivity) (by positivity)
  have hT' : cubeConstThree d ^ s ≤ T ^ q :=
    (Real.rpow_le_rpow (cubeConstThree_nonneg d) (le_max_right _ _) hs0.le).trans
      (Real.rpow_le_rpow_of_exponent_le hT hsq)
  have hE' : cubeConstTwo d ^ s ≤ E ^ q :=
    (Real.rpow_le_rpow (cubeConstTwo_nonneg d) (le_max_right _ _) hs0.le).trans
      (Real.rpow_le_rpow_of_exponent_le hE hsq)
  have hcoef : (2 : ℝ) ^ (s - 1) *
      (A s * cubeConstThree d ^ s + cubeConstTwo d ^ s) * ((7 : ℝ) ^ d * H) ≤ K ^ s := by
    have hA0 (a : ℝ) : 0 ≤ A a := by dsimp [A]; positivity
    have hleft0 : 0 ≤ A s * cubeConstThree d ^ s + cubeConstTwo d ^ s := add_nonneg
      (mul_nonneg (hA0 _) (Real.rpow_nonneg (cubeConstThree_nonneg d) _))
      (Real.rpow_nonneg (cubeConstTwo_nonneg d) _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul h2
      (add_le_add (mul_le_mul hA hT' (Real.rpow_nonneg (cubeConstThree_nonneg d) _) (hA0 _)) hE')
      hleft0 (by positivity)) (by positivity)).trans ?_
    change F ≤ K ^ s
    exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans
      (Real.self_le_rpow_of_one_le hK hs1)
  let L : ℝ := U.toIntegerCube.size
  let Z : ℝ := (∑ z ∈ crossingClusterVertices ω U,
    gradNormIn (openGraph ω) (crossingClusterVertices ω U) u z ^ p) /
    U.toIntegerCube.vertices.card
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := div_nonneg
    (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (gradNormIn_nonneg _ _ _ _) _) (Nat.cast_nonneg _)
  have hbound := hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL _)) (Real.rpow_nonneg hZ _))
  have hleft : 0 ≤ (∑ x ∈ U.toIntegerCube.vertices,
      |boundaryInterpolation (partitionCoarseData hd hP U hU) B u x| ^ s) /
      (U.toIntegerCube.vertices.card : ℝ) := by positivity
  have h := Real.rpow_le_rpow hleft hbound (by positivity : 0 ≤ 1 / s)
  change _ ≤ (K ^ s * L ^ s * Z ^ (s / p)) ^ (1 / s) at h
  refine h.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hZ _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hL _),
    ← Real.rpow_mul (zero_le_one.trans hK), ← Real.rpow_mul hL, ← Real.rpow_mul hZ,
    mul_one_div_cancel hs0.ne', Real.rpow_one, Real.rpow_one,
    show s / p * (1 / s) = 1 / p by field_simp [hs0.ne', hp0.ne']]

end

end Rigidity.Continuum
