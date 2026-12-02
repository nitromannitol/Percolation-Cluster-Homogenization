import PercolationClusterHomogenization.Proofs.Regularity.FixedMomentCoarseningError

/-!
# The normalized coarsening error
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

private theorem scale_centered_moment (hd : 0 < d) {L M H s K B E : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hH : 0 ≤ H) (hs : 0 ≤ s) (hK : 0 ≤ K) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    let V := L ^ d
    let a := 1 + s / (d : ℝ) - s / 2
    (V * (L * M * H) ^ 2) ^ (1 / 2 : ℝ) *
      (K * (B * V) ^ a * (E * V * M ^ 2) ^ (s / 2)) ^ (1 / 2 : ℝ) =
        (K * B ^ a * E ^ (s / 2)) ^ (1 / 2 : ℝ) * V * (L * M) ^ (1 + s / 2) * H := by
  dsimp only
  let V := L ^ d
  let a := 1 + s / (d : ℝ) - s / 2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hV : 0 < V := pow_pos hL d
  have hsmall : (V * (L * M * H) ^ 2) ^ (1 / 2 : ℝ) = V ^ (1 / 2 : ℝ) * (L * M * H) := by
    rw [Real.mul_rpow hV.le (sq_nonneg _), ← Real.sqrt_eq_rpow ((L * M * H) ^ 2),
      Real.sqrt_sq (by positivity)]
  have hgrad : (E * V * M ^ 2) ^ (s / 2) =
      E ^ (s / 2) * V ^ (s / 2) * M ^ s := by
    rw [Real.mul_rpow (mul_nonneg hE hV.le) (sq_nonneg _),
      Real.mul_rpow hE hV.le, ← Real.rpow_natCast_mul hM]
    congr 1
    congr 1
    push_cast
    ring
  have hbig : (K * (B * V) ^ a * (E * V * M ^ 2) ^ (s / 2)) ^ (1 / 2 : ℝ) =
      (K * B ^ a * E ^ (s / 2)) ^ (1 / 2 : ℝ) *
        V ^ ((a + s / 2) / 2) * M ^ (s / 2) := by
    rw [hgrad, Real.mul_rpow hB hV.le]
    have he : K * (B ^ a * V ^ a) * (E ^ (s / 2) * V ^ (s / 2) * M ^ s) =
        ((K * B ^ a * E ^ (s / 2)) * (V ^ a * V ^ (s / 2))) * M ^ s := by ring
    rw [he, ← Real.rpow_add hV]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hV.le _),
      ← Real.rpow_mul hV.le, ← Real.rpow_mul hM, mul_one_div, mul_one_div]
  have hvolume : V ^ (1 / 2 : ℝ) * V ^ ((a + s / 2) / 2) = V * L ^ (s / 2) := by
    rw [← Real.rpow_add hV]
    have e : 1 / 2 + (a + s / 2) / 2 = 1 + (s / 2) / (d : ℝ) := by
      dsimp [a]
      ring
    rw [e, Real.rpow_add hV, Real.rpow_one]
    congr 1
    rw [show V = L ^ d from rfl, ← Real.rpow_natCast_mul hL.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hdR.ne']
  change (V * (L * M * H) ^ 2) ^ (1 / 2 : ℝ) *
    (K * (B * V) ^ a * (E * V * M ^ 2) ^ (s / 2)) ^ (1 / 2 : ℝ) = _
  rw [hsmall, hbig]
  calc _ = (K * B ^ a * E ^ (s / 2)) ^ (1 / 2 : ℝ) *
      (V ^ (1 / 2 : ℝ) * V ^ ((a + s / 2) / 2)) * (L * M) * M ^ (s / 2) * H := by ring
    _ = _ := by
      rw [hvolume]
      have e : (L * M) ^ (1 + s / 2) = (L * M) * (L * M) ^ (s / 2) := by
        rw [Real.rpow_add' (mul_nonneg hL.le hM) (by linarith only [hs]), Real.rpow_one]
      rw [e, Real.mul_rpow hL.le hM]
      change (K * B ^ a * E ^ (s / 2)) ^ (1 / 2 : ℝ) * (V * L ^ (s / 2)) *
        (L * M) * M ^ (s / 2) * H =
        (K * B ^ a * E ^ (s / 2)) ^ (1 / 2 : ℝ) * V *
          (L * M * (L ^ (s / 2) * M ^ (s / 2))) * H
      ring

/-- A squared (L^2) coarsening error with no growing cell-size factor. The
interpolation cost is a fractional power of the incoming error rate. -/
theorem exists_scaled_sum_sq_coarse_sub_const_le (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (C : OpenComponent ω)
      (u : C → ℝ) (w : Vertex d → ℝ) (i : ℕ) (hres : PartitionResolved ω ⟨i + 3, 0⟩)
      {A B A₂ E M H G : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ E → 0 ≤ M → 0 ≤ H →
      (∀ y ∈ triadicCubeFinset d (i + 2) 0,
        |w (partitionAnchor ω y) - w y| ≤ G * (3 : ℝ) ^ (partitionCube ω y).scale) →
      let U : TriadicCube d := ⟨i + 3, 0⟩
      let S := crossingClusterVertices ω U
      let f := fun z => Rigidity.Section3.extend C u z - w z
      let L := (3 : ℝ) ^ (i + 3)
      let V := L ^ d
      (∑ z ∈ S, ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hres).reachScale z) ^
          rhReachExp d) ≤ B * V →
      (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (4 * d * d)) ≤ A * V →
      (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2) ≤ A₂ * V →
      (∑ z ∈ S, f z ^ 2) ≤ V * (L * M * H) ^ 2 →
      (∑ z ∈ S, gradNormIn (openGraph ω) S f z ^ 2) ≤ E * V * M ^ 2 →
      ∃ b : ℝ, let s := fixedSobolevExponent d
        let q : ℝ := 4 * d + 1
        let r : ℝ := (2 + s) / 4
        (∑ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCoarse C u y - (w y + b)) ^ 2) / V ≤
          2 * A ^ (1 / q) * (K * B ^ (1 + s / (d : ℝ) - s / 2) * E ^ (s / 2)) ^ (1 / (2 * r)) *
              (L * M) ^ 2 * H ^ (1 / r) + 2 * G ^ 2 * A₂ := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨K, hK, hco⟩ := exists_sum_sq_coarse_sub_const_le_fixed_moments hd
  refine ⟨K, hK, fun ω hP C u w i hres A B A₂ E M H G hA hB hE hM hH hpoint => ?_⟩
  dsimp only
  intro hReach hpart hpart₂ hf hgrad
  let U : TriadicCube d := ⟨i + 3, 0⟩
  let S := crossingClusterVertices ω U
  let f := fun z => Rigidity.Section3.extend C u z - w z
  let L := (3 : ℝ) ^ (i + 3)
  let V := L ^ d
  let s := fixedSobolevExponent d
  let q : ℝ := 4 * d + 1
  let r : ℝ := (2 + s) / 4
  let a := 1 + s / (d : ℝ) - s / 2
  let F := K * B ^ a * E ^ (s / 2)
  let P := F ^ (1 / 2 : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hV : 0 < V := pow_pos hL d
  have hBV : 0 ≤ B * V := mul_nonneg hB hV.le
  have hs : 0 ≤ s := by dsimp [s, fixedSobolevExponent]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hP' : 0 ≤ P := Real.rpow_nonneg hF _
  have hqInv : 0 ≤ 1 / q := by positivity
  have hrInv : 0 ≤ 1 / r := by positivity
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨b, hb⟩ := hco ω hP C u w i hres hBV hReach hpoint
  refine ⟨b, ?_⟩
  dsimp only at hb ⊢
  have hab : 1 / q + 1 / r = 1 := by
    dsimp [q, r, s, fixedSobolevExponent]
    field_simp; ring
  have hsExp : (1 + s / 2) * (1 / r) = 2 := by
    rw [mul_one_div, div_eq_iff hr.ne']
    dsimp [r]
    ring
  have hhalfExp : (1 / 2 : ℝ) * (1 / r) = 1 / (2 * r) := by
    rw [div_mul_div_comm, one_mul]
  let W : ℝ := ∑ y ∈ triadicCubeFinset d (i + 2) 0,
    ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (4 * d * d)
  let F₀ := ∑ z ∈ S, f z ^ 2
  let E₀ := ∑ z ∈ S, gradNormIn (openGraph ω) S f z ^ 2
  let J := F₀ ^ (1 / 2 : ℝ) * (K * (B * V) ^ a * E₀ ^ (s / 2)) ^ (1 / 2 : ℝ)
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hF₀ : 0 ≤ F₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hG' := Real.rpow_le_rpow hE₀ hgrad (show 0 ≤ s / 2 by positivity)
  have hj : J ≤ P * V * (L * M) ^ (1 + s / 2) * H := by
    refine (mul_le_mul (Real.rpow_le_rpow hF₀ hf hhalf)
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hG' (by positivity)) hhalf)
      (by positivity) (by positivity)).trans_eq ?_
    exact scale_centered_moment hd0 hL hM hH hs hK hB hE
  have hpow : (A * V) ^ (1 / q) * (P * V * (L * M) ^ (1 + s / 2) * H) ^ (1 / r) =
      A ^ (1 / q) * F ^ (1 / (2 * r)) * (L * M) ^ 2 * H ^ (1 / r) * V := by
    rw [Real.mul_rpow hA hV.le, Real.mul_rpow (by positivity) hH,
      Real.mul_rpow (mul_nonneg hP' hV.le) (by positivity), Real.mul_rpow hP' hV.le]
    rw [show P = F ^ (1 / 2 : ℝ) from rfl, ← Real.rpow_mul hF, hhalfExp,
      ← Real.rpow_mul (mul_nonneg hL.le hM), hsExp, Real.rpow_two]
    calc _ = A ^ (1 / q) * F ^ (1 / (2 * r)) * (L * M) ^ 2 * H ^ (1 / r) *
        (V ^ (1 / q) * V ^ (1 / r)) := by ring
      _ = _ := by rw [← Real.rpow_add hV, hab, Real.rpow_one]
  have hres' := mul_le_mul (Real.rpow_le_rpow hW0 hpart hqInv) (Real.rpow_le_rpow hJ0 hj hrInv)
    (by positivity) (by positivity)
  rw [hpow] at hres'
  rw [div_le_iff₀ hV]
  refine hb.trans ?_
  have hA₂ := mul_le_mul_of_nonneg_left hpart₂ (show 0 ≤ 2 * G ^ 2 by positivity)
  have hres₀ := mul_le_mul_of_nonneg_left hres' (show (0 : ℝ) ≤ 2 by norm_num)
  change 2 * W ^ (1 / q) * J ^ (1 / r) +
      2 * G ^ 2 * (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2) ≤
      (2 * A ^ (1 / q) * F ^ (1 / (2 * r)) * (L * M) ^ 2 * H ^ (1 / r) + 2 * G ^ 2 * A₂) * V
  nlinarith only [hres₀, hA₂]

end Rigidity.Proofs.Regularity
