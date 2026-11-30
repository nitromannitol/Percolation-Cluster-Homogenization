import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHProb
import PercolationClusterHomogenization.Proofs.Cluster.GeneralBoundN

/-!
# Reach moments on mesoscopic cubes

Concentration of a higher reach moment controls the dimension-squared moment
on every mesoscopic subcube above a random scale with a dimension-only exponent.
-/

namespace Rigidity.Proofs.Cluster.GeneralDim

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped BigOperators Classical ENNReal

variable {d : ℕ}

private theorem reach_pow_le (x : ℝ≥0∞) : x ^ (d * d) ≤ 1 + x ^ (2 * d * (d + 2)) := by
  by_cases h : x ≤ 1
  · exact (pow_le_one₀ (by positivity) h).trans (le_add_of_nonneg_right (by positivity))
  · have hx : 1 ≤ x := le_of_not_ge h
    have he : d * d ≤ 2 * d * (d + 2) := by nlinarith
    exact (pow_le_pow_right₀ hx he).trans (le_add_of_nonneg_left (by positivity))

private theorem reach_sum_le_of_enl (CG : ℝ) (hCG : 0 ≤ CG)
    (T : TriadicCube d) (ω : Configuration d)
    (h : ∑ z ∈ enl 1 T.scale T.center, partitionReach ω z ^ (2 * d * (d + 2)) ≤
      ENNReal.ofReal CG * 3 ^ ((T.scale + 1) * d)) :
    ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ (d * d) ≤
      ENNReal.ofReal ((3 ^ d * (1 + CG)) * T.latticeVolume) := by
  have hsub : T.toIntegerCube.vertices ⊆ enl 1 T.scale T.center := by
    intro z hz
    apply cube_subset_enl 1 T.scale T.center
    rw [triadicCube_eq_idx_center' T] at hz
    exact mem_triadicCube_idx_iff.1 ((TriadicCube.mem_toIntegerCube_vertices _ _).1 hz)
  calc
    ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ (d * d) ≤
        ∑ z ∈ enl 1 T.scale T.center, (1 + partitionReach ω z ^ (2 * d * (d + 2))) :=
      (Finset.sum_le_sum fun z _ => reach_pow_le (partitionReach ω z)).trans
        (Finset.sum_le_sum_of_subset hsub)
    _ = (enl 1 T.scale T.center).card +
        ∑ z ∈ enl 1 T.scale T.center, partitionReach ω z ^ (2 * d * (d + 2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (enl 1 T.scale T.center).card + ENNReal.ofReal CG * 3 ^ ((T.scale + 1) * d) :=
      add_le_add_right h _
    _ = ENNReal.ofReal ((3 ^ d * (1 + CG)) * T.latticeVolume) := by
      rw [← ENNReal.ofReal_natCast, card_enl, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) hCG]
      simp only [ENNReal.ofReal_one]
      simp only [TriadicCube.latticeVolume]
      rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ T.scale)]
      simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
      rw [← pow_mul, ← pow_mul, show (T.scale + 1) * d = d + T.scale * d by ring, pow_add]
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ d)]
      simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
      ring

/-- A dimension-only stretched-exponential scale controlling the reach moment on all
mesoscopic subcubes of an origin cube. -/
theorem exists_mesoscopic_reach_moment_scale [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ ∃ N : Configuration d → ℝ,
      Measurable N ∧ (∀ ω, 0 ≤ N ω) ∧ IsOsBond d p N (rhConcExp d / 8) θ ∧
      ∀ᵐ ω ∂(latticeBondLaw d p), ∀ m : ℕ, N ω ≤ (3 : ℝ) ^ m →
        ∀ T ∈ (originCube d m).subcubesAt ((m + 7) / 8),
          ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ (d * d) ≤
            ENNReal.ofReal (K * T.latticeVolume) := by
  obtain ⟨CG, hCG, Cb, b, hCb, hb, htail⟩ := exists_measure_sum_reach_enl_gt_le hd hpc
  set μ := latticeBondLaw d p
  let nf : ℕ → ℕ := fun m => (m + 7) / 8
  have hnf (m : ℕ) : nf m ≤ m ∧ m ≤ 8 * nf m := by dsimp [nf]; omega
  have hs : 0 < rhConcExp d / 8 := by have := rhConcExp_pos d; positivity
  obtain ⟨K₁, hK₁, hbound⟩ := exists_three_pow_mul_exp_rpow_le (d := d) hb hs
  let bad : ℕ → Set (Configuration d) := fun m =>
    ⋃ T ∈ (originCube d m).subcubesAt (nf m),
      {ω | ENNReal.ofReal CG * 3 ^ ((T.scale + 1) * d) <
        ∑ z ∈ enl 1 T.scale T.center, partitionReach ω z ^ (2 * d * (d + 2))}
  have hbad (m : ℕ) : μ (bad m) ≤ ENNReal.ofReal (Cb * K₁) *
      ENNReal.ofReal (Real.exp (-(b / 2) * ((3 : ℝ) ^ m) ^ (rhConcExp d / 8))) := by
    have hnm : nf m ≤ (originCube d m).scale := (hnf m).1
    have hLn : (m : ℝ) ≤ 8 * (nf m : ℝ) := by exact_mod_cast (hnf m).2
    have hX : ((3 : ℝ) ^ m) ^ (rhConcExp d / 8) ≤
        ((3 : ℝ) ^ nf m) ^ rhConcExp d := by
      rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (3 : ℝ) (nf m), ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hmul := mul_le_mul_of_nonneg_right hLn (rhConcExp_pos d).le
      nlinarith
    have hcard : (((originCube d m).subcubesAt (nf m)).card : ℝ) ≤ ((3 : ℝ) ^ m) ^ d := by
      have h := card_subcubesAt_mul_general (originCube d m) hnm
      change (((originCube d m).subcubesAt (nf m)).card : ℝ) *
        ((3 : ℝ) ^ nf m) ^ d = ((3 : ℝ) ^ m) ^ d at h
      have h1 : (1 : ℝ) ≤ ((3 : ℝ) ^ nf m) ^ d := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have h0 : (0 : ℝ) ≤ ((originCube d m).subcubesAt (nf m)).card := Nat.cast_nonneg _
      nlinarith
    have he : Real.exp (-b * ((3 : ℝ) ^ nf m) ^ rhConcExp d) ≤
        Real.exp (-b * ((3 : ℝ) ^ m) ^ (rhConcExp d / 8)) := by
      apply Real.exp_le_exp.2
      have hmul := mul_le_mul_of_nonneg_left hX hb.le
      linarith
    calc μ (bad m) ≤ ∑ T ∈ (originCube d m).subcubesAt (nf m),
          ENNReal.ofReal (Cb * Real.exp (-b * ((3 : ℝ) ^ nf m) ^ rhConcExp d)) := by
            refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum ?_)
            intro T hT
            simpa only [TriadicCube.scale_of_mem_subcubesAt hT] using htail T.scale T.center
      _ = ENNReal.ofReal ((((originCube d m).subcubesAt (nf m)).card : ℝ) *
          (Cb * Real.exp (-b * ((3 : ℝ) ^ nf m) ^ rhConcExp d))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (Cb * K₁) * ENNReal.ofReal
          (Real.exp (-(b / 2) * ((3 : ℝ) ^ m) ^ (rhConcExp d / 8))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hh := hbound m
            have h0 : 0 ≤ ((3 : ℝ) ^ m) ^ d := by positivity
            have h2 := mul_le_mul_of_nonneg_left he h0
            nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ Cb *
              Real.exp (-b * ((3 : ℝ) ^ nf m) ^ rhConcExp d) by positivity),
              mul_le_mul_of_nonneg_left (h2.trans hh) hCb]
  let E : ℕ → Set (Configuration d) := fun m => toMeasurable μ (bad m)
  have hEm : ∀ m, MeasurableSet (E m) := fun m => measurableSet_toMeasurable _ _
  have hEμ : ∀ m, μ (E m) ≤ ENNReal.ofReal (Cb * K₁) *
      ENNReal.ofReal (Real.exp (-(b / 2) * ((3 : ℝ) ^ m) ^ (rhConcExp d / 8))) := fun m => by
    rw [show E m = toMeasurable μ (bad m) from rfl, measure_toMeasurable]
    exact hbad m
  obtain ⟨θ, hθ, hint, hle⟩ := exceptionalScale_exp_moment μ E hEm _ ENNReal.ofReal_ne_top
    (rhConcExp d / 8) (b / 2) hs (by positivity) hEμ
  have hfin : ∀ᵐ ω ∂μ, exceptionalScale E ω ≠ ∞ :=
    ae_exceptionalScale_ne_top μ E _ ENNReal.ofReal_ne_top ((3 : ℝ) ^ (rhConcExp d / 8))
      (b / 2) (Real.one_lt_rpow (by norm_num) hs) (by positivity) (fun m => by
        rw [Real.rpow_pow_comm (show (0 : ℝ) ≤ 3 by norm_num) (rhConcExp d / 8) m]
        exact hEμ m)
  have hos := isOsBond_toReal_of_exp_moment_general (p := p) hθ hint hle
  refine ⟨3 ^ d * (1 + CG), 3 * θ, by positivity, by positivity,
    fun ω => 3 * (exceptionalScale E ω).toReal,
    ((measurable_exceptionalScale E hEm).ennreal_toReal).const_mul 3,
    fun ω => by positivity, Rigidity.Proofs.S2.IsOsBond.const_mul (by norm_num) hos, ?_⟩
  filter_upwards [hfin] with ω hω m hm T hT
  have hlt : exceptionalScale E ω < 3 ^ m := by
    have h1 : (exceptionalScale E ω).toReal < (3 : ℝ) ^ m := by
      have := ENNReal.toReal_nonneg (a := exceptionalScale E ω)
      have h3 : (0 : ℝ) < 3 ^ m := by positivity
      linarith
    rw [← ENNReal.ofReal_toReal hω, show (3 : ℝ≥0∞) ^ m = ENNReal.ofReal ((3 : ℝ) ^ m) by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h1
  have hnot : ω ∉ bad m := by
    intro hb'
    have hωE : ω ∈ E m := subset_toMeasurable μ (bad m) hb'
    have h3 : (3 : ℝ≥0∞) ^ m ≤ exceptionalScale E ω := by
      unfold exceptionalScale
      exact le_iSup_of_le m (by rw [if_pos hωE])
    exact absurd hlt (not_lt.2 h3)
  apply reach_sum_le_of_enl CG hCG T ω
  apply le_of_not_gt
  intro hh
  apply hnot
  exact Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨hT, hh⟩⟩

end Rigidity.Proofs.Cluster.GeneralDim
