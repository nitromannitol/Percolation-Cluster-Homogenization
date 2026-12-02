import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Lebesgue volume of a triadic open cube

The cube has side `3^m - 1`, while the normalization is `3^(d*m)`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The centred open cube has the source endpoints. -/
theorem centered_triadicOpenCube {d : ℕ} (m : ℕ) :
    triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) =
      {x : Point d | ∀ i, |x i| < ((3 : ℝ) ^ m - 1) / 2} := by
  ext x
  simp only [triadicOpenCube, Set.mem_setOf_eq, abs_lt]
  constructor <;> intro h i <;> have hi := h i <;> constructor <;> linarith

/-- The triadic cube based at a corner is open. -/
theorem isOpen_triadicOpenCube {d : ℕ} (m : ℕ) (a : Point d) :
    IsOpen (triadicOpenCube m a) := by
  have heq : triadicOpenCube m a = ⋂ i : Fin d,
      (fun x : Point d => x i) ⁻¹' Set.Ioo (a i) (a i + ((3 : ℝ) ^ m - 1)) := by
    ext x
    simp only [triadicOpenCube, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

/-- For positive scale, the closure of the centred open cube is the closed source cube. -/
theorem closure_centered_triadicOpenCube {d : ℕ} {m : ℕ} (hm : 0 < m) :
    closure (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) =
      {x : Point d | ∀ i, |x i| ≤ ((3 : ℝ) ^ m - 1) / 2} := by
  let r : ℝ := ((3 : ℝ) ^ m - 1) / 2
  have hr : 0 < r := by dsimp [r]; have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) hm.ne'; linarith
  have heq : triadicOpenCube m (fun _ : Fin d => -r) =
      Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-r) r) := by
    ext x
    simp only [triadicOpenCube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ioo]
    constructor <;> intro h i <;> have hi := h i <;> constructor <;> dsimp [r] at * <;> linarith
  change closure (triadicOpenCube m (fun _ : Fin d => -r)) = {x : Point d | ∀ i, |x i| ≤ r}
  rw [heq, closure_pi_set]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_setOf_eq]
  apply forall_congr'
  intro i
  rw [closure_Ioo (by linarith : -r ≠ r)]
  simp only [Set.mem_Icc, abs_le]

/-- For positive scale, the boundary consists of the points on a face of the source cube. -/
theorem frontier_centered_triadicOpenCube {d : ℕ} {m : ℕ} (hm : 0 < m) :
    frontier (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))) =
      {x : Point d | (∀ i, |x i| ≤ ((3 : ℝ) ^ m - 1) / 2) ∧
        ∃ i, |x i| = ((3 : ℝ) ^ m - 1) / 2} := by
  rw [frontier, (isOpen_triadicOpenCube _ _).interior_eq,
    closure_centered_triadicOpenCube hm, centered_triadicOpenCube]
  ext x
  simp only [Set.mem_sdiff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, hnot⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact ⟨h, i, le_antisymm (h i) (le_of_not_gt hi)⟩
  · rintro ⟨h, i, hi⟩
    exact ⟨h, fun hall => (ne_of_lt (hall i)) hi⟩

/-- The volume of the source cube. -/
theorem volume_triadicOpenCube {d : ℕ} (m : ℕ) (a : Point d) :
    volume (triadicOpenCube m a) = ENNReal.ofReal ((3 : ℝ) ^ m - 1) ^ d := by
  have heq : triadicOpenCube m a =
      Set.pi Set.univ (fun i => Set.Ioo (a i) (a i + ((3 : ℝ) ^ m - 1))) := by
    ext x
    simp [triadicOpenCube]
  rw [heq, Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The source cube has no more volume than the number of lattice vertices. -/
theorem volume_triadicOpenCube_le_normalization {d : ℕ} (m : ℕ) (a : Point d) :
    volume (triadicOpenCube m a) ≤ cubeNormalization d m := by
  rw [volume_triadicOpenCube]
  have hbase : ENNReal.ofReal ((3 : ℝ) ^ m - 1) ≤ (3 : ℝ≥0∞) ^ m := by
    calc
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  calc
    _ ≤ ((3 : ℝ≥0∞) ^ m) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = cubeNormalization d m := by rw [cubeNormalization, ← pow_mul, Nat.mul_comm]

/-- Lebesgue measure normalized by the lattice cardinality. -/
noncomputable def cubeMeasure {d : ℕ} (m : ℕ) (a : Point d) : Measure (Point d) :=
  (cubeNormalization d m)⁻¹ • volume.restrict (triadicOpenCube m a)

/-- The total mass of the normalized cube measure. -/
theorem cubeMeasure_univ {d : ℕ} (m : ℕ) (a : Point d) :
    cubeMeasure m a Set.univ = (cubeNormalization d m)⁻¹ *
      ENNReal.ofReal ((3 : ℝ) ^ m - 1) ^ d := by
  rw [cubeMeasure, Measure.smul_apply, Measure.restrict_apply_univ, volume_triadicOpenCube]
  rfl

/-- The lattice-normalized cube measure has total mass at most one. -/
theorem cubeMeasure_univ_le_one {d : ℕ} (m : ℕ) (a : Point d) :
    cubeMeasure m a Set.univ ≤ 1 := by
  rw [cubeMeasure, Measure.smul_apply, Measure.restrict_apply_univ]
  calc
    _ ≤ (cubeNormalization d m)⁻¹ * cubeNormalization d m :=
      mul_le_mul_right (volume_triadicOpenCube_le_normalization m a) _
    _ = 1 := ENNReal.inv_mul_cancel (by simp [cubeNormalization]) (by simp [cubeNormalization])

/-- Normalized Lᵖ norms increase with positive finite exponents. -/
theorem cube_eLpNorm_mono {d : ℕ} (m : ℕ) (a : Point d) {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hq : q ≠ ∞) (hpq : p ≤ q) {f : Point d → ℝ}
    (hf : AEStronglyMeasurable f (cubeMeasure m a)) :
    eLpNorm f p (cubeMeasure m a) ≤ eLpNorm f q (cubeMeasure m a) := by
  have hpfin : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq)).ne
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hpfin
  have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have he : 0 ≤ 1 / p.toReal - 1 / q.toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpq')
  calc
    _ ≤ eLpNorm f q (cubeMeasure m a) *
        (cubeMeasure m a Set.univ) ^ (1 / p.toReal - 1 / q.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf
    _ ≤ eLpNorm f q (cubeMeasure m a) * 1 :=
      mul_le_mul_right (ENNReal.rpow_le_one (cubeMeasure_univ_le_one m a) he) _
    _ = _ := mul_one _

/-- The normalized integral power agrees with the Lᵖ norm for positive finite exponents. -/
theorem normalizedPower_eq_eLpNorm {d : ℕ} (m : ℕ) (a : Point d)
    (p : ℝ) (hp : 0 < p) (g : Point d → ℝ) :
    normalizedPower m (triadicOpenCube m a) p g =
      eLpNorm g (ENNReal.ofReal p) (cubeMeasure m a) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hp.le, cubeMeasure, lintegral_smul_measure]
  simp only [smul_eq_mul, normalizedPower]
  congr 2
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- Finite-volume comparison for the normalized integral powers. -/
theorem normalizedPower_mono {d : ℕ} (m : ℕ) (a : Point d) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {g : Point d → ℝ}
    (hg : AEStronglyMeasurable g (cubeMeasure m a)) :
    normalizedPower m (triadicOpenCube m a) p g ≤
      normalizedPower m (triadicOpenCube m a) q g := by
  rw [normalizedPower_eq_eLpNorm m a p hp,
    normalizedPower_eq_eLpNorm m a q (lt_of_lt_of_le hp hpq)]
  exact cube_eLpNorm_mono m a (by simpa using hp) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_le_ofReal hpq) hg

end PercolationClusterHomogenization.Continuum
