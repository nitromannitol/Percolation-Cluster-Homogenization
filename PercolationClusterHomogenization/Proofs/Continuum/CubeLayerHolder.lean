import PercolationClusterHomogenization.Proofs.Continuum.TriadicAverage

/-!
# Square integrals over thin layers from higher integrability

For `r > 2` Hölder's inequality gives `∫_S G² ≤ (∫_S |G|^r)^{2/r} |S|^{1 - 2/r}`, so a function
with a normalized `L^r` bound on a triadic cube has small square integral over a thin layer of the
cube. The normalized power `normalizedPower m U r G ≤ A` gives `∫_U |G|^r ≤ 3^{dm} A^r`, and the
part of the triadic cube within distance `ρ` of one face has volume at most `ρ 3^{m(d-1)}`.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- **Hölder's inequality on a set of finite measure**, for the square of a function with an
`r`-th power bound, `r > 2`. -/
theorem setIntegral_sq_le_of_lintegral_rpow {S : Set (Point d)} (hS : volume S ≠ ⊤)
    {G : Point d → ℝ} (hG : AEStronglyMeasurable G (volume.restrict S)) {r : ℝ} (hr : 2 < r)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∫⁻ x in S, ENNReal.ofReal (|G x| ^ r) ≤ ENNReal.ofReal B) :
    ∫ x in S, G x ^ 2 ≤ B ^ (2 / r) * (volume S).toReal ^ (1 - 2 / r) := by
  have hr0 : 0 < r := by linarith
  have hp : 0 ≤ 2 / r := by positivity
  have hq : 0 ≤ 1 - 2 / r := by
    rw [sub_nonneg, div_le_one hr0]
    linarith
  have hpq : 2 / r + (1 - 2 / r) = 1 := by ring
  have hf : AEMeasurable (fun x => ENNReal.ofReal (|G x| ^ r)) (volume.restrict S) :=
    (hG.norm.aemeasurable.pow_const r).ennreal_ofReal
  have hH := ENNReal.lintegral_mul_norm_pow_le hf
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hp hq hpq
  have hr2 : r * (2 / r) = 2 := by field_simp
  have hpt : ∀ x, ENNReal.ofReal (|G x| ^ r) ^ (2 / r) * (1 : ℝ≥0∞) ^ (1 - 2 / r) =
      ENNReal.ofReal (G x ^ 2) := by
    intro x
    rw [ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
      ← Real.rpow_mul (abs_nonneg _), hr2, Real.rpow_two, sq_abs]
  simp only [hpt, lintegral_const, Measure.restrict_apply_univ, one_mul] at hH
  have hbound : ∫⁻ x in S, ENNReal.ofReal (G x ^ 2) ≤
      ENNReal.ofReal B ^ (2 / r) * volume S ^ (1 - 2 / r) :=
    hH.trans (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hB hp) (by positivity))
  have hfin : ENNReal.ofReal B ^ (2 / r) * volume S ^ (1 - 2 / r) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hq hS)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (G x))
    (hG.pow 2)]
  calc (∫⁻ x in S, ENNReal.ofReal (G x ^ 2)).toReal
      ≤ (ENNReal.ofReal B ^ (2 / r) * volume S ^ (1 - 2 / r)).toReal :=
        ENNReal.toReal_mono hfin hbound
    _ = B ^ (2 / r) * (volume S).toReal ^ (1 - 2 / r) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal hB0]

/-- A normalized power bound gives a bound of the `r`-th power integral. -/
theorem lintegral_rpow_le_of_normalizedPower_le {m : ℕ} {U : Set (Point d)} {r : ℝ}
    (hr : 0 < r) {G : Point d → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : normalizedPower m U r G ≤ ENNReal.ofReal A) :
    ∫⁻ x in U, ENNReal.ofReal (|G x| ^ r) ≤ ENNReal.ofReal ((3 : ℝ) ^ (d * m) * A ^ r) := by
  unfold normalizedPower at h
  have h1 := ENNReal.rpow_le_rpow h hr.le
  have hcancel : 1 / r * r = 1 := one_div_mul_cancel hr.ne'
  simp only [← ENNReal.rpow_mul, hcancel, ENNReal.rpow_one] at h1
  rw [ENNReal.ofReal_rpow_of_nonneg hA hr.le] at h1
  have hN0 : cubeNormalization d m ≠ 0 := by
    unfold cubeNormalization
    exact pow_ne_zero _ (by norm_num)
  have hNt : cubeNormalization d m ≠ ⊤ := by
    unfold cubeNormalization
    exact ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.inv_mul_le_iff hN0 hNt] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    cubeNormalization]

/-- The part of a triadic open cube within distance `ρ` of one face has volume at most
`ρ 3^{m(d-1)}`. The faces are `{s xᵢ = c}` with `(s, c) = (1, aᵢ)` or `(-1, -(aᵢ + 3^m - 1))`. -/
theorem volume_triadicOpenCube_inter_slab_le (m : ℕ) (a : Point d) (i : Fin d) {s c ρ : ℝ}
    (hsc : (s = 1 ∧ c = a i) ∨ (s = -1 ∧ c = -(a i + ((3 : ℝ) ^ m - 1)))) (hρ : 0 ≤ ρ) :
    volume (triadicOpenCube m a ∩ {y : Point d | s * y i < c + ρ}) ≤
      ENNReal.ofReal (ρ * ((3 : ℝ) ^ m) ^ (d - 1)) := by
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  have hprod : ∏ k : Fin d, Function.update (fun _ : Fin d => (3 : ℝ) ^ m) i ρ k =
      ρ * ((3 : ℝ) ^ m) ^ (d - 1) := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const]
    simp [Finset.card_sdiff]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ Function.update (fun _ : Fin d => (3 : ℝ) ^ m) i ρ k := by
    intro k _
    by_cases hk : k = i
    · subst hk
      simpa using hρ
    · rw [Function.update_of_ne hk]
      exact h3
  rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hsub : triadicOpenCube m a ∩ {y : Point d | 1 * y i < a i + ρ} ⊆
        Set.pi univ fun k => Ioo (a k)
          (Function.update (fun k => a k + ((3 : ℝ) ^ m - 1)) i (a i + ρ) k) := by
      rintro x ⟨hxQ, hxs⟩
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
      intro k
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        have hxs' : 1 * x k < a k + ρ := hxs
        exact ⟨(hxQ k).1, by linarith⟩
      · rw [Function.update_of_ne hk]
        exact hxQ k
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_pi_Ioo]
    calc ∏ k, ENNReal.ofReal
          (Function.update (fun k => a k + ((3 : ℝ) ^ m - 1)) i (a i + ρ) k - a k)
        ≤ ∏ k, ENNReal.ofReal (Function.update (fun _ : Fin d => (3 : ℝ) ^ m) i ρ k) := by
          refine Finset.prod_le_prod' fun k _ => ENNReal.ofReal_le_ofReal ?_
          by_cases hk : k = i
          · subst hk
            simp
          · rw [Function.update_of_ne hk, Function.update_of_ne hk]
            linarith
      _ = ENNReal.ofReal (∏ k, Function.update (fun _ : Fin d => (3 : ℝ) ^ m) i ρ k) :=
          (ENNReal.ofReal_prod_of_nonneg hnonneg).symm
      _ = ENNReal.ofReal (ρ * ((3 : ℝ) ^ m) ^ (d - 1)) := by rw [hprod]
  · have hsub : triadicOpenCube m a ∩
        {y : Point d | -1 * y i < -(a i + ((3 : ℝ) ^ m - 1)) + ρ} ⊆
        Set.pi univ fun k => Ioo
          (Function.update a i (a i + ((3 : ℝ) ^ m - 1) - ρ) k) (a k + ((3 : ℝ) ^ m - 1)) := by
      rintro x ⟨hxQ, hxs⟩
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
      intro k
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        have hxs' : -1 * x k < -(a k + ((3 : ℝ) ^ m - 1)) + ρ := hxs
        exact ⟨by linarith, (hxQ k).2⟩
      · rw [Function.update_of_ne hk]
        exact hxQ k
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_pi_Ioo]
    calc ∏ k, ENNReal.ofReal
          (a k + ((3 : ℝ) ^ m - 1) - Function.update a i (a i + ((3 : ℝ) ^ m - 1) - ρ) k)
        ≤ ∏ k, ENNReal.ofReal (Function.update (fun _ : Fin d => (3 : ℝ) ^ m) i ρ k) := by
          refine Finset.prod_le_prod' fun k _ => ENNReal.ofReal_le_ofReal ?_
          by_cases hk : k = i
          · subst hk
            simp
          · rw [Function.update_of_ne hk, Function.update_of_ne hk]
            linarith
      _ = ENNReal.ofReal (∏ k, Function.update (fun _ : Fin d => (3 : ℝ) ^ m) i ρ k) :=
          (ENNReal.ofReal_prod_of_nonneg hnonneg).symm
      _ = ENNReal.ofReal (ρ * ((3 : ℝ) ^ m) ^ (d - 1)) := by rw [hprod]

end
end PercolationClusterHomogenization.Continuum
