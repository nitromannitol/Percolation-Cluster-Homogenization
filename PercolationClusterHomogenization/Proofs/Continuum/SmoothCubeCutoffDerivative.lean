import PercolationClusterHomogenization.Proofs.Continuum.SmoothCubeCutoff

/-!
# Derivative bounds for smooth cube cutoffs

The coordinate derivatives of the product cutoff are controlled by its transition width.
-/

namespace PercolationClusterHomogenization.Continuum

open Set
open scoped BigOperators Topology

noncomputable section

private def intervalFactor (a t r z : ℝ) : ℝ :=
  Real.smoothTransition (1 + 2 * (z - a) / r) *
    Real.smoothTransition (1 + 2 * (a + t - z) / r)

private theorem intervalFactor_deriv_bound {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (a t : ℝ) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |deriv (intervalFactor a t r) z| ≤ 4 * C / r := by
  let l : ℝ → ℝ := fun z => 1 + 2 * (z - a) / r
  let u : ℝ → ℝ := fun z => 1 + 2 * (a + t - z) / r
  have hl : HasDerivAt l (2 / r) z := by
    dsimp [l]
    simpa only [zero_add, sub_zero, mul_one, zero_sub, mul_neg, neg_div, Pi.add_def, Pi.sub_def, id_eq] using
      (hasDerivAt_const (𝕜 := ℝ) z (1 : ℝ)).add
      (((hasDerivAt_id z).sub (hasDerivAt_const z a)).const_mul 2 |>.div_const r)
  have hu : HasDerivAt u (-(2 / r)) z := by
    dsimp [u]
    simpa only [zero_add, sub_zero, mul_one, zero_sub, mul_neg, neg_div, Pi.add_def, Pi.sub_def, id_eq] using
      (hasDerivAt_const (𝕜 := ℝ) z (1 : ℝ)).add
      (((hasDerivAt_const z (a + t)).sub (hasDerivAt_id z)).const_mul 2 |>.div_const r)
  have hs := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have hd := ((hs (l z)).hasDerivAt.comp z hl).mul ((hs (u z)).hasDerivAt.comp z hu)
  change HasDerivAt (intervalFactor a t r)
    ((deriv Real.smoothTransition (l z) * (2 / r)) * Real.smoothTransition (u z) +
    Real.smoothTransition (l z) * (deriv Real.smoothTransition (u z) * (-(2 / r)))) z at hd
  rw [hd.deriv]
  have hb1 := hbound (l z)
  have hb2 := hbound (u z)
  have hnonneg : 0 ≤ 2 / r := by positivity
  have h1 : |(deriv Real.smoothTransition (l z) * (2 / r)) *
      Real.smoothTransition (u z)| ≤ C * (2 / r) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hnonneg,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      _ ≤ (C * (2 / r)) * Real.smoothTransition (u z) := by gcongr; exact Real.smoothTransition.nonneg _
      _ ≤ C * (2 / r) := mul_le_of_le_one_right (mul_nonneg hC hnonneg)
        (Real.smoothTransition.le_one _)
  have h2 : |Real.smoothTransition (l z) *
      (deriv Real.smoothTransition (u z) * (-(2 / r)))| ≤ C * (2 / r) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hnonneg,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc
      _ ≤ Real.smoothTransition (l z) * (C * (2 / r)) := by gcongr; exact Real.smoothTransition.nonneg _
      _ ≤ C * (2 / r) := mul_le_of_le_one_left (mul_nonneg hC hnonneg)
        (Real.smoothTransition.le_one _)
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ C * (2 / r) + C * (2 / r) := add_le_add h1 h2
    _ = 4 * C / r := by ring

private theorem intervalFactor_smooth (a t r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (intervalFactor a t r) := by
  unfold intervalFactor
  fun_prop

private theorem partialDeriv_intervalFactor {d : ℕ} (i j : Fin d) (a t r : ℝ)
    (x : Point d) :
    partialDeriv i (fun y : Point d => intervalFactor a t r (y j)) x =
      if j = i then deriv (intervalFactor a t r) (x j) else 0 := by
  have hf := ((intervalFactor_smooth a t r).differentiable (by simp) (x j)).hasDerivAt
  have hh := hf.comp_hasFDerivAt x (ContinuousLinearMap.proj j : Point d →L[ℝ] ℝ).hasFDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at hh
  unfold partialDeriv
  rw [hh.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul]
  split <;> simp_all

/-- A dimension-dependent bound for every coordinate derivative of the cube cutoff. -/
theorem exists_smoothCubeCutoff_partialDeriv_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Point d) (t : ℝ) {r : ℝ}, 0 < r →
      ∀ (i : Fin d) (x : Point d), |partialDeriv i (smoothCubeCutoff b t r) x| ≤ C / r := by
  obtain ⟨C, hC, hb⟩ := exists_smoothTransition_deriv_bound
  refine ⟨(d : ℝ) * (4 * C), by positivity, ?_⟩
  intro b t r hr i x
  let g (j : Fin d) (y : Point d) := intervalFactor (b j) t r (y j)
  have hs (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (g j) := by
    have hj : ContDiff ℝ (⊤ : ℕ∞) (fun y : Point d => y j) := by fun_prop
    exact (intervalFactor_smooth (b j) t r).comp hj
  have hg (j : Fin d) : 0 ≤ g j x ∧ g j x ≤ 1 := by
    dsimp [g, intervalFactor]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hprod (j : Fin d) :
      0 ≤ ∏ k ∈ Finset.univ.erase j, g k x ∧ ∏ k ∈ Finset.univ.erase j, g k x ≤ 1 := by
    exact ⟨Finset.prod_nonneg (fun k _ => (hg k).1),
      Finset.prod_le_one (fun k _ => (hg k).1) (fun k _ => (hg k).2)⟩
  have hfactor (j : Fin d) : |partialDeriv i (g j) x| ≤ 4 * C / r := by
    rw [show partialDeriv i (g j) x = _ from partialDeriv_intervalFactor i j (b j) t r x]
    split
    · exact intervalFactor_deriv_bound hC hb (b j) t hr (x j)
    · simp only [abs_zero]
      positivity
  have hcalc : partialDeriv i (smoothCubeCutoff b t r) x =
      ∑ j : Fin d, (∏ k ∈ Finset.univ.erase j, g k x) * partialDeriv i (g j) x := by
    unfold partialDeriv
    change fderiv ℝ (fun y => ∏ j : Fin d, g j y) x (Pi.single i 1) = _
    rw [fderiv_finsetProd (fun j _ => (hs j).differentiable (by simp) x)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [hcalc]
  calc
    _ ≤ ∑ j : Fin d, |(∏ k ∈ Finset.univ.erase j, g k x) * partialDeriv i (g j) x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, 4 * C / r := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hprod j).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hprod j).2).trans (hfactor j)
    _ = (↑d * (4 * C)) / r := by simp; ring

/-- Quantitative smooth cutoff with plateau, compact support, and coordinate bounds. -/
theorem exists_smoothCubeTest (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Point d) (t : ℝ) {r : ℝ}, 0 < r →
      ∃ η : TestFunction (openCube (fun i => b i - r) (t + 2 * r)),
        (∀ x, 0 ≤ η.val x ∧ η.val x ≤ 1) ∧
        (∀ x ∈ openCube b t, η.val x = 1) ∧
        (∀ i x, |partialDeriv i η.val x| ≤ C / r) := by
  obtain ⟨C, hC, hbound⟩ := exists_smoothCubeCutoff_partialDeriv_bound d
  refine ⟨C, hC, fun b t r hr => ⟨smoothCubeTest b t hr, ?_, ?_, ?_⟩⟩
  · intro x
    exact smoothCubeCutoff_mem_Icc b t r x
  · intro x hx
    exact smoothCubeCutoff_eq_one hr hx
  · intro i x
    exact hbound b t hr i x

end
end PercolationClusterHomogenization.Continuum
