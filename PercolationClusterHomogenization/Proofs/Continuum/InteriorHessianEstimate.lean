import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianNormalization

/-!
# Interior Hessian estimate for scalar harmonic functions

An interior weak Hessian satisfies the scale-invariant L² estimate on cubes.
-/

namespace PercolationClusterHomogenization.Continuum

open Set MeasureTheory
open scoped ENNReal

/-- Scalar harmonic functions satisfy the interior Hessian estimate in every dimension. -/
theorem cube_interior_hessian_estimate_one (d : ℕ) : CubeInteriorHessianEstimate d 1 := by
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨0, by simp, ?_⟩
    intro m corner v hv b t ht hc hsub
    let w := v.restrict (subset_closure.trans hsub)
    let h : WeakH2 (openCube b t) w :=
      ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    refine ⟨w, h, Filter.Eventually.of_forall fun _ => rfl, fun i => Fin.elim0 i, ?_⟩
    have hh : hessMagnitude h.hess = 0 := by
      funext x
      simp [hessMagnitude]
    simp [hh, normalizedPower]
  · letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨C, hC, hlocal⟩ := exists_interior_weakH2_with_coordinate_bounds d
    let K : ℝ := (d : ℝ) * C + 1
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨ENNReal.ofReal K, ENNReal.ofReal_lt_top, ?_⟩
    intro m corner v hv b t ht hc hsub
    have hm : m ≠ 0 := by
      intro hm
      subst m
      let x : Point d := fun j => b j + t / 2
      have hx : x ∈ openCube b t := by
        intro j
        dsimp [x]
        constructor <;> linarith
      have hy := (hsub (subset_closure hx)) ⟨0, Nat.pos_of_ne_zero hd⟩
      simp only [pow_zero, sub_self, add_zero] at hy
      exact (not_lt_of_ge hy.2.le) hy.1
    have hs : 0 < (3 : ℝ) ^ m - 1 := by
      have hp := one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) hm
      linarith
    change closure (openCube b t) ⊆ openCube corner ((3 : ℝ) ^ m - 1) at hsub
    let D := cubeBoundaryDistance (openCube corner ((3 : ℝ) ^ m - 1)) (openCube b t)
    have hD : 0 < D := cubeBoundaryDistance_pos_of_closure_subset hs ht hsub
    obtain ⟨hi, h, hb⟩ := hlocal hs ht hsub v hv (by norm_num : (1 : ℝ) ≠ 0)
    refine ⟨_, h, Filter.Eventually.of_forall fun _ => rfl,
      fun _ => Filter.Eventually.of_forall fun _ => rfl, ?_⟩
    obtain ⟨hessint, gradint, henergy⟩ :=
      integral_hessMagnitude_sq_le v h (C / D ^ 2) (div_nonneg hC (sq_nonneg D)) hb
    have hg : 0 ≤ ∫ x in openCube corner ((3 : ℝ) ^ m - 1), (gradMagnitude v.grad x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have hscale : D ^ 2 * ((d : ℝ) * (C / D ^ 2) *
        ∫ x in openCube corner ((3 : ℝ) ^ m - 1), (gradMagnitude v.grad x) ^ 2) =
        ((d : ℝ) * C) * ∫ x in openCube corner ((3 : ℝ) ^ m - 1),
          (gradMagnitude v.grad x) ^ 2 := by
      field_simp [ne_of_gt hD]
    have hsq : (d : ℝ) * C ≤ K ^ 2 := by
      dsimp [K]
      have hx : 0 ≤ (d : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
      nlinarith
    apply normalizedPower_two_le_of_integral_sq_le m _ _ _ _ D K hD.le hK hessint gradint
    calc
      _ ≤ D ^ 2 * ((d : ℝ) * (C / D ^ 2) *
          ∫ x in openCube corner ((3 : ℝ) ^ m - 1), (gradMagnitude v.grad x) ^ 2) :=
        mul_le_mul_of_nonneg_left henergy (sq_nonneg D)
      _ = ((d : ℝ) * C) * ∫ x in openCube corner ((3 : ℝ) ^ m - 1),
          (gradMagnitude v.grad x) ^ 2 := hscale
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hg

end PercolationClusterHomogenization.Continuum
