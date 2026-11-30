import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear extension of lifts chosen on a finite basis
-/

namespace Rigidity.Proofs.Regularity

open Finset Module

variable {F : Type*} [AddCommGroup F]

/-- The seminorm of a finite sum is bounded by the sum of the seminorms. -/
theorem addGroupSeminorm_sum_le {α : Type*} (N : AddGroupSeminorm F) (T : Finset α)
    (v : α → F) : N (∑ i ∈ T, v i) ≤ ∑ i ∈ T, N (v i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    simp only [sum_insert hi]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih _)

universe u

variable {V E ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Basis lifts with deterministic costs give a linear lift, with its error controlled by
any norm of an injective linear encoding of the coefficients. The bound is chosen before the lifts. -/
theorem exists_linear_lift_le_of_basis (b : Basis ι ℝ V) (encode : V →ₗ[ℝ] E)
    (hinj : Function.Injective encode) (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type u} [AddCommGroup F] [Module ℝ F]
      (N : ℝ → AddGroupSeminorm F)
      (_hsmul : ∀ r (a : ℝ) (f : F), N r (a • f) = |a| * N r f)
      (P : V →ₗ[ℝ] F) (S : Submodule ℝ F) (X : ℝ) (e : ℝ → ℝ)
      (_he : ∀ r, X ≤ r → 0 ≤ e r) (u : ι → S),
      (∀ i r, X ≤ r → N r ((u i : F) - P (b i)) ≤ cost i * e r) →
      ∃ L : V →ₗ[ℝ] S, ∀ (p : V) (r : ℝ), X ≤ r →
        N r ((L p : F) - P p) ≤ K * e r * ‖encode p‖ := by
  classical
  obtain ⟨decode, hdecode⟩ := encode.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let coordinate (i : ι) : E →L[ℝ] ℝ := ((b.coord i).comp decode).toContinuousLinearMap
  let K : ℝ := ∑ i, ‖coordinate i‖ * cost i
  have hK : 0 ≤ K := sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hcost i))
  have hcoord (p : V) (i : ι) : |b.repr p i| ≤ ‖coordinate i‖ * ‖encode p‖ := by
    have h : decode (encode p) = p := LinearMap.congr_fun hdecode p
    have h₁ : coordinate i (encode p) = b.repr p i := by
      change b.coord i (decode (encode p)) = _
      rw [h]
      rfl
    simpa only [h₁, Real.norm_eq_abs] using (coordinate i).le_opNorm (encode p)
  refine ⟨K, hK, ?_⟩
  intro F _ _ N hsmul P S X e he u hu
  let L : V →ₗ[ℝ] S := ∑ i, (b.coord i).smulRight (u i)
  refine ⟨L, fun p r hr => ?_⟩
  have hL : (L p : F) = ∑ i, b.repr p i • (u i : F) := by
    have h : L p = ∑ i, b.repr p i • u i := by
      simp [L, LinearMap.sum_apply, LinearMap.smulRight_apply, Basis.coord_apply]
    exact (congrArg (fun x : S => x.val) h).trans (by simp)
  have hP : P p = ∑ i, b.repr p i • P (b i) := by
    calc
      P p = P (∑ i, b.repr p i • b i) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  have hexpand : (L p : F) - P p = ∑ i, b.repr p i • ((u i : F) - P (b i)) := by
    rw [hL, hP]; simp only [smul_sub, sum_sub_distrib]
  rw [hexpand]
  calc
    _ ≤ ∑ i, N r (b.repr p i • ((u i : F) - P (b i))) :=
      addGroupSeminorm_sum_le (N r) _ _
    _ ≤ ∑ i, (‖coordinate i‖ * cost i) * (e r * ‖encode p‖) := by
      refine sum_le_sum fun i _ => ?_
      rw [hsmul]
      calc
        _ ≤ |b.repr p i| * (cost i * e r) :=
          mul_le_mul_of_nonneg_left (hu i r hr) (abs_nonneg _)
        _ ≤ (‖coordinate i‖ * ‖encode p‖) * (cost i * e r) :=
          mul_le_mul_of_nonneg_right (hcoord p i) (mul_nonneg (hcost i) (he r hr))
        _ = _ := by ring
    _ = _ := by dsimp [K]; rw [← sum_mul]; ring

end Rigidity.Proofs.Regularity
