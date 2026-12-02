import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite kernel transfer for real powers

A nonnegative finite partition of unity transfers a discrete power bound to its integral,
provided each kernel weight has integral at most one.
-/

open MeasureTheory
open scoped BigOperators

namespace Rigidity.Continuum

/-- Jensen's inequality for a finite convex combination of real numbers. -/
theorem abs_sum_mul_rpow_le {ι : Type*} (D : Finset ι) (a f : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (ha : ∀ i ∈ D, 0 ≤ a i) (hs : ∑ i ∈ D, a i = 1) :
    |∑ i ∈ D, a i * f i| ^ p ≤ ∑ i ∈ D, a i * |f i| ^ p := by
  have htri : |∑ i ∈ D, a i * f i| ≤ ∑ i ∈ D, a i * |f i| := by
    calc
      _ ≤ ∑ i ∈ D, |a i * f i| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (ha i hi)]
  have hj := (convexOn_rpow hp).map_sum_le (p := fun i => |f i|) ha hs
    (fun i _ => by simpa only [Set.mem_Ici] using abs_nonneg (f i))
  exact (Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hp)).trans (by
    simpa only [smul_eq_mul] using hj)

/-- Integrable weights give an integrable convex-combination power and its integral bound. -/
theorem integrable_abs_sum_mul_rpow_and_integral_le {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : Finset ι) (a : ι → X → ℝ) (f : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hint : ∀ i ∈ D, Integrable (a i) μ)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ D, 0 ≤ a i y)
    (hs : ∀ᵐ y ∂μ, ∑ i ∈ D, a i y = 1)
    (hmass : ∀ i ∈ D, ∫ y, a i y ∂μ ≤ 1) :
    Integrable (fun y => |∑ i ∈ D, a i y * f i| ^ p) μ ∧
      (∫ y, |∑ i ∈ D, a i y * f i| ^ p ∂μ) ≤ ∑ i ∈ D, |f i| ^ p := by
  have hdom : Integrable (fun y => ∑ i ∈ D, |f i| ^ p * a i y) μ :=
    integrable_finsetSum D fun i hi => (hint i hi).const_mul _
  have hsum : Integrable (fun y => ∑ i ∈ D, a i y * f i) μ :=
    integrable_finsetSum D fun i hi => (hint i hi).mul_const _
  have hmeas : AEStronglyMeasurable (fun y => |∑ i ∈ D, a i y * f i| ^ p) μ :=
    ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp continuous_abs).comp_aestronglyMeasurable
      hsum.aestronglyMeasurable
  have hpoint : ∀ᵐ y ∂μ, |∑ i ∈ D, a i y * f i| ^ p ≤
      ∑ i ∈ D, |f i| ^ p * a i y := by
    filter_upwards [ha, hs] with y hy hn
    simpa only [mul_comm] using abs_sum_mul_rpow_le D (fun i => a i y) f hp hy hn
  have hpow : Integrable (fun y => |∑ i ∈ D, a i y * f i| ^ p) μ :=
    hdom.mono_nonneg hmeas (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hpoint
  refine ⟨hpow, (integral_mono_ae hpow hdom hpoint).trans ?_⟩
  rw [integral_finsetSum D (fun i hi => (hint i hi).const_mul _)]
  simp_rw [integral_const_mul]
  exact Finset.sum_le_sum fun i hi => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmass i hi)
      (Real.rpow_nonneg (abs_nonneg _) _)

/-- The transfer estimate after normalizing by the cardinality of the index set. -/
theorem normalized_integral_abs_sum_mul_rpow_le {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : Finset ι) (a : ι → X → ℝ) (f : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hint : ∀ i ∈ D, Integrable (a i) μ)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ D, 0 ≤ a i y)
    (hs : ∀ᵐ y ∂μ, ∑ i ∈ D, a i y = 1)
    (hmass : ∀ i ∈ D, ∫ y, a i y ∂μ ≤ 1) :
    Integrable (fun y => |∑ i ∈ D, a i y * f i| ^ p) μ ∧
      ((∫ y, |∑ i ∈ D, a i y * f i| ^ p ∂μ) / D.card) ^ (1 / p) ≤
        ((∑ i ∈ D, |f i| ^ p) / D.card) ^ (1 / p) := by
  have h := integrable_abs_sum_mul_rpow_and_integral_le μ D a f hp hint ha hs hmass
  have hnonneg : 0 ≤ ∫ y, |∑ i ∈ D, a i y * f i| ^ p ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨h.1, Real.rpow_le_rpow (div_nonneg hnonneg (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)) (by positivity)⟩

/-- Normalized finite-dimensional Minkowski inequality. -/
theorem normalized_sum_abs_add_rpow_le {ι : Type*} (D : Finset ι) (f g : ι → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ((∑ i ∈ D, |f i + g i| ^ p) / D.card) ^ (1 / p) ≤
      ((∑ i ∈ D, |f i| ^ p) / D.card) ^ (1 / p) +
        ((∑ i ∈ D, |g i| ^ p) / D.card) ^ (1 / p) := by
  have hpow (h : ι → ℝ) : 0 ≤ ∑ i ∈ D, |h i| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.div_rpow (hpow _) (Nat.cast_nonneg _),
    Real.div_rpow (hpow _) (Nat.cast_nonneg _),
    Real.div_rpow (hpow _) (Nat.cast_nonneg _), ← add_div]
  exact div_le_div_of_nonneg_right (Real.Lp_add_le D f g hp)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Transfer discrete bounds for a coarsened datum and its boundary correction. -/
theorem normalized_integral_le_of_discrete_decomposition {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : Finset ι) (a : ι → X → ℝ) (f g e : ι → ℝ) {p A B : ℝ}
    (hp : 1 ≤ p) (hint : ∀ i ∈ D, Integrable (a i) μ)
    (ha : ∀ᵐ y ∂μ, ∀ i ∈ D, 0 ≤ a i y)
    (hs : ∀ᵐ y ∂μ, ∑ i ∈ D, a i y = 1)
    (hmass : ∀ i ∈ D, ∫ y, a i y ∂μ ≤ 1)
    (hdecomp : ∀ i ∈ D, f i = g i + e i)
    (hg : ((∑ i ∈ D, |g i| ^ p) / D.card) ^ (1 / p) ≤ A)
    (he : ((∑ i ∈ D, |e i| ^ p) / D.card) ^ (1 / p) ≤ B) :
    Integrable (fun y => |∑ i ∈ D, a i y * f i| ^ p) μ ∧
      ((∫ y, |∑ i ∈ D, a i y * f i| ^ p ∂μ) / D.card) ^ (1 / p) ≤ A + B := by
  obtain ⟨hint', hbound⟩ := normalized_integral_abs_sum_mul_rpow_le μ D a f hp hint ha hs hmass
  refine ⟨hint', hbound.trans ?_⟩
  calc
    ((∑ i ∈ D, |f i| ^ p) / D.card) ^ (1 / p) =
        ((∑ i ∈ D, |g i + e i| ^ p) / D.card) ^ (1 / p) := by
          congr 2
          exact Finset.sum_congr rfl fun i hi => by rw [hdecomp i hi]
    _ ≤ ((∑ i ∈ D, |g i| ^ p) / D.card) ^ (1 / p) +
        ((∑ i ∈ D, |e i| ^ p) / D.card) ^ (1 / p) :=
      normalized_sum_abs_add_rpow_le D g e hp
    _ ≤ A + B := add_le_add hg he

end Rigidity.Continuum
