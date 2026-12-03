import PercolationClusterHomogenization.Proofs.Continuum.AppendixAOuterScale

/-!
# Averages over the children of a physical cube

The parent integral decomposes over the half-open children when their exact
partition and almost-everywhere covering properties are available.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- Each child is measurable. -/
theorem measurableSet_appendixAChild (d m : ℕ) (j : Fin d → Fin 3) :
    MeasurableSet (appendixAChild d m j) := by
  have heq : appendixAChild d m j = ⋂ i : Fin d, {x : Point d |
      ((j i : ℝ) - 1) * (3 : ℝ) ^ m - (3 : ℝ) ^ m / 2 ≤ x i ∧
      x i < ((j i : ℝ) - 1) * (3 : ℝ) ^ m + (3 : ℝ) ^ m / 2} := by
    ext x
    simp only [appendixAChild, Set.mem_setOf_eq, Set.mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

/-- The volume of a half-open child is the physical side length to the dimension. -/
theorem volume_appendixAChild_toReal (d m : ℕ) (j : Fin d → Fin 3) :
    (volume (appendixAChild d m j)).toReal = ((3 : ℝ) ^ m) ^ d := by
  have heq : appendixAChild d m j = Set.pi Set.univ (fun i : Fin d =>
      Set.Ico (((j i : ℝ) - 1) * (3 : ℝ) ^ m - (3 : ℝ) ^ m / 2)
        (((j i : ℝ) - 1) * (3 : ℝ) ^ m + (3 : ℝ) ^ m / 2)) := by
    ext x
    simp [appendixAChild]
  rw [heq, Real.volume_pi_Ico_toReal]
  · have hside (i : Fin d) :
        (((j i : ℝ) - 1) * (3 : ℝ) ^ m + (3 : ℝ) ^ m / 2) -
        (((j i : ℝ) - 1) * (3 : ℝ) ^ m - (3 : ℝ) ^ m / 2) = (3 : ℝ) ^ m := by ring
    simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    have hp : 0 ≤ (3 : ℝ) ^ m := by positivity
    linarith

/-- The real volume of the centered physical cube. -/
theorem volume_appendixACube_toReal (d m : ℕ) :
    (volume (appendixACube d m)).toReal = ((3 : ℝ) ^ m) ^ d := by
  rw [volume_appendixACube]
  simp only [cubeNormalization, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← pow_mul]
  rw [Nat.mul_comm]

/-- The integral over a physical cube, normalized by its side length to the dimension. -/
def appendixAAverage {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (s : Set (Point d)) (f : Point d → E) : E :=
  (((3 : ℝ) ^ m) ^ d)⁻¹ • ∫ x in s, f x

/-- On the parent, the side-length normalization is the Lebesgue-volume normalization. -/
theorem appendixAAverage_parent_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) (f : Point d → E) :
    appendixAAverage m (appendixACube d m) f =
      (volume (appendixACube d m)).toReal⁻¹ • ∫ x in appendixACube d m, f x := by
  rw [appendixAAverage, volume_appendixACube_toReal]

/-- On a child, the side-length normalization is the Lebesgue-volume normalization. -/
theorem appendixAAverage_child_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) (j : Fin d → Fin 3) (f : Point d → E) :
    appendixAAverage m (appendixAChild d m j) f =
      (volume (appendixAChild d m j)).toReal⁻¹ • ∫ x in appendixAChild d m j, f x := by
  rw [appendixAAverage, volume_appendixAChild_toReal]

/-- The exact partition input identifies the parent average with the mean of the child averages. -/
theorem appendixAAverage_eq_child_mean {d m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Point d → E)
    (hdisj : Pairwise (fun j k => Disjoint (appendixAChild d m j) (appendixAChild d m k)))
    (hcover : appendixACube d (m + 1) =ᵐ[volume] ⋃ j, appendixAChild d m j)
    (hint : ∀ j, IntegrableOn f (appendixAChild d m j)) :
    appendixAAverage (m + 1) (appendixACube d (m + 1)) f =
      ((3 : ℝ) ^ d)⁻¹ • ∑ j, appendixAAverage m (appendixAChild d m j) f := by
  rw [appendixAAverage, setIntegral_congr_set hcover,
    integral_iUnion_fintype (measurableSet_appendixAChild d m) hdisj hint]
  calc
    _ = (((3 : ℝ) ^ d)⁻¹ * (((3 : ℝ) ^ m) ^ d)⁻¹) •
        ∑ j, ∫ x in appendixAChild d m j, f x := by
      congr 1
      rw [pow_succ, mul_pow, mul_inv_rev]
    _ = _ := by simp only [appendixAAverage, Finset.smul_sum, mul_smul]

/-- The outer-scale average is controlled by the child root mean square with factor three. -/
theorem appendixA_outer_scale_le_child_rms {d m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : Point d → E)
    (hdisj : Pairwise (fun j k => Disjoint (appendixAChild d m j) (appendixAChild d m k)))
    (hcover : appendixACube d (m + 1) =ᵐ[volume] ⋃ j, appendixAChild d m j)
    (hint : ∀ j, IntegrableOn f (appendixAChild d m j)) :
    (3 : ℝ) ^ (m + 1) * ‖appendixAAverage (m + 1) (appendixACube d (m + 1)) f‖ ≤
      3 * ((3 : ℝ) ^ m * Real.sqrt (((3 : ℝ) ^ d)⁻¹ *
        ∑ j, ‖appendixAAverage m (appendixAChild d m j) f‖ ^ 2)) := by
  have h := norm_child_mean_le_rms (fun j : Fin d → Fin 3 =>
    appendixAAverage m (appendixAChild d m j) f)
  rw [appendixAAverage_eq_child_mean f hdisj hcover hint]
  calc
    _ ≤ (3 : ℝ) ^ (m + 1) * Real.sqrt (((3 : ℝ) ^ d)⁻¹ *
        ∑ j, ‖appendixAAverage m (appendixAChild d m j) f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [pow_succ]; ring

end
end PercolationClusterHomogenization.Continuum
