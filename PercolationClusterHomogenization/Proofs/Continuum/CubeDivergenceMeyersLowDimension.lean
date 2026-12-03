import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev

/-!
# The zero-dimensional cube Meyers estimate

In dimension zero the ambient space is a singleton and the gradient has no coordinates.

For dimension one, Royer, *Distributions*, Proposition 4.34 and Lemma 4.35
(https://www.math.univ-toulouse.fr/~jroyer/TD/2021-22-M1/M1-Ch4-en.pdf)
prove that a distribution with zero derivative on an open interval is constant. For a
nonempty cube, the first step is to test `IsScalarForced` with `testGraph φ`, identify
its inner products with integrals, and obtain `∫ (u.grad 0 - F 0) * φ' = 0` for
all compactly supported smooth `φ`. The scale-zero cube is empty in dimension one.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- The cube divergence Meyers estimate holds in dimension zero for every `t > 2`. -/
theorem cubeDivergenceMeyers_zero {t : ℝ} (ht : 2 < t) :
    CubeDivergenceMeyers 0 1 t := by
  let r : ℝ := (2 + t) / 2
  have hr : 2 < r := by dsimp [r]; linarith
  have hrt : r < t := by dsimp [r]; linarith
  refine ⟨r, hr, hrt, 0, by simp, ?_⟩
  intro m corner u F _ _ _ _
  letI := isFiniteMeasure_triadicOpenCube m corner
  have hvalue : u.value = fun _ => u.value corner := by
    funext x
    exact congrArg u.value (Subsingleton.elim x corner)
  have hg : gradMagnitude u.grad = 0 := by
    funext x
    simp [gradMagnitude]
  refine ⟨?_, ?_, ?_⟩
  · rw [hvalue]
    exact memLp_const _
  · intro i
    exact Fin.elim0 i
  · rw [hg, normalizedPower_eq_eLpNorm m corner r (by linarith)]
    simp

end PercolationClusterHomogenization.Continuum
