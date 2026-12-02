import PercolationClusterHomogenization.Proofs.Continuum.CubeMeasure

/-!
# First-order Sobolev exponent comparison on cubes

Both the function and every weak derivative are lowered to a smaller exponent.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- Restricted Lebesgue measure on a triadic cube is finite. -/
theorem isFiniteMeasure_triadicOpenCube {d : ℕ} (m : ℕ) (a : Point d) :
    IsFiniteMeasure (volume.restrict (triadicOpenCube m a)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, volume_triadicOpenCube]
  exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- A first-order graph on a cube belongs to every smaller exponent. -/
def weakW1_mono_exponent {d : ℕ} {m : ℕ} {a : Point d} {p q : ℝ≥0∞}
    (u : WeakW1 (triadicOpenCube m a) q) (hpq : p ≤ q) :
    WeakW1 (triadicOpenCube m a) p := by
  letI := isFiniteMeasure_triadicOpenCube m a
  exact ⟨u.value, u.grad, u.value_memLp.mono_exponent hpq,
    fun i => (u.grad_memLp i).mono_exponent hpq, u.weak_grad⟩

end PercolationClusterHomogenization.Continuum
