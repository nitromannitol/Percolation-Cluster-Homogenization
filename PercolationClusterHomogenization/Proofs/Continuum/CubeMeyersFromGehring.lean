import PercolationClusterHomogenization.Proofs.Continuum.CubeGehringGradientUpgrade
import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceSobolev

/-!
# The cube Meyers estimate from an all-scale reverse Hölder inequality
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- A uniform reverse Hölder estimate for the squared zero extensions gives the cube Meyers
estimate. The exponent is chosen within the Sobolev range of the zero-trace values. -/
theorem cubeDivergenceMeyers_of_gehringRH {d : ℕ} (hd : 2 ≤ d) {t A B : ℝ}
    (ht : 2 < t) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hrh : ∀ (m : ℕ) (a : Point d) (u : WeakW1 (triadicOpenCube m a) 2)
      (F : Fin d → Point d → ℝ)
      (hF2 : ∀ i, MemLp (F i) 2 (volume.restrict (triadicOpenCube m a))),
      HasZeroTrace u → IsScalarForced 1 u F hF2 →
      ∀ (z : PDE.Vec d) (r : ℝ), 0 < r →
        PDE.Gehring.GehringRH d 2 A B (cubeSquaredMagnitude m a u.grad)
          (cubeSquaredMagnitude m a F) z r) :
    CubeDivergenceMeyers d 1 t := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 2 < 2 * (d : ℝ) / ((d : ℝ) - 1) := by
    apply (lt_div_iff₀ (by linarith : 0 < (d : ℝ) - 1)).2
    linarith
  obtain ⟨r, hr, hrt, K, hK, hgrad⟩ :=
    exists_cube_gradient_upgrade_of_gehringRH d hd
      (min t (2 * (d : ℝ) / ((d : ℝ) - 1))) A B (lt_min ht hs) hA hB
  refine ⟨r, hr, hrt.trans_le (min_le_left _ _), K, hK, ?_⟩
  intro m a u F hF2 htrace hu hFr
  obtain ⟨_, hgradLp, hbound⟩ := hgrad m a u F hFr (hrh m a u F hF2 htrace hu)
  refine ⟨u.memLp_value_triadicOpenCube hd htrace hr (hrt.le.trans (min_le_right _ _)),
    hgradLp, hbound.trans ?_⟩
  exact mul_le_mul_right (le_add_left le_rfl) K

end PercolationClusterHomogenization.Continuum
