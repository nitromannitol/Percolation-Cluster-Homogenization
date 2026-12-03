import PercolationClusterHomogenization.Proofs.Continuum.Gehring.Analysis.Global
import PercolationClusterHomogenization.Proofs.Continuum.GehringSquaredNormBridge
import PercolationClusterHomogenization.Proofs.Continuum.NormalizedEnergy
import PercolationClusterHomogenization.Proofs.Continuum.GradientNorm

/-!
# Global squared gradients on a triadic cube

The zero extension of a squared gradient is integrable and compactly supported.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The squared magnitude extended by zero outside the cube. -/
def cubeSquaredMagnitude {d : ℕ} (m : ℕ) (corner : Point d)
    (g : Fin d → Point d → ℝ) : Point d → ℝ :=
  (triadicOpenCube m corner).indicator (fun x => gradMagnitude g x ^ 2)

/-- Squared gradient extensions are integrable on the ambient space. -/
theorem integrable_cubeSquaredMagnitude {d : ℕ} (m : ℕ) (corner : Point d)
    (u : WeakW1 (triadicOpenCube m corner) 2) :
    Integrable (cubeSquaredMagnitude m corner u.grad) volume := by
  exact (integrable_indicator_iff (isOpen_triadicOpenCube m corner).measurableSet).2
    (integrable_gradMagnitude_sq u)

/-- The zero extension is supported in a compact coordinate box. -/
theorem hasCompactSupport_cubeSquaredMagnitude {d : ℕ} (m : ℕ) (corner : Point d)
    (g : Fin d → Point d → ℝ) : HasCompactSupport (cubeSquaredMagnitude m corner g) := by
  let K : Set (Point d) := Set.Icc corner (fun i => corner i + ((3 : ℝ) ^ m - 1))
  have hK : IsCompact K := isCompact_Icc
  apply HasCompactSupport.intro hK
  intro x hx
  apply Set.indicator_of_notMem
  intro hxU
  apply hx
  exact ⟨fun i => (hxU i).1.le, fun i => (hxU i).2.le⟩

/-- Squaring the zero extension agrees with extending the square by zero. -/
theorem cubeSquaredMagnitude_eq_sq_indicator {d : ℕ} (m : ℕ) (corner : Point d)
    (g : Fin d → Point d → ℝ) :
    cubeSquaredMagnitude m corner g =
      fun x => ((triadicOpenCube m corner).indicator (gradMagnitude g) x) ^ 2 := by
  funext x
  by_cases hx : x ∈ triadicOpenCube m corner <;>
    simp [cubeSquaredMagnitude, hx]

/-- The squared extension of a field in the higher Lebesgue space is in the half exponent. -/
theorem memLp_cubeSquaredMagnitude {d : ℕ} (m : ℕ) (corner : Point d)
    {ε : ℝ} (g : Fin d → Point d → ℝ)
    (hg : ∀ i, MemLp (g i) (ENNReal.ofReal (2 * (1 + ε)))
      (volume.restrict (triadicOpenCube m corner))) :
    MemLp (cubeSquaredMagnitude m corner g) (ENNReal.ofReal (1 + ε)) volume := by
  have hm := memLp_gradMagnitude g hg
  have hi := (memLp_indicator_iff_restrict
    (isOpen_triadicOpenCube m corner).measurableSet).2 hm
  have hs := hi.norm_rpow_div (2 : ℝ≥0∞)
  rw [cubeSquaredMagnitude_eq_sq_indicator]
  have he : ENNReal.ofReal (2 * (1 + ε)) / 2 = ENNReal.ofReal (1 + ε) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  rw [he] at hs
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs

/-- The common normalization factor transfers a global seminorm estimate to the cube. -/
theorem normalizedPower_le_of_indicator_eLpNorm_le {d : ℕ} (m : ℕ) (corner : Point d)
    {p : ℝ} (hp : 0 < p) (f g : Point d → ℝ) (K : ℝ≥0∞)
    (h : eLpNorm ((triadicOpenCube m corner).indicator f) (ENNReal.ofReal p) volume ≤
      K * eLpNorm ((triadicOpenCube m corner).indicator g) (ENNReal.ofReal p) volume) :
    normalizedPower m (triadicOpenCube m corner) p f ≤
      K * normalizedPower m (triadicOpenCube m corner) p g := by
  rw [normalizedPower_eq_eLpNorm m corner p hp, normalizedPower_eq_eLpNorm m corner p hp]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_triadicOpenCube m corner).measurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (isOpen_triadicOpenCube m corner).measurableSet] at h
  simp only [cubeMeasure, eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top, smul_eq_mul]
  calc
    _ ≤ ((cubeNormalization d m)⁻¹) ^ (1 / ENNReal.ofReal p).toReal *
        (K * eLpNorm g (ENNReal.ofReal p) (volume.restrict (triadicOpenCube m corner))) :=
      mul_le_mul_right h _
    _ = _ := by ac_rfl

/-- The gain can be fixed before the cube and fields are chosen. -/
theorem exists_cube_gehring_exponent (d : ℕ) {t A : ℝ} (ht : 2 < t) (hA : 1 ≤ A) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / (PDE.Gehring.gehringGlobalC d * A) ∧
      2 < 2 * (1 + ε) ∧ 2 * (1 + ε) < t := by
  have hc : 0 < PDE.Gehring.gehringGlobalC d * A := by
    have := PDE.Gehring.one_le_gehringGlobalC d
    positivity
  refine ⟨min (1 / (PDE.Gehring.gehringGlobalC d * A)) ((t - 2) / 4), ?_,
    min_le_left _ _, ?_, ?_⟩
  · exact lt_min (one_div_pos.mpr hc) (by linarith)
  · have h := lt_min (one_div_pos.mpr hc) (show 0 < (t - 2) / 4 by linarith)
    linarith
  · have h := min_le_right (1 / (PDE.Gehring.gehringGlobalC d * A)) ((t - 2) / 4)
    linarith

/-- An all-scale reverse Hölder estimate yields higher integrability of the actual gradient. -/
theorem cube_gradient_upgrade_of_gehringRH {d : ℕ} (hd : 2 ≤ d)
    {A B ε : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hε : 0 < ε)
    (hεA : ε ≤ 1 / (PDE.Gehring.gehringGlobalC d * A))
    (m : ℕ) (corner : Point d) (u : WeakW1 (triadicOpenCube m corner) 2)
    (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal (2 * (1 + ε)))
      (volume.restrict (triadicOpenCube m corner)))
    (hrh : ∀ (z : PDE.Vec d) (r : ℝ), 0 < r →
      PDE.Gehring.GehringRH d 2 A B (cubeSquaredMagnitude m corner u.grad)
        (cubeSquaredMagnitude m corner F) z r) :
    MemLp (gradMagnitude u.grad) (ENNReal.ofReal (2 * (1 + ε)))
        (volume.restrict (triadicOpenCube m corner)) ∧
      normalizedPower m (triadicOpenCube m corner) (2 * (1 + ε)) (gradMagnitude u.grad) ≤
        (ENNReal.ofReal (PDE.Gehring.gehringGlobalC d * B)) ^ (1 / 2 : ℝ) *
          normalizedPower m (triadicOpenCube m corner) (2 * (1 + ε)) (gradMagnitude F) := by
  let U := triadicOpenCube m corner
  let ug := U.indicator (gradMagnitude u.grad)
  let fg := U.indicator (gradMagnitude F)
  have hp : 0 < 2 * (1 + ε) := by positivity
  have hFmag : MemLp fg (ENNReal.ofReal (2 * (1 + ε))) volume :=
    (memLp_indicator_iff_restrict (isOpen_triadicOpenCube m corner).measurableSet).2
      (memLp_gradMagnitude F hF)
  have humeas : AEStronglyMeasurable ug volume :=
    (aestronglyMeasurable_indicator_iff (isOpen_triadicOpenCube m corner).measurableSet).2
      (aestronglyMeasurable_gradMagnitude u.grad
        (fun i => (u.grad_memLp i).aestronglyMeasurable))
  have hs : eLpNorm (fun x => ug x ^ 2) (ENNReal.ofReal (1 + ε)) volume ≤
      ENNReal.ofReal (PDE.Gehring.gehringGlobalC d * B) *
        eLpNorm (fun x => fg x ^ 2) (ENNReal.ofReal (1 + ε)) volume := by
    have hh := PDE.Gehring.gehring_global hd (Or.inl rfl) hA hB hε hεA
      (g := cubeSquaredMagnitude m corner u.grad) (h := cubeSquaredMagnitude m corner F)
      (fun x => by
        by_cases hx : x ∈ triadicOpenCube m corner <;>
          simp [cubeSquaredMagnitude, hx, sq_nonneg])
      (fun x => by
        by_cases hx : x ∈ triadicOpenCube m corner <;>
          simp [cubeSquaredMagnitude, hx, sq_nonneg])
      (integrable_cubeSquaredMagnitude m corner u)
      (hasCompactSupport_cubeSquaredMagnitude m corner u.grad)
      (memLp_cubeSquaredMagnitude m corner F hF) hrh
    simpa only [cubeSquaredMagnitude_eq_sq_indicator] using hh
  have hs' : eLpNorm (fun x => ug x ^ 2) (ENNReal.ofReal (1 + ε)) volume ≤
      ENNReal.ofReal (PDE.Gehring.gehringGlobalC d * B) *
        (0 + eLpNorm (fun x => fg x ^ 2) (ENNReal.ofReal (1 + ε)) volume) := by
    simpa using hs
  have hu := memLp_of_eLpNorm_sq_le hε ENNReal.ofReal_lt_top (by simp) hFmag humeas hs'
  have hnorm := eLpNorm_le_of_eLpNorm_sq_le hε hs'
  constructor
  · exact (memLp_indicator_iff_restrict
      (isOpen_triadicOpenCube m corner).measurableSet).1 hu
  · apply normalizedPower_le_of_indicator_eLpNorm_le m corner hp
    simpa using hnorm

/-- A uniform gain and constant can be chosen before the cube and fields. -/
theorem exists_cube_gradient_upgrade_of_gehringRH (d : ℕ) (hd : 2 ≤ d)
    (t A B : ℝ) (ht : 2 < t) (hA : 1 ≤ A) (hB : 0 ≤ B) :
    ∃ r : ℝ, 2 < r ∧ r < t ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ (m : ℕ) (corner : Point d) (u : WeakW1 (triadicOpenCube m corner) 2)
        (F : Fin d → Point d → ℝ),
        (∀ i, MemLp (F i) (ENNReal.ofReal r)
          (volume.restrict (triadicOpenCube m corner))) →
        (∀ (z : PDE.Vec d) (s : ℝ), 0 < s →
          PDE.Gehring.GehringRH d 2 A B (cubeSquaredMagnitude m corner u.grad)
            (cubeSquaredMagnitude m corner F) z s) →
        MemLp (gradMagnitude u.grad) (ENNReal.ofReal r)
            (volume.restrict (triadicOpenCube m corner)) ∧
          (∀ i, MemLp (u.grad i) (ENNReal.ofReal r)
            (volume.restrict (triadicOpenCube m corner))) ∧
          normalizedPower m (triadicOpenCube m corner) r (gradMagnitude u.grad) ≤
            K * normalizedPower m (triadicOpenCube m corner) r (gradMagnitude F) := by
  obtain ⟨ε, hε, hεA, hr, hrt⟩ := exists_cube_gehring_exponent d ht hA
  refine ⟨2 * (1 + ε), hr, hrt,
    (ENNReal.ofReal (PDE.Gehring.gehringGlobalC d * B)) ^ (1 / 2 : ℝ),
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, ?_⟩
  intro m corner u F hF hrh
  obtain ⟨hu, hbound⟩ := cube_gradient_upgrade_of_gehringRH hd hA hB hε hεA
    m corner u F hF hrh
  refine ⟨hu, ?_, hbound⟩
  have hv : AEStronglyMeasurable (vectorAt u.grad)
      (volume.restrict (triadicOpenCube m corner)) :=
    (memLp_piLp_iff.mpr u.grad_memLp).aestronglyMeasurable
  have hvnorm : MemLp (fun x => ‖vectorAt u.grad x‖) (ENNReal.ofReal (2 * (1 + ε)))
      (volume.restrict (triadicOpenCube m corner)) := by
    simpa only [← gradMagnitude_eq_norm] using hu
  exact (memLp_piLp_iff.mp ((memLp_norm_iff hv).mp hvnorm))

end
end PercolationClusterHomogenization.Continuum
