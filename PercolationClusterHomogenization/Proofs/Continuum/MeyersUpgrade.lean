import PercolationClusterHomogenization.Proofs.Continuum.DatumReduction
import PercolationClusterHomogenization.Proofs.Continuum.FiniteVolumeSobolev

/-!
# Higher-integrability upgrade from the cube Meyers estimate

The zero-trace difference and the datum give higher integrability of both the solution and
its weak gradient, provided the divergence-data cube estimate holds.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

/-- A divergence-data cube Meyers estimate upgrades the solution to a first-order graph,
with an exponent fixed uniformly before the scale and functions. -/
theorem solution_weakW1_of_cubeMeyers (d : ℕ) (a t : ℝ) (ht : 2 < t)
    (hm : CubeDivergenceMeyers d a t) :
    ∃ r : ℝ, 2 < r ∧ r < t ∧
      ∀ (m : ℕ) (corner : Point d) (v : WeakW1 (triadicOpenCube m corner) 2)
        (f : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal t)),
        let f2 := weakW1_mono_exponent f (by
          simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ t from ht.le))
        SameTrace v f2 → IsScalarHarmonic a v →
        ∃ w : WeakW1 (triadicOpenCube m corner) (ENNReal.ofReal r),
          w.value = v.value ∧ w.grad = v.grad := by
  obtain ⟨r, hr2, hrt, K, _, hestimate⟩ := hm
  refine ⟨r, hr2, hrt, ?_⟩
  intro m corner v f f2 htrace hv
  letI := isFiniteMeasure_triadicOpenCube m corner
  have hrt' : ENNReal.ofReal r ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hrt.le
  have hfval : MemLp f.value (ENNReal.ofReal r) (volume.restrict (triadicOpenCube m corner)) :=
    f.value_memLp.mono_exponent hrt'
  have hfgrad (i : Fin d) : MemLp (f.grad i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := (f.grad_memLp i).mono_exponent hrt'
  have hforce : ∀ i, MemLp (datumForce a f2 i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := by
    intro i
    exact (hfgrad i).const_smul (-a)
  obtain ⟨huv, hug, _⟩ := hestimate m corner (v.sub f2) (datumForce a f2)
    (datumForce_memLp a f2) (hasZeroTrace_sub v f2 htrace) (scalar_forced_sub v f2 hv) hforce
  have hvval : MemLp v.value (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := by
    have h := huv.add hfval
    change MemLp ((v.value - f.value) + f.value) _ _ at h
    simpa only [sub_add_cancel] using h
  have hvgrad (i : Fin d) : MemLp (v.grad i) (ENNReal.ofReal r)
      (volume.restrict (triadicOpenCube m corner)) := by
    have h := (hug i).add (hfgrad i)
    change MemLp ((v.grad i - f.grad i) + f.grad i) _ _ at h
    simpa only [sub_add_cancel] using h
  exact ⟨⟨v.value, v.grad, hvval, hvgrad, v.weak_grad⟩, rfl, rfl⟩

end PercolationClusterHomogenization.Continuum
