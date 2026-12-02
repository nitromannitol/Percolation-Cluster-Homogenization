import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Algebra of weak Sobolev graphs

Subtracting weak Sobolev functions subtracts their distributional derivatives.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The difference of two weak first-order Sobolev graphs. -/
def WeakW1.sub {d : ℕ} {U : Set (Point d)} {p : ℝ≥0∞} (v f : WeakW1 U p) :
    WeakW1 U p where
  value := v.value - f.value
  grad := fun i => v.grad i - f.grad i
  value_memLp := v.value_memLp.sub f.value_memLp
  grad_memLp := fun i => (v.grad_memLp i).sub (f.grad_memLp i)
  weak_grad := by
    intro i φ
    obtain ⟨hvl, hvr, hvi⟩ := v.weak_grad i φ
    obtain ⟨hfl, hfr, hfi⟩ := f.weak_grad i φ
    constructor
    · have h := hvl.sub hfl
      change Integrable (fun x => v.value x * partialDeriv i φ.val x -
        f.value x * partialDeriv i φ.val x) (volume.restrict U) at h
      simpa only [Pi.sub_apply, sub_mul] using h
    constructor
    · have h := hvr.sub hfr
      change Integrable (fun x => v.grad i x * φ.val x - f.grad i x * φ.val x)
        (volume.restrict U) at h
      simpa only [Pi.sub_apply, sub_mul] using h
    · simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub hvl hfl, integral_sub hvr hfr, hvi, hfi]
      ring

/-- The L² graph of a difference is the difference of the L² graphs. -/
theorem graph_sub {d : ℕ} {U : Set (Point d)} (v f : WeakW1 U 2) :
    graph (v.sub f) = graph v - graph f := by
  rw [WithLp.ext_iff]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact MemLp.toLp_sub v.value_memLp f.value_memLp
  · exact MemLp.toLp_sub (v.grad_memLp j) (f.grad_memLp j)

end
end PercolationClusterHomogenization.Continuum
