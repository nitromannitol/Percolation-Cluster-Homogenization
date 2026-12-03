import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Sobolev bounds on zero-trace graphs

A uniform bound on smooth test graphs passes to the value of a zero-trace graph.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Filter
open scoped ENNReal Topology

/-- A bound on the values of test graphs passes to any graph in their closure. -/
theorem WeakW1.memLp_of_testGraph_bound {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (hu : HasZeroTrace u) (q : ℝ≥0∞) (C : ℝ≥0∞)
    (hC : C ≠ ∞)
    (hbound : ∀ φ : TestFunction U,
      eLpNorm φ.val q (volume.restrict U) ≤ C * ENNReal.ofReal ‖testGraph φ‖) :
    MemLp u.value q (volume.restrict U) := by
  classical
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  choose φ hφ using hv
  have hlimφ : Tendsto (fun n => testGraph (φ n)) atTop (𝓝 (graph u)) := by
    simpa only [hφ] using hlim
  have hvalue : Tendsto (fun n => (test_memLp (φ n)).toLp (φ n).val) atTop
      (𝓝 (u.value_memLp.toLp u.value)) := by
    simpa only [testGraph, graph, Function.comp_def, WithLp.ofLp_toLp, Fin.cons_zero] using
      ((PiLp.continuous_apply 2 _ 0).tendsto (graph u)).comp hlimφ
  have hmeasure : TendstoInMeasure (volume.restrict U) (fun n => (φ n).val) atTop u.value := by
    apply TendstoInMeasure.congr (fun n => MemLp.coeFn_toLp (test_memLp (φ n)))
      (MemLp.coeFn_toLp u.value_memLp)
    exact tendstoInMeasure_of_tendsto_Lp hvalue
  have hnorm : ∀ᶠ n in atTop, ‖testGraph (φ n)‖ ≤ ‖graph u‖ + 1 := by
    have ht := (continuous_norm.tendsto (graph u)).comp hlimφ
    exact (ht.eventually (gt_mem_nhds (by linarith : ‖graph u‖ < ‖graph u‖ + 1))).mono
      (fun _ hn => le_of_lt hn)
  have hbound' : ∀ᶠ n in atTop, eLpNorm (φ n).val q (volume.restrict U) ≤
      C * ENNReal.ofReal (‖graph u‖ + 1) := by
    filter_upwards [hnorm] with n hn
    exact (hbound (φ n)).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hn) C)
  refine ⟨u.value_memLp.aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt
    (eLpNorm_le_of_tendstoInMeasure hbound' hmeasure
      (fun n => (test_memLp (φ n)).aestronglyMeasurable))
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC) ENNReal.ofReal_lt_top)

end PercolationClusterHomogenization.Continuum
