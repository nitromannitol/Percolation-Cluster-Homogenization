import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth cutoffs for cubes

A product of one-dimensional transitions gives a smooth function with a plateau
on a cube and support within a prescribed larger cube.
-/

namespace PercolationClusterHomogenization.Continuum

open Set
open scoped BigOperators Topology

noncomputable section

/-- A smooth product cutoff for a cube with transition width half of `r`. -/
def smoothCubeCutoff {d : ℕ} (b : Point d) (t r : ℝ) (x : Point d) : ℝ :=
  ∏ i : Fin d, Real.smoothTransition (1 + 2 * (x i - b i) / r) *
    Real.smoothTransition (1 + 2 * (b i + t - x i) / r)

/-- The cube cutoff is infinitely differentiable. -/
theorem smoothCubeCutoff_smooth {d : ℕ} (b : Point d) (t r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCubeCutoff b t r) := by
  unfold smoothCubeCutoff
  apply contDiff_prod
  intro i _
  fun_prop

/-- The cube cutoff takes values between zero and one. -/
theorem smoothCubeCutoff_mem_Icc {d : ℕ} (b : Point d) (t r : ℝ) (x : Point d) :
    smoothCubeCutoff b t r x ∈ Icc (0 : ℝ) 1 := by
  unfold smoothCubeCutoff
  have hnonneg (i : Fin d) : 0 ≤ Real.smoothTransition (1 + 2 * (x i - b i) / r) *
      Real.smoothTransition (1 + 2 * (b i + t - x i) / r) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  constructor
  · exact Finset.prod_nonneg fun i _ => hnonneg i
  · apply Finset.prod_le_one (fun i _ => hnonneg i)
    intro i _
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

/-- The cutoff is one on the original cube. -/
theorem smoothCubeCutoff_eq_one {d : ℕ} {b x : Point d} {t r : ℝ}
    (hr : 0 < r) (hx : x ∈ openCube b t) : smoothCubeCutoff b t r x = 1 := by
  unfold smoothCubeCutoff
  apply Finset.prod_eq_one
  intro i _
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · have := (hx i).2
    have : 0 ≤ 2 * (b i + t - x i) / r := div_nonneg (by linarith) hr.le
    linarith
  · have := (hx i).1
    have : 0 ≤ 2 * (x i - b i) / r := div_nonneg (by linarith) hr.le
    linarith

/-- The support is contained in a closed cube with half the prescribed margin. -/
theorem tsupport_smoothCubeCutoff_subset {d : ℕ} (b : Point d) (t : ℝ) {r : ℝ}
    (hr : 0 < r) :
    tsupport (smoothCubeCutoff b t r) ⊆
      Set.pi Set.univ (fun i => Icc (b i - r / 2) (b i + t + r / 2)) := by
  apply closure_minimal
  · intro x hx i _
    have hne : smoothCubeCutoff b t r x ≠ 0 := hx
    have hl : Real.smoothTransition (1 + 2 * (x i - b i) / r) ≠ 0 := by
      intro hz
      apply hne
      unfold smoothCubeCutoff
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_mul])
    have hu : Real.smoothTransition (1 + 2 * (b i + t - x i) / r) ≠ 0 := by
      intro hz
      apply hne
      unfold smoothCubeCutoff
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, mul_zero])
    have hl' : 0 < 1 + 2 * (x i - b i) / r :=
      lt_of_not_ge (fun h => hl (Real.smoothTransition.zero_of_nonpos h))
    have hu' : 0 < 1 + 2 * (b i + t - x i) / r :=
      lt_of_not_ge (fun h => hu (Real.smoothTransition.zero_of_nonpos h))
    have hl'' := (lt_div_iff₀ hr).mp (show -1 < 2 * (x i - b i) / r by linarith)
    have hu'' := (lt_div_iff₀ hr).mp (show -1 < 2 * (b i + t - x i) / r by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact (isCompact_univ_pi fun _ => isCompact_Icc).isClosed

/-- The derivative of the standard smooth transition has a global bound. -/
theorem exists_smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hz (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) :
      deriv Real.smoothTransition x = 0 := by
    by_cases hl : x < 0
    · have he : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hl] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq, deriv_const]
    · have hu : 1 < x := by
        have h0 : 0 ≤ x := le_of_not_gt hl
        have h1 : ¬ x ≤ 1 := fun h => hx ⟨h0, h⟩
        exact lt_of_not_ge h1
      have he : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hu] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      isClosed_closure
    apply closure_minimal
    · intro x hx
      by_contra h
      exact hx (hz x h)
    · exact isClosed_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro x
  simpa only [Real.norm_eq_abs] using hC x

/-- The cube cutoff is a test function on the expanded cube. -/
def smoothCubeTest {d : ℕ} (b : Point d) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    TestFunction (openCube (fun i => b i - r) (t + 2 * r)) where
  val := smoothCubeCutoff b t r
  smooth := smoothCubeCutoff_smooth b t r
  compact := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    isClosed_closure (tsupport_smoothCubeCutoff_subset b t hr)
  supported := by
    intro x hx i
    have hi := tsupport_smoothCubeCutoff_subset b t hr hx i (Set.mem_univ i)
    change b i - r < x i ∧ x i < (b i - r) + (t + 2 * r)
    constructor <;> linarith [hi.1, hi.2]

end
end PercolationClusterHomogenization.Continuum
