import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# The energy estimate for scalar constant coefficients

Testing the weak equation against the zero-trace difference gives the L² gradient estimate.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The Hilbert product of the coordinate L² gradient classes. -/
abbrev GradientL2 {d : ℕ} (U : Set (Point d)) :=
  PiLp 2 (fun _ : Fin d => Lp ℝ 2 (volume.restrict U))

/-- Project the gradient coordinates of an L² Sobolev graph. -/
def graphGradient {d : ℕ} {U : Set (Point d)} (w : H1Product U) : GradientL2 U :=
  WithLp.toLp 2 (fun i => w i.succ)

/-- The datum and solution have the same trace when their graph difference lies in the
closure of the compactly supported smooth graphs. -/
def SameTrace {d : ℕ} {U : Set (Point d)} (v f : WeakW1 U 2) : Prop :=
  graph v - graph f ∈ closure (Set.range (testGraph (U := U)))

/-- The scalar constant-coefficient equation against every zero-trace graph. -/
def IsScalarHarmonic {d : ℕ} {U : Set (Point d)} (a : ℝ) (v : WeakW1 U 2) : Prop :=
  ∀ w : H1Product U, w ∈ closure (Set.range (testGraph (U := U))) →
    a * inner ℝ (graphGradient (graph v)) (graphGradient w) = 0

/-- The gradient projection is additive on differences. -/
theorem graphGradient_sub {d : ℕ} {U : Set (Point d)} (v w : H1Product U) :
    graphGradient (v - w) = graphGradient v - graphGradient w := by
  ext i
  rfl

/-- Testing with `v - f` controls the solution gradient by the datum gradient. -/
theorem scalar_energy_estimate {d : ℕ} {U : Set (Point d)} {a : ℝ}
    (ha : 0 < a) (v f : WeakW1 U 2) (htrace : SameTrace v f)
    (hv : IsScalarHarmonic a v) :
    ‖graphGradient (graph v)‖ ≤ ‖graphGradient (graph f)‖ := by
  have h := hv (graph v - graph f) htrace
  rw [graphGradient_sub] at h
  have hzero : inner ℝ (graphGradient (graph v))
      (graphGradient (graph v) - graphGradient (graph f)) = 0 :=
    (mul_eq_zero.mp h).resolve_left (ne_of_gt ha)
  exact norm_le_of_inner_sub_eq_zero _ _ hzero

/-- A scalar L² class has squared norm equal to the integral of its square. -/
theorem l2_norm_sq {d : ℕ} {U : Set (Point d)}
    (w : Lp ℝ 2 (volume.restrict U)) :
    ‖w‖ ^ 2 = ∫ x in U, (w x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change w x * w x = (w x) ^ 2
    ring

/-- The squared gradient norm is the sum of the integrals of the coordinate squares. -/
theorem gradient_norm_sq_eq_integrals {d : ℕ} {U : Set (Point d)}
    (v : WeakW1 U 2) :
    ‖graphGradient (graph v)‖ ^ 2 = ∑ i, ∫ x in U, (v.grad i x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rw [l2_norm_sq]
  apply integral_congr_ae
  filter_upwards [(v.grad_memLp i).coeFn_toLp] with x hx
  change ((v.grad_memLp i).toLp (v.grad i)) x = v.grad i x at hx
  change (((v.grad_memLp i).toLp (v.grad i)) x) ^ 2 = (v.grad i x) ^ 2
  rw [hx]

end
end PercolationClusterHomogenization.Continuum
