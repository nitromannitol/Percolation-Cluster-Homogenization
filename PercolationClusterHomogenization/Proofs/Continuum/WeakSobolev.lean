import Mathlib

/-!
# Weak Sobolev graphs on Euclidean coordinate space

Distributional derivatives are represented explicitly. The zero-trace graph is the closure
of the graphs of compactly supported smooth functions in the product of scalar L² spaces.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ

/-- A smooth test with compact support contained in the domain. -/
structure TestFunction {d : ℕ} (U : Set (Point d)) where
  val : Point d → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) val
  compact : HasCompactSupport val
  supported : tsupport val ⊆ U

/-- Coordinate derivative of a smooth function. -/
def partialDeriv {d : ℕ} (i : Fin d) (f : Point d → ℝ) (x : Point d) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- A distributional derivative, including integrability of both test products. -/
def IsWeakPartial {d : ℕ} (U : Set (Point d)) (u g : Point d → ℝ) (i : Fin d) : Prop :=
  ∀ φ : TestFunction U,
    Integrable (fun x => u x * partialDeriv i φ.val x) (volume.restrict U) ∧
    Integrable (fun x => g x * φ.val x) (volume.restrict U) ∧
    (∫ x in U, u x * partialDeriv i φ.val x) = -(∫ x in U, g x * φ.val x)

/-- A first-order weak Sobolev graph with function and all derivatives in `Lᵖ`. -/
structure WeakW1 {d : ℕ} (U : Set (Point d)) (p : ℝ≥0∞) where
  value : Point d → ℝ
  grad : Fin d → Point d → ℝ
  value_memLp : MemLp value p (volume.restrict U)
  grad_memLp : ∀ i, MemLp (grad i) p (volume.restrict U)
  weak_grad : ∀ i, IsWeakPartial U value (grad i) i

/-- The product space used for the zero-trace closure. -/
abbrev H1Product {d : ℕ} (U : Set (Point d)) :=
  PiLp 2 (fun _ : Fin (d + 1) => Lp ℝ 2 (volume.restrict U))

/-- A test and each of its coordinate derivatives lie in `L²` on the domain. -/
theorem test_memLp {d : ℕ} {U : Set (Point d)} (φ : TestFunction U) :
    MemLp φ.val 2 (volume.restrict U) :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact).mono_measure
    Measure.restrict_le_self

/-- Coordinate derivatives of a smooth compactly supported test are square integrable. -/
theorem test_partial_memLp {d : ℕ} {U : Set (Point d)} (φ : TestFunction U) (i : Fin d) :
    MemLp (partialDeriv i φ.val) 2 (volume.restrict U) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ.val) :=
    (φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hc : HasCompactSupport (partialDeriv i φ.val) :=
    φ.compact.fderiv_apply ℝ (Pi.single i 1)
  exact (hs.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self

/-- The L² graph of a test function. -/
def testGraph {d : ℕ} {U : Set (Point d)} (φ : TestFunction U) : H1Product U :=
  WithLp.toLp 2 (Fin.cons ((test_memLp φ).toLp φ.val)
    (fun i => (test_partial_memLp φ i).toLp (partialDeriv i φ.val)))

/-- The L² graph represented by a first-order Sobolev graph. -/
def graph {d : ℕ} {U : Set (Point d)} (u : WeakW1 U 2) : H1Product U :=
  WithLp.toLp 2 (Fin.cons (u.value_memLp.toLp u.value)
    (fun i => (u.grad_memLp i).toLp (u.grad i)))

/-- Zero trace means membership in the closure of supported smooth graphs. -/
def HasZeroTrace {d : ℕ} {U : Set (Point d)} (u : WeakW1 U 2) : Prop :=
  graph u ∈ closure (Set.range (testGraph (U := U)))

/-- A Hessian consists of actual weak derivatives of all gradient coordinates. -/
structure WeakH2 {d : ℕ} (U : Set (Point d)) (u : WeakW1 U 2) where
  hess : Fin d → Fin d → Point d → ℝ
  hess_memLp : ∀ i j, MemLp (hess i j) 2 (volume.restrict U)
  weak_hess : ∀ i j, IsWeakPartial U (u.grad i) (hess i j) j

/-- Euclidean gradient magnitude in coordinate notation. -/
def gradMagnitude {d : ℕ} (g : Fin d → Point d → ℝ) (x : Point d) : ℝ :=
  Real.sqrt (∑ i, (g i x) ^ 2)

/-- Frobenius magnitude of a coordinate Hessian. -/
def hessMagnitude {d : ℕ} (h : Fin d → Fin d → Point d → ℝ) (x : Point d) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (h i j x) ^ 2)

/-- The open cube of side `3^m - 1` based at `a`. -/
def triadicOpenCube {d : ℕ} (m : ℕ) (a : Point d) : Set (Point d) :=
  {x | ∀ i, a i < x i ∧ x i < a i + ((3 : ℝ) ^ m - 1)}

/-- The volume normalization used for both the outer and inner integrals. -/
def cubeNormalization (d m : ℕ) : ℝ≥0∞ := (3 : ℝ≥0∞) ^ (d * m)

/-- Normalized integral power, valued in `ℝ≥0∞` to avoid undefined integrals. -/
def normalizedPower {d : ℕ} (m : ℕ) (U : Set (Point d))
    (p : ℝ) (g : Point d → ℝ) : ℝ≥0∞ :=
  ((cubeNormalization d m)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (|g x| ^ p)) ^ (1 / p)

/-- The elementary energy comparison obtained by testing a scalar harmonic equation
with the difference between solution and datum. -/
theorem norm_le_of_inner_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v f : E) (h : inner ℝ v (v - f) = 0) : ‖v‖ ≤ ‖f‖ := by
  have heq : ‖v‖ ^ 2 = inner ℝ v f := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hcs : inner ℝ v f ≤ ‖v‖ * ‖f‖ := real_inner_le_norm v f
  have hv := norm_nonneg v
  have hf := norm_nonneg f
  nlinarith

end
end PercolationClusterHomogenization.Continuum
