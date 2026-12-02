import PercolationClusterHomogenization.Proofs.Continuum.ScalarEnergy
import PercolationClusterHomogenization.Proofs.Cluster.GeneralAhomIsotropic

/-!
# The homogenized Dirichlet equation

The weak equation for the percolation homogenized matrix reduces to the scalar equation.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation
open scoped ENNReal BigOperators Topology

noncomputable section

/-- Products of a graph coordinate with a weak gradient are integrable. -/
theorem graph_gradient_product_integrable {d : ℕ} {U : Set (Point d)}
    (v : WeakW1 U 2) (w : H1Product U) (i j : Fin d) :
    Integrable (fun x => (w i.succ) x * v.grad j x) (volume.restrict U) :=
  (Lp.memLp (w i.succ)).integrable_mul (v.grad_memLp j)

/-- The Hilbert gradient pairing is the sum of the literal coordinate integrals. -/
theorem graph_gradient_inner_eq_integrals {d : ℕ} {U : Set (Point d)}
    (v : WeakW1 U 2) (w : H1Product U) :
    inner ℝ (graphGradient (graph v)) (graphGradient w) =
      ∑ i, ∫ x in U, (w i.succ) x * v.grad i x := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(v.grad_memLp i).coeFn_toLp] with x hx
  change ((v.grad_memLp i).toLp (v.grad i)) x = v.grad i x at hx
  rw [Real.inner_apply]
  change ((v.grad_memLp i).toLp (v.grad i)) x * (w i.succ) x = _
  rw [hx, mul_comm]

/-- The literal weak equation, with graph coordinates represented by their L² functions. -/
def IsHomogenizedHarmonic {d : ℕ} {U : Set (Point d)} (prob : unitInterval)
    (v : WeakW1 U 2) : Prop :=
  ∀ w : H1Product U, w ∈ closure (Set.range (testGraph (U := U))) →
    (∫ x in U, ∑ i, (w i.succ) x *
      ∑ j, cubeAhom (d := d) prob i j * v.grad j x) = 0

/-- The literal matrix integrand is integrable for every graph test. -/
theorem homogenized_integrand_integrable {d : ℕ} {U : Set (Point d)}
    (prob : unitInterval) (v : WeakW1 U 2) (w : H1Product U) :
    Integrable (fun x => ∑ i, (w i.succ) x *
      ∑ j, cubeAhom (d := d) prob i j * v.grad j x) (volume.restrict U) := by
  apply integrable_finsetSum
  intro i _
  simp only [Finset.mul_sum]
  apply integrable_finsetSum
  intro j _
  have he : (fun x => (w i.succ) x * (cubeAhom (d := d) prob i j * v.grad j x)) =
      (fun x => cubeAhom (d := d) prob i j * ((w i.succ) x * v.grad j x)) := by
    funext x
    exact mul_left_comm _ _ _
  rw [he]
  exact (graph_gradient_product_integrable v w i j).const_mul _

/-- A supercritical homogenized weak solution solves the positive scalar equation. -/
theorem isScalarHarmonic_of_isHomogenizedHarmonic {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : LatticeProb.Percolation.criticalProbability d < (prob : ℝ))
    {U : Set (Point d)} (v : WeakW1 U 2) (hv : IsHomogenizedHarmonic prob v) :
    ∃ a : ℝ, 0 < a ∧ IsScalarHarmonic a v := by
  obtain ⟨a, ha, hA⟩ := exists_cubeAhom_eq_smul_one hd hpc
  refine ⟨a, ha, ?_⟩
  intro w hw
  have h := hv w hw
  rw [hA] at h
  have heq : (∫ x in U, ∑ i, (w i.succ) x *
      ∑ j, (a • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * v.grad j x) =
      a * ∑ i, ∫ x in U, (w i.succ) x * v.grad i x := by
    have hi : ∀ i, Integrable (fun x => (w i.succ) x * v.grad i x)
        (volume.restrict U) := fun i => graph_gradient_product_integrable v w i i
    rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    have hdiag (i : Fin d) :
        (∑ j : Fin d, if i = j then a * v.grad j x else 0) = a * v.grad i x := by
      classical
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ hji
        rw [if_neg (Ne.symm hji)]
      · simp
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, hdiag]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at h
  rwa [graph_gradient_inner_eq_integrals]

end
end PercolationClusterHomogenization.Continuum
