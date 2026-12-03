import PercolationClusterHomogenization.Proofs.Continuum.InteriorHessianAssembly
import PercolationClusterHomogenization.Proofs.Continuum.NormalizedEnergy

/-!
# Energy of a weak Hessian

The squared Frobenius magnitude is the sum of the squared coordinate energies.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

/-- The squared Frobenius magnitude of a weak Hessian is integrable. -/
theorem integrable_hessMagnitude_sq {d : ℕ} {U : Set (Point d)} {w : WeakW1 U 2}
    (h : WeakH2 U w) :
    Integrable (fun x => (hessMagnitude h.hess x) ^ 2) (volume.restrict U) := by
  have hi (j i : Fin d) : Integrable (fun x => h.hess j i x ^ 2) (volume.restrict U) :=
    (h.hess_memLp j i).integrable_sq
  have heq : (fun x => (hessMagnitude h.hess x) ^ 2) =
      (fun x => ∑ j, ∑ i, (h.hess j i x) ^ 2) := by
    funext x
    exact Real.sq_sqrt (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => sq_nonneg (h.hess j i x))
  rw [heq]
  exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hi j i))

/-- The Hessian energy is the sum of its coordinate L² norms squared. -/
theorem integral_hessMagnitude_sq {d : ℕ} {U : Set (Point d)} {w : WeakW1 U 2}
    (h : WeakH2 U w) :
    (∫ x in U, (hessMagnitude h.hess x) ^ 2) =
      ∑ j, ∑ i, ‖(h.hess_memLp j i).toLp (h.hess j i)‖ ^ 2 := by
  have hi (j i : Fin d) : Integrable (fun x => h.hess j i x ^ 2) (volume.restrict U) :=
    (h.hess_memLp j i).integrable_sq
  calc
    _ = ∫ x in U, ∑ j, ∑ i, h.hess j i x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact Real.sq_sqrt (Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg (h.hess j i x))
    _ = ∑ j, ∑ i, ∫ x in U, h.hess j i x ^ 2 := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hi j i))]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ (fun i _ => hi j i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [l2_norm_sq]
      apply integral_congr_ae
      filter_upwards [(h.hess_memLp j i).coeFn_toLp] with x hx
      rw [hx]

end PercolationClusterHomogenization.Continuum
