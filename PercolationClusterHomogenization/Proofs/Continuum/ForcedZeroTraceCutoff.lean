import PercolationClusterHomogenization.Proofs.Continuum.ZeroTraceCutoff

/-!
# Cutoff tests of zero-trace forced solutions

The squared cutoff times the solution is an admissible test, yielding the
literal localized identity with its independent divergence datum.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The squared-cutoff test identity, including integrability of its integrand. -/
theorem isScalarForced_sq_cutoff_test {d : ℕ} {U : Set (Point d)}
    (u : WeakW1 U 2) (F : Fin d → Point d → ℝ)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict U))
    (htrace : HasZeroTrace u) (hu : IsScalarForced 1 u F hF)
    (η : Point d → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη₂ : MemLp (η * η) ∞ (volume.restrict U))
    (hη₂' : ∀ i, MemLp (partialDeriv i (η * η)) ∞ (volume.restrict U)) :
    Integrable (fun x => ∑ i, (u.grad i x - F i x) *
      (η x ^ 2 * u.grad i x + 2 * η x * u.value x * partialDeriv i η x))
      (volume.restrict U) ∧
    (∫ x in U, ∑ i, (u.grad i x - F i x) *
      (η x ^ 2 * u.grad i x + 2 * η x * u.value x * partialDeriv i η x)) = 0 := by
  let w := cutoffH1Product (η * η) hη₂ hη₂' (graph u)
  have hw : w ∈ closure (Set.range (testGraph (U := U))) :=
    cutoffH1Product_mem_closure (η * η) hη₂ hη₂' (hη.mul hη) htrace
  have hrep (i : Fin d) : (w i.succ) =ᵐ[volume.restrict U] fun x =>
      η x ^ 2 * u.grad i x + 2 * η x * u.value x * partialDeriv i η x := by
    change (boundedMulLp (η * η) hη₂ ((u.grad_memLp i).toLp (u.grad i)) +
      boundedMulLp (partialDeriv i (η * η)) (hη₂' i) (u.value_memLp.toLp u.value)) =ᵐ[_] _
    filter_upwards [boundedMulLp_ae (η * η) hη₂ ((u.grad_memLp i).toLp (u.grad i)),
      boundedMulLp_ae (partialDeriv i (η * η)) (hη₂' i) (u.value_memLp.toLp u.value),
      Lp.coeFn_add (boundedMulLp (η * η) hη₂ ((u.grad_memLp i).toLp (u.grad i)))
        (boundedMulLp (partialDeriv i (η * η)) (hη₂' i) (u.value_memLp.toLp u.value)),
      (u.grad_memLp i).coeFn_toLp, u.value_memLp.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at h₃
    rw [h₃, h₁, h₂, h₄, h₅]
    have hd : partialDeriv i (η * η) x = 2 * η x * partialDeriv i η x := by
      change fderiv ℝ (η * η) x (Pi.single i 1) = _
      rw [fderiv_mul (hη.differentiable (by simp) x) (hη.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
      ring
    rw [hd]
    simp only [Pi.mul_apply]
    ring
  have hint (i : Fin d) : Integrable (fun x => (u.grad i x - F i x) *
      (w i.succ) x) (volume.restrict U) :=
    ((u.grad_memLp i).sub (hF i)).integrable_mul (Lp.memLp (w i.succ))
  have hpair (G : Fin d → Point d → ℝ)
      (hG : ∀ i, MemLp (G i) 2 (volume.restrict U)) :
      inner ℝ (forcingGraph G hG) (graphGradient w) =
        ∑ i, ∫ x in U, G i x * (w i.succ) x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hG i).coeFn_toLp] with x hx
    change ((hG i).toLp (G i)) x = G i x at hx
    rw [Real.inner_apply]
    change ((hG i).toLp (G i)) x * (w i.succ) x = _
    rw [hx]
  have h := hu w hw
  simp only [one_mul] at h
  change inner ℝ (forcingGraph u.grad u.grad_memLp) (graphGradient w) =
    inner ℝ (forcingGraph F hF) (graphGradient w) at h
  rw [hpair, hpair] at h
  have hz : (∫ x in U, ∑ i, (u.grad i x - F i x) * (w i.succ) x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    have hsub (i : Fin d) :
        (∫ x in U, (u.grad i x - F i x) * (w i.succ) x) =
          (∫ x in U, u.grad i x * (w i.succ) x) -
            (∫ x in U, F i x * (w i.succ) x) := by
      simp_rw [sub_mul]
      exact integral_sub (f := fun x => u.grad i x * (w i.succ) x)
        (g := fun x => F i x * (w i.succ) x)
        ((u.grad_memLp i).integrable_mul (Lp.memLp (w i.succ)))
        ((hF i).integrable_mul (Lp.memLp (w i.succ)))
    simp_rw [hsub, Finset.sum_sub_distrib, h, sub_self]
  have heq : (fun x => ∑ i, (u.grad i x - F i x) * (w i.succ) x) =ᵐ[volume.restrict U]
      (fun x => ∑ i, (u.grad i x - F i x) *
        (η x ^ 2 * u.grad i x + 2 * η x * u.value x * partialDeriv i η x)) := by
    filter_upwards [Filter.eventually_all.2 hrep] with x hx
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i]
  exact ⟨(integrable_finsetSum _ (fun i _ => hint i)).congr heq, (integral_congr_ae heq).symm.trans hz⟩

end
end PercolationClusterHomogenization.Continuum
