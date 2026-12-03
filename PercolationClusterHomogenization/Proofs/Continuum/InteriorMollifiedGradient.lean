import PercolationClusterHomogenization.Proofs.Continuum.InteriorMollification
import PercolationClusterHomogenization.Proofs.Continuum.InteriorDifferentiatedEquation

/-!
# Harmonicity of the mollified weak gradient

The mollified original gradient is pointwise harmonic wherever the kernel fits.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- A coordinate derivative of a smooth harmonic function is harmonic. -/
theorem partialDeriv_laplacian_eq_zero {d : ℕ} {V : Set (Point d)}
    (hV : IsOpen V) (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlap : ∀ x ∈ V, (∑ i, partialDeriv i (partialDeriv i f) x) = 0)
    (j : Fin d) {x : Point d} (hx : x ∈ V) :
    (∑ i, partialDeriv i (partialDeriv i (partialDeriv j f)) x) = 0 := by
  have hs (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have ht (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i (partialDeriv i f)) :=
    ((hs i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have heq (i : Fin d) :
      partialDeriv i (partialDeriv i (partialDeriv j f)) x =
        partialDeriv j (partialDeriv i (partialDeriv i f)) x := by
    rw [show partialDeriv i (partialDeriv j f) = partialDeriv j (partialDeriv i f) by
      funext z
      exact partialDeriv_partialDeriv_comm f hf i j z]
    exact partialDeriv_partialDeriv_comm _ (hs i) i j x
  simp_rw [heq]
  have hsum : partialDeriv j (fun z => ∑ i, partialDeriv i (partialDeriv i f) z) x =
      ∑ i, partialDeriv j (partialDeriv i (partialDeriv i f)) x := by
    change fderiv ℝ (fun z => ∑ i, partialDeriv i (partialDeriv i f) z) x
      (Pi.single j 1) = ∑ i, fderiv ℝ (partialDeriv i (partialDeriv i f)) x (Pi.single j 1)
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun i => partialDeriv i (partialDeriv i f))
      (fun i _ => ((ht i).differentiable (by simp)) x)]
    simp only [sum_apply]
  rw [← hsum]
  have he : (fun z => ∑ i, partialDeriv i (partialDeriv i f) z) =ᶠ[𝓝 x]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hV.mem_nhds hx] with z hz
    exact hlap z hz
  change fderiv ℝ (fun z => ∑ i, partialDeriv i (partialDeriv i f) z) x
    (Pi.single j 1) = 0
  rw [he.fderiv_eq (𝕜 := ℝ)]
  simp

/-- Every mollified weak gradient coordinate has zero Laplacian on the inner set. -/
theorem IsScalarHarmonic.laplacian_mollified_gradient {d : ℕ} {U V : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (hV : IsOpen V)
    {a : ℝ} {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ)
    (hfit : ∀ x ∈ V, ∀ y, x - y ∈ tsupport ρ → y ∈ U)
    (j : Fin d) {x : Point d} (hx : x ∈ V) :
    (∑ i, partialDeriv i (partialDeriv i (interiorMollification U (v.grad j) ρ)) x) = 0 := by
  let f := interiorMollification U v.value ρ
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_interiorMollification hU hfinite v.value_memLp hρ hc
  have he (z : Point d) (hz : z ∈ V) :
      interiorMollification U (v.grad j) ρ =ᶠ[𝓝 z] partialDeriv j f := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact (v.partialDeriv_interiorMollification hU hfinite ρ hρ hc j w (hfit w hw)).symm
  have heq (i : Fin d) :
      partialDeriv i (partialDeriv i (interiorMollification U (v.grad j) ρ)) x =
        partialDeriv i (partialDeriv i (partialDeriv j f)) x := by
    have he' : partialDeriv i (interiorMollification U (v.grad j) ρ) =ᶠ[𝓝 x]
        partialDeriv i (partialDeriv j f) := by
      filter_upwards [hV.mem_nhds hx] with z hz
      exact congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1))
        ((he z hz).fderiv_eq (𝕜 := ℝ))
    exact congrArg (fun L : Point d →L[ℝ] ℝ => L (Pi.single i 1))
      (he'.fderiv_eq (𝕜 := ℝ))
  simp_rw [heq]
  apply partialDeriv_laplacian_eq_zero hV f hf _ j hx
  intro z hz
  exact hv.laplacian_interiorMollification hU hfinite hV ha ρ hρ hc hfit hz

/-- A smooth function with zero Laplacian satisfies the harmonic test identity. -/
theorem smooth_test_of_laplacian_eq_zero {d : ℕ} {V : Set (Point d)}
    (f : Point d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hlap : ∀ x ∈ V, (∑ i, partialDeriv i (partialDeriv i f) x) = 0)
    (φ : TestFunction V) :
    (∫ x in V, ∑ i, partialDeriv i f x * partialDeriv i φ.val x) = 0 := by
  have hs (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) :=
    (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have ht (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i φ.val) :=
    (φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hp (i : Fin d) : Integrable (fun x => partialDeriv i f x * partialDeriv i φ.val x) :=
    ((hs i).continuous.mul (ht i).continuous).integrable_of_hasCompactSupport
      ((φ.compact.fderiv_apply ℝ (Pi.single i 1)).mul_left)
  have hq (i : Fin d) : Integrable (fun x => partialDeriv i (partialDeriv i f) x * φ.val x) :=
    ((((hs i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport
        φ.compact.mul_left
  have hr (i : Fin d) : Integrable (fun x => partialDeriv i f x * φ.val x) :=
    ((hs i).continuous.mul φ.smooth.continuous).integrable_of_hasCompactSupport φ.compact.mul_left
  have hibp (i : Fin d) :
      (∫ x, partialDeriv i f x * partialDeriv i φ.val x) =
        -(∫ x, partialDeriv i (partialDeriv i f) x * φ.val x) := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hq i) (hp i) (hr i)
      (fun x _ => ((hs i).differentiable (by simp)) x)
      (fun x _ => (φ.smooth.differentiable (by simp)) x)
  have hleft : (∫ x in V, ∑ i, partialDeriv i f x * partialDeriv i φ.val x) =
      ∫ x, ∑ i, partialDeriv i f x * partialDeriv i φ.val x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz (i : Fin d) : partialDeriv i φ.val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht =>
        hx (φ.supported ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) ht)))
    simp only [hz, mul_zero, Finset.sum_const_zero]
  rw [hleft, integral_finsetSum Finset.univ (fun i _ => hp i)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib]
  rw [← integral_finsetSum Finset.univ (fun i _ => hq i)]
  have hz : (∫ x, ∑ i, partialDeriv i (partialDeriv i f) x * φ.val x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change (∑ i, partialDeriv i (partialDeriv i f) x * φ.val x) = (0 : ℝ)
    by_cases hx : x ∈ V
    · rw [← Finset.sum_mul, hlap x hx, zero_mul]
    · have hφ : φ.val x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.supported ht))
      simp only [hφ, mul_zero, Finset.sum_const_zero]
  rw [hz, neg_zero]

/-- The mollified original gradient satisfies the harmonic test identity on the inner set. -/
theorem IsScalarHarmonic.test_mollified_gradient {d : ℕ} {U V : Set (Point d)}
    (hU : MeasurableSet U) (hfinite : volume U ≠ ⊤) (hV : IsOpen V)
    {a : ℝ} {v : WeakW1 U 2} (hv : IsScalarHarmonic a v) (ha : a ≠ 0)
    (ρ : Point d → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hc : HasCompactSupport ρ)
    (hfit : ∀ x ∈ V, ∀ y, x - y ∈ tsupport ρ → y ∈ U)
    (j : Fin d) (φ : TestFunction V) :
    (∫ x in V, ∑ i, partialDeriv i (interiorMollification U (v.grad j) ρ) x *
      partialDeriv i φ.val x) = 0 := by
  apply smooth_test_of_laplacian_eq_zero _
    (contDiff_interiorMollification hU hfinite (v.grad_memLp j) hρ hc) _ φ
  intro x hx
  exact hv.laplacian_mollified_gradient hU hfinite hV ha ρ hρ hc hfit j hx

end
end PercolationClusterHomogenization.Continuum
