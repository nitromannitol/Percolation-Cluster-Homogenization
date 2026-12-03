import PercolationClusterHomogenization.Proofs.Continuum.WeakSobolev

/-!
# Extension by zero in scalar L²

The indicator construction gives an isometric linear embedding from the restricted
L² space into the ambient L² space. It applies to each coordinate of a Sobolev graph.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {U : Set (Point d)}

private def zeroExtendLpFun (hU : MeasurableSet U)
    (f : Lp ℝ 2 (volume.restrict U)) : Lp ℝ 2 (volume : Measure (Point d)) :=
  ((memLp_indicator_iff_restrict hU).2 (Lp.memLp f)).toLp (U.indicator f)

private theorem zeroExtendLpFun_ae (hU : MeasurableSet U)
    (f : Lp ℝ 2 (volume.restrict U)) :
    zeroExtendLpFun hU f =ᵐ[volume] U.indicator f :=
  MemLp.coeFn_toLp _

/-- Extension by zero from restricted L² to ambient L², preserving the norm. -/
def zeroExtendLp (hU : MeasurableSet U) :
    Lp ℝ 2 (volume.restrict U) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (Point d)) where
  toFun := zeroExtendLpFun hU
  map_add' f g := by
    apply Lp.ext
    have h := (ae_eq_restrict_iff_indicator_ae_eq hU).1 (Lp.coeFn_add f g)
    filter_upwards [zeroExtendLpFun_ae hU (f + g), zeroExtendLpFun_ae hU f,
      zeroExtendLpFun_ae hU g, Lp.coeFn_add (zeroExtendLpFun hU f) (zeroExtendLpFun hU g),
      h] with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at h₄ ⊢
    rw [h₁, h₄, h₂, h₃, h₅]
    exact congrFun (Set.indicator_add U f g) x
  map_smul' c f := by
    apply Lp.ext
    have h := (ae_eq_restrict_iff_indicator_ae_eq hU).1 (Lp.coeFn_smul c f)
    filter_upwards [zeroExtendLpFun_ae hU (c • f), zeroExtendLpFun_ae hU f,
      Lp.coeFn_smul c (zeroExtendLpFun hU f), h] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply, Pi.smul_apply] at h₃ ⊢
    rw [h₁, h₃, h₂, h₄]
    exact Set.indicator_const_smul_apply U c f x
  norm_map' f := by
    change ‖((memLp_indicator_iff_restrict hU).2 (Lp.memLp f)).toLp
      (U.indicator f)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU]
    exact (Lp.norm_def f).symm

/-- The extended L² class is represented by the indicator of any representative. -/
theorem zeroExtendLp_toLp (hU : MeasurableSet U) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    zeroExtendLp hU (hf.toLp f) =
      ((memLp_indicator_iff_restrict hU).2 hf).toLp (U.indicator f) := by
  apply Lp.ext
  refine (zeroExtendLpFun_ae hU _).trans ?_
  exact ((ae_eq_restrict_iff_indicator_ae_eq hU).1 (MemLp.coeFn_toLp hf)).trans
    (MemLp.coeFn_toLp _).symm

/-- A test function supported in the domain is unchanged by zero extension. -/
theorem zeroExtendLp_test (hU : MeasurableSet U) (φ : TestFunction U) :
    zeroExtendLp hU ((test_memLp φ).toLp φ.val) =
      ((φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact) :
        MemLp φ.val 2 volume).toLp φ.val := by
  rw [zeroExtendLp_toLp]
  apply MemLp.toLp_congr
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ U
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (φ.supported h))).symm

/-- Each coordinate derivative of a supported test is unchanged by zero extension. -/
theorem zeroExtendLp_test_partial (hU : MeasurableSet U) (φ : TestFunction U) (i : Fin d) :
    zeroExtendLp hU ((test_partial_memLp φ i).toLp (partialDeriv i φ.val)) =
      (((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        contDiff_const).continuous.memLp_of_hasCompactSupport
        (φ.compact.fderiv_apply ℝ (Pi.single i 1)) :
        MemLp (partialDeriv i φ.val) 2 volume).toLp (partialDeriv i φ.val) := by
  rw [zeroExtendLp_toLp]
  apply MemLp.toLp_congr
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ U
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport
      (fun h => hx (φ.supported ((tsupport_fderiv_apply_subset ℝ _) h)))).symm


/-- The product of ambient L² spaces for a value and its coordinate derivatives. -/
abbrev AmbientH1Product (d : ℕ) :=
  PiLp 2 (fun _ : Fin (d + 1) => Lp ℝ 2 (volume : Measure (Point d)))

/-- Coordinatewise zero extension of an L² Sobolev graph. -/
def zeroExtendH1Product (hU : MeasurableSet U) (v : H1Product U) :
    AmbientH1Product d :=
  WithLp.toLp 2 (fun i => zeroExtendLp hU (v i))

/-- Coordinatewise zero extension is continuous in the product topology. -/
theorem continuous_zeroExtendH1Product (hU : MeasurableSet U) :
    Continuous (zeroExtendH1Product hU) := by
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (zeroExtendLp hU).continuous.comp (PiLp.continuous_apply 2 _ i))

/-- A supported test defines the same test on the ambient space. -/
def TestFunction.toUniv (φ : TestFunction U) : TestFunction (Set.univ : Set (Point d)) :=
  ⟨φ.val, φ.smooth, φ.compact, Set.subset_univ _⟩

/-- The graph of a test in the ambient product of L² spaces. -/
def ambientTestGraph (φ : TestFunction (Set.univ : Set (Point d))) : AmbientH1Product d :=
  WithLp.toLp 2 (Fin.cons
    ((φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact).toLp φ.val)
    (fun i => (((φ.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiff_const).continuous.memLp_of_hasCompactSupport
      (φ.compact.fderiv_apply ℝ (Pi.single i 1))).toLp (partialDeriv i φ.val)))

/-- Zero extension carries supported test graphs to their ambient graphs. -/
theorem zeroExtendH1Product_testGraph (hU : MeasurableSet U) (φ : TestFunction U) :
    zeroExtendH1Product hU (testGraph φ) = ambientTestGraph φ.toUniv := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [zeroExtendH1Product, testGraph, ambientTestGraph, WithLp.ofLp_toLp,
      Fin.cons_zero, TestFunction.toUniv] using zeroExtendLp_test hU φ
  · simpa only [zeroExtendH1Product, testGraph, ambientTestGraph, WithLp.ofLp_toLp,
      Fin.cons_succ, TestFunction.toUniv] using zeroExtendLp_test_partial hU φ j

/-- Zero extension carries the supported graph closure into the ambient graph closure. -/
theorem zeroExtendH1Product_mem_closure (hU : MeasurableSet U) {v : H1Product U}
    (hv : v ∈ closure (Set.range (testGraph (U := U)))) :
    zeroExtendH1Product hU v ∈ closure (Set.range (ambientTestGraph (d := d))) := by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (continuous_zeroExtendH1Product hU) ⟨v, hv, rfl⟩)
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact ⟨φ.toUniv, (zeroExtendH1Product_testGraph hU φ).symm⟩

end
end PercolationClusterHomogenization.Continuum
