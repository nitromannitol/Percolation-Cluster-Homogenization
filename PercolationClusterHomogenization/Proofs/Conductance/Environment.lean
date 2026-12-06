import PercolationClusterHomogenization.Proofs.Conductance.Occupation
import LatticeProb.Prob.Percolation.LatticeBondCritical

/-!
# Environments with conductances in `{0} ∪ [λ, 1]` and their law

Armstrong and Dario fix `λ ∈ (0, 1]` and take the coefficient fields `Ω = ({0} ∪ [λ, 1])^{𝔹_d}`
(AD18.tex:254), with the product law `P = P₀^{𝔹_d}` of a law `P₀` of one conductance carried by
`{0} ∪ [λ, 1]` (AD18.tex:259); an edge `e` is occupied when `a(e) > 0` (AD18.tex:267). Here
`Environment d lam` is `Ω`, with `λ ∈ (0, 1]` in the type of `lam`; `conductanceLaw` is `P₀` as a
law on its values and `environmentLaw` is the product law on `Ω`. Its image in `ℝ^{𝔹_d}` is the
product of copies of `P₀` (`environmentLaw_map_toReal`), and the occupied edges `openEdges a` have
the Bernoulli bond law of parameter `𝔭 = P₀[a(e) ≠ 0]` (`environmentLaw_map_openEdges`), so bounds
`O_s` and almost sure statements about the occupied edges transfer to `P`. `SourceAssumptions`
collects the standing assumptions besides `λ ∈ (0, 1]` (AD18.tex:254–262).
-/

open MeasureTheory ProbabilityTheory LatticeProb.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- AD18.tex:254: the coefficient fields `Ω = ({0} ∪ [λ, 1])^{𝔹_d}` for `λ ∈ (0, 1]`;
`(a e : ℝ)` is the conductance of the edge `e`. -/
abbrev Environment (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) : Type :=
  Bond d → ↥(conductanceValues lam)

/-- The conductances of an environment as a real field on the edges. -/
def Environment.toReal (a : Environment d lam) : Bond d → ℝ := fun e => (a e : ℝ)

/-- AD18.tex:267: the configuration of occupied edges; `e` is occupied when `a(e) > 0`. -/
noncomputable def openEdges (a : Environment d lam) : Configuration d :=
  fun e => decide (0 < (a e : ℝ))

/-- The set of conductance values `{0} ∪ [λ, 1]` is measurable. -/
theorem measurableSet_conductanceValues (lam : Set.Ioc (0 : ℝ) 1) :
    MeasurableSet (conductanceValues lam) :=
  (measurableSet_singleton 0).union measurableSet_Icc

/-- The restriction of a law carried by the conductance values is a probability measure. -/
theorem isProbabilityMeasure_comap_val {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    IsProbabilityMeasure
      ((P₀ : Measure ℝ).comap (Subtype.val : ↥(conductanceValues lam) → ℝ)) := by
  constructor
  rw [comap_subtype_coe_apply (measurableSet_conductanceValues lam), Set.image_univ,
    Subtype.range_coe]
  exact (prob_compl_eq_zero_iff (measurableSet_conductanceValues lam)).1 hP₀

/-- AD18.tex:259: the law `P₀` of one conductance, as a law on its values `{0} ∪ [λ, 1]`. -/
noncomputable def conductanceLaw (lam : Set.Ioc (0 : ℝ) 1) (P₀ : ProbabilityMeasure ℝ)
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    ProbabilityMeasure ↥(conductanceValues lam) :=
  ⟨(P₀ : Measure ℝ).comap Subtype.val, isProbabilityMeasure_comap_val hP₀⟩

/-- The conductance law maps to the original law under the inclusion in `ℝ`. -/
theorem map_val_conductanceLaw {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    ((conductanceLaw lam P₀ hP₀ : ProbabilityMeasure ↥(conductanceValues lam)) :
      Measure ↥(conductanceValues lam)).map Subtype.val = (P₀ : Measure ℝ) := by
  change ((P₀ : Measure ℝ).comap Subtype.val).map Subtype.val = (P₀ : Measure ℝ)
  rw [map_comap_subtype_coe (measurableSet_conductanceValues lam)]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hP₀)

/-- AD18.tex:259: the law `P = P₀^{𝔹_d}` on `Ω`, the product of copies of `conductanceLaw`. -/
noncomputable def environmentLaw (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (P₀ : ProbabilityMeasure ℝ)
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) : Measure (Environment d lam) :=
  Measure.infinitePi fun _ : Bond d =>
    ((conductanceLaw lam P₀ hP₀ : ProbabilityMeasure ↥(conductanceValues lam)) :
      Measure ↥(conductanceValues lam))

/-- The law of the environment is a probability measure. -/
instance isProbabilityMeasure_environmentLaw {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    IsProbabilityMeasure (environmentLaw d lam P₀ hP₀) := by
  unfold environmentLaw
  infer_instance

/-- The map from environments to real conductances is measurable. -/
theorem measurable_toReal : Measurable (Environment.toReal (d := d) (lam := lam)) :=
  measurable_pi_lambda _ fun e => measurable_subtype_coe.comp (measurable_pi_apply e)

/-- The real conductances of the environment are distributed as the product law of `P₀`. -/
theorem environmentLaw_map_toReal {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    (environmentLaw d lam P₀ hP₀).map Environment.toReal =
      Measure.infinitePi fun _ : Bond d => (P₀ : Measure ℝ) := by
  have h := Measure.infinitePi_map_pi
    (μ := fun _ : Bond d =>
      ((conductanceLaw lam P₀ hP₀ : ProbabilityMeasure ↥(conductanceValues lam)) :
        Measure ↥(conductanceValues lam)))
    (f := fun _ (x : ↥(conductanceValues lam)) => (x : ℝ)) (fun _ => measurable_subtype_coe)
  refine h.trans ?_
  congr 1
  funext e
  exact map_val_conductanceLaw hP₀

/-- The occupation map `a ↦ openEdges a` is measurable. -/
theorem measurable_openEdges : Measurable (openEdges (d := d) (lam := lam)) :=
  (measurable_occupation (d := d)).comp measurable_toReal

/-- The open edges of the environment are distributed as the Bernoulli bond law of parameter `𝔭`. -/
theorem environmentLaw_map_openEdges {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    (environmentLaw d lam P₀ hP₀).map openEdges = latticeBondLaw d (openProbability P₀) := by
  have h : (openEdges : Environment d lam → Configuration d) =
      (fun (b : Bond d → ℝ) (e : Bond d) => decide (0 < b e)) ∘ Environment.toReal := rfl
  rw [h, ← Measure.map_map (measurable_occupation (d := d))
    (measurable_toReal (d := d) (lam := lam)), environmentLaw_map_toReal hP₀,
    infinitePi_map_occupation hP₀]

/-- A bound `O_s(θ)` for the Bernoulli bond law transfers to the law of the environment. -/
theorem IsOsBond.comp_openEdges {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {X : Configuration d → ℝ}
    (hX : Measurable X) {s θ : ℝ} (h : IsOsBond d (openProbability P₀) X s θ) :
    IsOs (environmentLaw d lam P₀ hP₀) (fun a => X (openEdges a)) s θ := by
  refine IsOs.of_map measurable_openEdges hX ?_
  rw [environmentLaw_map_openEdges hP₀]
  exact (isOs_latticeBondLaw_iff _ _ _ _).2 h

/-- An almost sure statement for the Bernoulli bond law transfers to the open edges of the
environment. -/
theorem ae_openEdges {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {p : Configuration d → Prop}
    (h : ∀ᵐ ω ∂latticeBondLaw d (openProbability P₀), p ω) :
    ∀ᵐ a ∂environmentLaw d lam P₀ hP₀, p (openEdges a) := by
  rw [← environmentLaw_map_openEdges hP₀] at h
  exact ae_of_ae_map measurable_openEdges.aemeasurable h

/-- AD18.tex:254–262: the standing assumptions besides `λ ∈ (0, 1]` (which is in the type of
`lam`): `d ≥ 2`, `P₀` carried by `{0} ∪ [λ, 1]` and `𝔭 = P₀[a(e) ≠ 0] > 𝔭_c(d)`. -/
structure SourceAssumptions (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (P₀ : ProbabilityMeasure ℝ) : Prop where
  two_le : 2 ≤ d
  carried : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0
  supercritical : criticalProbability d < (openProbability P₀ : ℝ)

end Rigidity.Conductance
