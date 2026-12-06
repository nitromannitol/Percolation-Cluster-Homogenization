import PercolationClusterHomogenization.External.CorrectorQuantitative
import LatticeProb.Prob.Percolation.LatticeBondProbability
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The bound `O_s` and the law of the occupied edges

Armstrong and Dario fix `λ ∈ (0, 1]` and the law `P₀` of one conductance `a(0)` with values in
`{0} ∪ [λ, 1]` (AD18.tex:254, 259); the coefficient field has the product law `P = P₀^{𝔹_d}`, and an
edge `e` is occupied when `a(e) > 0` (AD18.tex:267). This file records:

* the bound `X ≤ O_s(θ)` (AD18.tex:341–344) under an arbitrary law, `IsOs`; at the Bernoulli bond
  law it is `IsOsBond` (`isOs_latticeBondLaw_iff`), and for `θ > 0` and `X ≥ 0` it is the printed
  condition (`isOs_iff_of_nonneg`);
* the probability `𝔭 = P₀[a(e) ≠ 0]` (AD18.tex:259–262) of an occupied edge, `openProbability`;
* the image of `P₀^{𝔹_d}` under the occupation map `a ↦ (e ↦ a(e) > 0)`: the Bernoulli bond law of
  parameter `𝔭` (`infinitePi_map_occupation`); with it, bounds `O_s` and almost sure statements
  about the occupied edges transfer to `P₀^{𝔹_d}` (`IsOsBond.comp_occupation`,
  `ae_comp_occupation`);
* almost surely, every conductance lies in `{0} ∪ [λ, 1]` (`ae_forall_mem_conductanceValues`).
-/

open MeasureTheory ProbabilityTheory LatticeProb.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ}

/-- `X ≤ O_s(θ)` (AD18.tex:341–344): `E[exp((X/θ)^s)] ≤ 2`, with the integrability of the
exponential stated. For a signed `X` the positive part `max (X/θ) 0` is taken, as in `IsOsBond`. -/
def IsOs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (s θ : ℝ) : Prop :=
  Integrable (fun ω => Real.exp (Real.rpow (max (X ω / θ) 0) s)) μ ∧
  (∫ ω, Real.exp (Real.rpow (max (X ω / θ) 0) s) ∂μ) ≤ 2

/-- At the Bernoulli bond law, `IsOs` is `IsOsBond`. -/
theorem isOs_latticeBondLaw_iff (p : unitInterval) (X : Configuration d → ℝ) (s θ : ℝ) :
    IsOs (latticeBondLaw d p) X s θ ↔ IsOsBond d p X s θ :=
  Iff.rfl

/-- For `θ > 0` and `X ≥ 0`, `IsOs` is the printed condition `E[exp((X/θ)^s)] ≤ 2` (AD18.tex:343),
with the integrability of the exponential. -/
theorem isOs_iff_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (hθ : 0 < θ) (hX : ∀ ω, 0 ≤ X ω) :
    IsOs μ X s θ ↔
      Integrable (fun ω => Real.exp ((X ω / θ) ^ s)) μ ∧
        (∫ ω, Real.exp ((X ω / θ) ^ s) ∂μ) ≤ 2 := by
  have e : ∀ ω, Real.exp (Real.rpow (max (X ω / θ) 0) s) = Real.exp ((X ω / θ) ^ s) :=
    fun ω => by rw [max_eq_left (div_nonneg (hX ω) hθ.le), Real.rpow_eq_pow]
  simp only [IsOs, e]

/-- Bounds `O_s` pull back along measurable maps. -/
theorem IsOs.of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {f : Ω → Ω'} (hf : Measurable f) {X : Ω' → ℝ} (hX : Measurable X) {s θ : ℝ}
    (h : IsOs (μ.map f) X s θ) : IsOs μ (fun ω => X (f ω)) s θ := by
  have hF : Measurable (fun y => Real.exp (Real.rpow (max (X y / θ) 0) s)) :=
    Real.measurable_exp.comp (((hX.div_const θ).max measurable_const).pow_const s)
  obtain ⟨hint, hle⟩ := h
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hf.aemeasurable).1 hint, ?_⟩
  rw [integral_map hf.aemeasurable hF.aestronglyMeasurable] at hle
  exact hle

/-- AD18.tex:254: the values `{0} ∪ [λ, 1]` of a conductance, for `λ ∈ (0, 1]`. -/
def conductanceValues (lam : Set.Ioc (0 : ℝ) 1) : Set ℝ := {0} ∪ Set.Icc (lam : ℝ) 1

/-- AD18.tex:259–262: the probability `𝔭 = P₀[a(e) ≠ 0]` that an edge is occupied, for the law `P₀`
of one conductance. -/
noncomputable def openProbability (P₀ : ProbabilityMeasure ℝ) : unitInterval :=
  ⟨(P₀ {x | x ≠ 0} : ℝ), NNReal.coe_nonneg _, by exact_mod_cast P₀.apply_le_one _⟩

/-- The occupation `a(e) > 0` of an edge (AD18.tex:267) is a measurable function of its
conductance. -/
theorem measurable_occupied : Measurable (fun x : ℝ => decide (0 < x)) := by
  refine measurable_to_countable' fun b => ?_
  have hm : MeasurableSet {x : ℝ | 0 < x} := measurableSet_lt measurable_const measurable_id
  cases b
  · convert hm.compl using 1
    ext x
    simp
  · convert hm using 1
    ext x
    simp

/-- The occupation map `a ↦ (e ↦ a(e) > 0)` is measurable. -/
theorem measurable_occupation :
    Measurable (fun (a : Bond d → ℝ) (e : Bond d) => decide (0 < a e)) :=
  measurable_pi_lambda _ fun e => measurable_occupied.comp (measurable_pi_apply e)

/-- Under the source assumptions, `P₀[a(e) > 0] = P₀[a(e) ≠ 0]`. -/
theorem measure_pos_eq_measure_ne_zero {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    (P₀ : Measure ℝ) {x | 0 < x} = (P₀ : Measure ℝ) {x | x ≠ 0} := by
  have hlam : (0 : ℝ) < lam := lam.2.1
  have hneg : (P₀ : Measure ℝ) {x : ℝ | x < 0} = 0 := by
    refine measure_mono_null (fun x (hx : x < 0) => ?_) hP₀
    simp only [conductanceValues, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Icc]
    intro h
    rcases h with h | h
    · linarith
    · linarith [h.1]
  apply le_antisymm
  · exact measure_mono fun x (hx : 0 < x) => hx.ne'
  · calc (P₀ : Measure ℝ) {x | x ≠ 0}
        ≤ (P₀ : Measure ℝ) ({x | 0 < x} ∪ {x | x < 0}) :=
          measure_mono fun x (hx : x ≠ 0) => (lt_or_gt_of_ne hx).symm
      _ ≤ (P₀ : Measure ℝ) {x | 0 < x} + (P₀ : Measure ℝ) {x | x < 0} := measure_union_le _ _
      _ = (P₀ : Measure ℝ) {x | 0 < x} := by rw [hneg, add_zero]

/-- The occupation of one edge has the Bernoulli law of parameter `𝔭`. -/
theorem map_occupied_eq_bernoulliMeasure {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    (P₀ : Measure ℝ).map (fun x : ℝ => decide (0 < x)) =
      bernoulliMeasure true false (openProbability P₀) := by
  haveI : IsProbabilityMeasure ((P₀ : Measure ℝ).map (fun x : ℝ => decide (0 < x))) :=
    Measure.isProbabilityMeasure_map measurable_occupied.aemeasurable
  have htrue : ((P₀ : Measure ℝ).map (fun x : ℝ => decide (0 < x))) {true} =
      bernoulliMeasure true false (openProbability P₀) {true} := by
    rw [Measure.map_apply measurable_occupied (measurableSet_singleton true),
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        (Set.mem_singleton true) (by simp)]
    have hpre : (fun x : ℝ => decide (0 < x)) ⁻¹' {true} = {x | 0 < x} := by
      ext x
      simp
    rw [hpre, measure_pos_eq_measure_ne_zero hP₀,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    rfl
  refine Measure.ext_iff_singleton.2 fun b => ?_
  cases b
  · have hc : ({false} : Set Bool) = {true}ᶜ := by
      ext b
      cases b <;> simp
    rw [hc, prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  · exact htrue

/-- **The occupied edges.** Under `P₀^{𝔹_d}` the occupied edges have the Bernoulli bond law of
parameter `𝔭 = P₀[a(e) ≠ 0]`. -/
theorem infinitePi_map_occupation {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    (Measure.infinitePi fun _ : Bond d => (P₀ : Measure ℝ)).map
        (fun (a : Bond d → ℝ) (e : Bond d) => decide (0 < a e)) =
      latticeBondLaw d (openProbability P₀) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : Bond d => (P₀ : Measure ℝ))
    (f := fun _ (x : ℝ) => decide (0 < x)) (fun _ => measurable_occupied)
  refine h.trans ?_
  unfold latticeBondLaw
  congr 1
  funext e
  exact map_occupied_eq_bernoulliMeasure hP₀

/-- Bounds `O_s` for functions of the occupied edges transfer from the Bernoulli bond law to
`P₀^{𝔹_d}`. -/
theorem IsOsBond.comp_occupation {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {X : Configuration d → ℝ}
    (hX : Measurable X) {s θ : ℝ} (h : IsOsBond d (openProbability P₀) X s θ) :
    IsOs (Measure.infinitePi fun _ : Bond d => (P₀ : Measure ℝ))
      (fun a => X (fun e => decide (0 < a e))) s θ := by
  refine IsOs.of_map (f := fun (a : Bond d → ℝ) (e : Bond d) => decide (0 < a e)) (X := X)
    measurable_occupation hX ?_
  rw [infinitePi_map_occupation hP₀]
  exact (isOs_latticeBondLaw_iff _ _ _ _).2 h

/-- Almost sure statements about the occupied edges transfer from the Bernoulli bond law to
`P₀^{𝔹_d}`. -/
theorem ae_comp_occupation {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {p : Configuration d → Prop}
    (h : ∀ᵐ ω ∂latticeBondLaw d (openProbability P₀), p ω) :
    ∀ᵐ a ∂(Measure.infinitePi fun _ : Bond d => (P₀ : Measure ℝ)),
      p (fun e => decide (0 < a e)) := by
  rw [← infinitePi_map_occupation (d := d) hP₀] at h
  exact ae_of_ae_map measurable_occupation.aemeasurable h

/-- **Admissibility.** Under `P₀^{𝔹_d}`, almost surely every conductance lies in `{0} ∪ [λ, 1]`: the
edges are countable and each coordinate has the law `P₀`. -/
theorem ae_forall_mem_conductanceValues {lam : Set.Ioc (0 : ℝ) 1} {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    ∀ᵐ a ∂(Measure.infinitePi fun _ : Bond d => (P₀ : Measure ℝ)),
      ∀ e, a e ∈ conductanceValues lam := by
  have hS : Countable (Sym2 (Vertex d)) := Sym2.mk_surjective.countable
  have hB : Countable (Bond d) := inferInstance
  refine ae_all_iff.2 fun e => ?_
  have h0 : ∀ᵐ x ∂(P₀ : Measure ℝ), x ∈ conductanceValues lam := ae_iff.2 hP₀
  exact (measurePreserving_eval_infinitePi (fun _ : Bond d => (P₀ : Measure ℝ))
    e).quasiMeasurePreserving.ae h0

end Rigidity.Conductance
