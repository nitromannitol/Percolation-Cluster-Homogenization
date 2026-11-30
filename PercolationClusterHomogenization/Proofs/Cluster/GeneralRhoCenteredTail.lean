import PercolationClusterHomogenization.Proofs.Cluster.GeneralSIStepTwo
import Mathlib.Probability.Moments.SubGaussian

/-!
# Centered concentration of stationary energy defects

Independent bounded stationary local energy defects satisfy a centered Hoeffding bound in each
residue class of disjoint local regions.
-/

namespace Rigidity.Percolation

open Finset MeasureTheory ProbabilityTheory LatticeProb.Percolation Rigidity.External
open scoped Classical ENNReal NNReal

variable {d : ℕ}

/-- Bond sigma algebras of pairwise disjoint vertex regions are jointly independent. -/
theorem iIndep_localBondSigma (p : unitInterval) {ι : Type*} (U : ι → Set (Vertex d))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) :
    iIndep (fun i => localBondSigma (U i)) (latticeBondLaw d p) := by
  classical
  rw [iIndep_iff]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A hA
    simp
  | @insert i s hi ih =>
    intro A hA
    have hAs : ∀ j, j ∈ s → MeasurableSet[localBondSigma (U j)] (A j) :=
      fun j hj => hA j (Finset.mem_insert_of_mem hj)
    have hdisj : Disjoint (U i) (⋃ j ∈ s, U j) := by
      rw [Set.disjoint_left]
      intro x hx hy
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hy
      have hij : i ≠ j := by
        intro h
        subst j
        exact hi hj
      exact Set.disjoint_left.mp (hU hij) hx hxj
    have hsmeas : MeasurableSet[localBondSigma (⋃ j ∈ s, U j)] (⋂ j ∈ s, A j) := by
      apply Finset.measurableSet_biInter s
      intro j hj
      have hsub : U j ⊆ ⋃ k ∈ s, U k := fun x hx => Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩
      exact localBondSigma_mono hsub _ (hAs j hj)
    have himeas := hA i (Finset.mem_insert_self i s)
    have hind := (Indep_iff _ _ _).mp (indep_localBondSigma p hdisj) (A i)
      (⋂ j ∈ s, A j) himeas hsmeas
    simpa only [Finset.set_biInter_insert, Finset.prod_insert hi]
      using hind.trans (congrArg (fun x => latticeBondLaw d p (A i) * x) (ih hAs))

/-- The stationary local energy defects are jointly independent in a residue class. -/
theorem iIndepFun_cubeRhoStat_add_smul (p : unitInterval) (n : ℕ) (a : Vertex d) :
    iIndepFun (fun b : Vertex d => cubeRhoStat p ⟨n, a + (27 : ℤ) • b⟩)
      (latticeBondLaw d p) := by
  apply iIndep_of_iIndep_of_le
    (iIndep_localBondSigma p (fun b : Vertex d =>
      (⟨n, a + (27 : ℤ) • b⟩ : TriadicCube d).localRegion)
      (fun _ _ h => disjoint_localRegion_add_smul n a h))
  intro b
  exact (measurable_cubeRhoStat_localBondSigma p ⟨n, a + (27 : ℤ) • b⟩).comap_le

/-- Hoeffding's inequality for a finite independent family taking values in `[0, C]`. -/
theorem measureReal_sum_ge_integral_add_of_bounded_iIndepFun {Ω ι : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hind : iIndepFun X μ) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) C)
    (A : Finset ι) (hA : A.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∑ i ∈ A, ∫ ω, X i ω ∂μ) + (A.card : ℝ) * t ≤ ∑ i ∈ A, X i ω} ≤
      Real.exp (-(2 * (A.card : ℝ) * t ^ 2 / C ^ 2)) := by
  classical
  let Z : ι → Ω → ℝ := fun i ω => X i ω - ∫ ω, X i ω ∂μ
  have hindZ : iIndepFun Z μ := by
    have h := hind.comp (fun (i : ι) (x : ℝ) => x - ∫ ω, X i ω ∂μ)
      (fun _ => measurable_id.sub measurable_const)
    exact h
  let v : ℝ≥0 := (‖C‖₊ / 2) ^ 2
  have hsg : ∀ i ∈ A, HasSubgaussianMGF (Z i) v μ := by
    intro i _
    simpa only [Z, v, sub_zero] using
      (hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := C) (hX i) (hbound i))
  have hn : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.2 hA
  have heps : 0 ≤ (A.card : ℝ) * t := mul_nonneg hn.le ht
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindZ
    (s := A) (c := fun _ => v) hsg heps
  have hevent : {ω | (∑ i ∈ A, ∫ ω, X i ω ∂μ) + (A.card : ℝ) * t ≤ ∑ i ∈ A, X i ω} =
      {ω | (A.card : ℝ) * t ≤ ∑ i ∈ A, Z i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Z, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  rw [hevent]
  refine h.trans_eq ?_
  congr 1
  have hv : (v : ℝ) = C ^ 2 / 4 := by
    simp only [v, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
      Real.norm_eq_abs, abs_of_pos hC]
    ring
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hv]
  field_simp
  ring

/-- Centered concentration of truncated stationary energy defects on one residue class. -/
theorem measureReal_sum_min_cubeRhoStat_ge_mean_add (hd : 0 < d) (p : unitInterval)
    (n : ℕ) (a : Vertex d) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (B : Finset (Vertex d)) (hB : B.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (latticeBondLaw d p).real {ω |
      (∑ b ∈ B, ∫ ω, min (cubeRhoStat p ⟨n, a + (27 : ℤ) • b⟩ ω) C₁
        ∂(latticeBondLaw d p)) + (B.card : ℝ) * t ≤
      ∑ b ∈ B, min (cubeRhoStat p ⟨n, a + (27 : ℤ) • b⟩ ω) C₁} ≤
        Real.exp (-(2 * (B.card : ℝ) * t ^ 2 / C₁ ^ 2)) := by
  let X : Vertex d → Configuration d → ℝ := fun b ω =>
    min (cubeRhoStat p ⟨n, a + (27 : ℤ) • b⟩ ω) C₁
  have hmeas : ∀ b, Measurable (X b) := fun b =>
    (measurable_cubeRhoStat p _).min measurable_const
  have hind : iIndepFun X (latticeBondLaw d p) := by
    exact (iIndepFun_cubeRhoStat_add_smul p n a).comp
      (fun (_ : Vertex d) (x : ℝ) => min x C₁)
      (fun _ => measurable_id.min measurable_const)
  exact measureReal_sum_ge_integral_add_of_bounded_iIndepFun (latticeBondLaw d p) X
    (fun b => (hmeas b).aemeasurable) hind hC₁
    (fun b => Filter.Eventually.of_forall fun ω =>
      ⟨le_min (cubeRhoStat_nonneg hd p _ ω) hC₁.le, min_le_right _ _⟩) B hB ht

end Rigidity.Percolation
