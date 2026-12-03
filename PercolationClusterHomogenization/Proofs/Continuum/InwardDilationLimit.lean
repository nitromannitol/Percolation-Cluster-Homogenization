import PercolationClusterHomogenization.Proofs.Continuum.InwardDilationContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Strong continuity of inward dilation

Inward dilation converges strongly in `L²` on bounded finite-volume domains.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

/-- Inward dilations converge strongly in `L²` for the actual representative. -/
theorem tendsto_eLpNorm_inward_comp_smul_sub {d : ℕ} {U K : Set (Point d)}
    (hU : MeasurableSet U) (hfin : volume U ≠ ∞) (hK : IsCompact K) (hUK : U ⊆ K)
    (hinward : ∀ a ∈ Ioc (0 : ℝ) 1, a • U ⊆ U) {f : Point d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) :
    Tendsto (fun a : ℝ => eLpNorm (fun x => f (a • x) - f x) 2 (volume.restrict U))
      (𝓝[Ioc (0 : ℝ) 1] 1) (𝓝 0) := by
  letI : Measure.WeaklyRegular (volume.restrict U : Measure (Point d)) :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top hfin
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall (fun _ => lt_of_lt_of_le hb bot_le)
  · intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4) (by simp) (ne_of_gt hε)
    obtain ⟨g, hg, hgm⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (show (δ : ℝ≥0∞) ≠ 0 by exact ne_of_gt (by exact_mod_cast hδ))
    have hcont := (tendsto_eLpNorm_comp_smul_sub_of_continuous (p := 2) hU hfin hK hUK g.continuous).mono_left
      (show (𝓝[Ioc (0 : ℝ) 1] 1) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    have hsmall : ∀ᶠ a in 𝓝[Ioc (0 : ℝ) 1] 1,
        eLpNorm (fun x => g (a • x) - g x) 2 (volume.restrict U) < δ :=
      hcont.eventually (gt_mem_nhds (by exact_mod_cast hδ))
    have hfactor : ∀ᶠ a : ℝ in 𝓝[Ioc (0 : ℝ) 1] 1,
        (ENNReal.ofReal |(a ^ d)⁻¹|) ^ (1 / (2 : ℝ≥0∞)).toReal ≤ 2 := by
      have ht := (tendsto_inward_dilation_factor d).mono_left
        (show (𝓝[Ioc (0 : ℝ) 1] 1) ≤ 𝓝 1 from nhdsWithin_le_nhds)
      exact (ht.eventually (gt_mem_nhds (show (1 : ℝ≥0∞) < 2 by norm_num))).mono
        fun _ ha => ha.le
    filter_upwards [self_mem_nhdsWithin, hsmall, hfactor] with a ha hsmall hfactor
    have has : a • U ⊆ U := hinward a ha
    have ha0 : a ≠ 0 := ne_of_gt ha.1
    have hfm := memLp_comp_smul_restrict_of_subset hU ha0 has hf
    have hgm' := memLp_comp_smul_restrict_of_subset hU ha0 has hgm
    have hbound := eLpNorm_comp_smul_restrict_le hU ha0 has (p := 2) (by norm_num) (hf.sub hgm)
    have hdiff : eLpNorm (fun x => f (a • x) - g (a • x)) 2 (volume.restrict U) ≤ 2 * δ := by
      calc
        _ ≤ (ENNReal.ofReal |(a ^ d)⁻¹|) ^ (1 / (2 : ℝ≥0∞)).toReal *
            eLpNorm (f - (g : Point d → ℝ)) 2 (volume.restrict U) := hbound
        _ ≤ 2 * δ := mul_le_mul' hfactor hg
    have hlast : eLpNorm (fun x => g x - f x) 2 (volume.restrict U) ≤ δ := by
      have heq : (fun x => g x - f x) = -(f - (g : Point d → ℝ)) := by ext x; simp
      rw [heq, eLpNorm_neg]
      exact hg
    have hsum := eLpNorm_add_le (hfm.sub hgm').aestronglyMeasurable
      ((hgm'.sub hgm).add (hgm.sub hf)).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hsum' := eLpNorm_add_le (hgm'.sub hgm).aestronglyMeasurable
      (hgm.sub hf).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : (fun x => f (a • x) - f x) =
        (fun x => f (a • x) - g (a • x)) +
          ((fun x => g (a • x) - g x) + (fun x => g x - f x)) := by
      ext x
      simp only [Pi.add_apply]
      ring
    rw [heq]
    calc
      _ ≤ eLpNorm (fun x => f (a • x) - g (a • x)) 2 (volume.restrict U) +
          (eLpNorm (fun x => g (a • x) - g x) 2 (volume.restrict U) +
            eLpNorm (fun x => g x - f x) 2 (volume.restrict U)) :=
        hsum.trans (add_le_add le_rfl hsum')
      _ ≤ 2 * δ + (δ + δ) := add_le_add hdiff (add_le_add hsmall.le hlast)
      _ = δ * 4 := by ring
      _ < ε := hδε

end PercolationClusterHomogenization.Continuum
