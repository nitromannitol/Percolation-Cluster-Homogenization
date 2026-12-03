import PercolationClusterHomogenization.Proofs.Continuum.InwardDilationUniform
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dilation of continuous functions

Continuous functions converge uniformly under dilation on compact sets.
-/

namespace PercolationClusterHomogenization.Continuum

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Dilation of a continuous function converges uniformly on a compact set. -/
theorem tendstoUniformlyOn_comp_smul {d : ℕ} {K : Set (Point d)} (hK : IsCompact K)
    {f : Point d → ℝ} (hf : Continuous f) :
    TendstoUniformlyOn (fun a : ℝ => fun x => f (a • x)) f (𝓝 1) K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun q : ℝ × K => f (q.1 • (q.2 : Point d))) := by fun_prop
  have hu := Continuous.tendstoUniformly (fun a : ℝ => fun x : K => f (a • (x : Point d))) hc 1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp hu) ε hε] with a ha x hx
  simpa using ha ⟨x, hx⟩

/-- Dilation of a continuous function converges in `Lᵖ` on a finite-volume bounded set. -/
theorem tendsto_eLpNorm_comp_smul_sub_of_continuous {d : ℕ} {U K : Set (Point d)}
    (hU : MeasurableSet U) (hfin : volume U ≠ ∞) (hK : IsCompact K) (hsub : U ⊆ K)
    {p : ℝ≥0∞} {f : Point d → ℝ} (hf : Continuous f) :
    Tendsto (fun a : ℝ => eLpNorm (fun x => f (a • x) - f x) p (volume.restrict U))
      (𝓝 1) (𝓝 0) :=
  tendsto_eLpNorm_sub_of_tendstoUniformlyOn hU hfin
    ((tendstoUniformlyOn_comp_smul hK hf).mono hsub)

end PercolationClusterHomogenization.Continuum
