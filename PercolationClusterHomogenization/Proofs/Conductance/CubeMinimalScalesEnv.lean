import PercolationClusterHomogenization.Proofs.Conductance.Environment
import PercolationClusterHomogenization.Proofs.Conductance.IsOsEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralScaleForms

/-!
# The minimal scales of the partition into good cubes, for the law of the environment

The partition into good cubes of `ℤᵈ` and its scales depend on an environment `a` only through its
set of open edges `openEdges a` (the edges with `a(e) ≠ 0`), whose law is the Bernoulli bond law of
parameter `𝔭 = P₀[a(e) ≠ 0]` (`environmentLaw_map_openEdges`). The minimal scales of
`cubeMinimalScales_with_exponent` (Armstrong and Dario, Proposition 2.4, both bounds of (2.13)) are
therefore minimal scales for the environment: `M a := M (openEdges a)`, with `M ≤ O_s(C)` for the
law of the environment (`IsOsBond.comp_openEdges`) and the two bounds almost surely
(`ae_openEdges`). The exponent `s = min (1/(2(2d + ⌈t⌉ + 1))) (d/(d + ⌈t⌉))` is the explicit one of
the unit statement and does not involve `λ`, `P₀` or `𝔭`; only the constant `C` depends on `𝔭`
(and `t`, `d`), through the unit statement. No conductance enters and no constant changes:
`envCubeMinimalScales_with_exponent` is the unit statement for the law of the environment.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Minimal scales of the partition into good cubes for the law of the environment**: for every
`t ≥ 1` a random scale `𝓜_t ≤ O_s(C)` such that `3^m ≥ 𝓜_t` implies
`|□_m|⁻¹ Σ_{x ∈ □_m} size(□_𝒫(x))^t ≤ C` and `size(□_𝒫(x)) ≤ 3^{dm/(d+t)}` for `x ∈ □_m`. -/
def EnvCubeMinimalScales (d : ℕ) (lam : Set.Ioc (0 : ℝ) 1) (P₀ : ProbabilityMeasure ℝ)
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
    ∃ M : Environment d lam → ℝ, Measurable M ∧ (∀ a, 0 ≤ M a) ∧
      IsOs (environmentLaw d lam P₀ hP₀) M s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ hP₀, ∀ m : ℕ, M a ≤ 3 ^ m →
        (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) x).scale) ^ t) / ((3 : ℝ) ^ m) ^ d ≤ C ∧
          ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            (3 : ℝ) ^ (partitionCube (openEdges a) x).scale ≤ (3 : ℝ) ^ ((d : ℝ) * m / (d + t))

/-- **Both bounds of (2.13) for the partition into good cubes, for the law of the environment**,
for real exponents `t ≥ 1`, with the explicit exponent `s` of the unit statement. -/
theorem envCubeMinimalScales_with_exponent [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (t : ℝ) (ht : 1 ≤ t) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧
      s = min ((1 : ℝ) / (2 * (2 * d + ⌈t⌉₊ + 1) : ℕ)) ((d : ℝ) / (d + ⌈t⌉₊)) ∧
    ∃ M : Environment d lam → ℝ, Measurable M ∧ (∀ a, 0 ≤ M a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) M s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, M a ≤ 3 ^ m →
        (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
            ((3 : ℝ) ^ (partitionCube (openEdges a) x).scale) ^ t) / ((3 : ℝ) ^ m) ^ d ≤ C ∧
          ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
            (3 : ℝ) ^ (partitionCube (openEdges a) x).scale ≤
              (3 : ℝ) ^ ((d : ℝ) * m / (d + t)) := by
  obtain ⟨s, C, hs, hC, hsE, M, hMm, hM0, hMos, hM⟩ :=
    cubeMinimalScales_with_exponent h.two_le h.supercritical t ht
  exact ⟨s, C, hs, hC, hsE, fun a => M (openEdges a), hMm.comp measurable_openEdges,
    fun a => hM0 _, IsOsBond.comp_openEdges h.carried hMm hMos, ae_openEdges h.carried hM⟩

/-- The partition scales of (2.13) for the law of the environment, with their tail exponents left
existential. -/
theorem envCubeMinimalScales_holds [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : EnvCubeMinimalScales d lam P₀ h.carried := by
  intro t ht
  obtain ⟨s, C, hs, hC, -, M, hMm, hM0, hMos, hM⟩ := envCubeMinimalScales_with_exponent h t ht
  exact ⟨s, C, hs, hC, M, hMm, hM0, hMos, hM⟩

end Rigidity.Conductance
