import PercolationClusterHomogenization.Proofs.Conductance.HarmonicApproximationEnv
import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneInputsEnv
import PercolationClusterHomogenization.Proofs.Conductance.Environment
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicApproximationAS
import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne

/-!
# Armstrong–Dario, Lemma 7.1, from the estimates on cubes, almost surely, with conductances

The weighted version of `Proofs/Regularity/GeneralHarmonicApproximationAS.lean`.
`envCubeHarmonicApproximation_of_cubeEstimates` proves `EnvCubeHarmonicApproximation d lam` from
two statements taken as hypotheses:

* `EnvCubeEstimatesAS d lam p`: above a minimal scale `𝒳 ≤ O_s(θ)` for the law of the
  environment, every `u` `a`-harmonic on `𝒞_∞ ∩ B_R` satisfies the estimates (7.7), (7.8) and the
  bound of Step 2 on the cubes `□_j`, `3^j ≥ 𝒳`, `L 3^{j + 3} ≤ R` (`CubeEstimates`, which does not
  involve the conductances); the constants `s, θ, L, C₁, K₂, K₃, α` are chosen before `P₀`;
* `CubePartitionSizeScale d p` (the unit statement: a function of the open edges).

The density of the infinite cluster in cubes and the partition bound are statements about the open
edges, transported to the environment law by `ae_openEdges` and `IsOsBond.comp_openEdges`; the
minimal scale is the maximum of the scale of the estimates (a function of the environment, from
`EnvCubeEstimatesAS`) and of a function of the open edges (`IsOs.max_explicit`), so that `s` and
`θ` are explicit and independent of `P₀`. The proof is that of the unit file with
`envCubeHarmonicApproximationAt_of_cubeEstimates`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Regularity Rigidity.Proofs.Cluster
open scoped Classical

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The estimates of the proof of Armstrong–Dario, Lemma 7.1, on the cubes `□_j` above a minimal
scale `𝒳 ≤ O_s(θ)` for the law of the environment, for the functions `a`-harmonic on the balls of
the infinite cluster; the constants `s, θ, L, C₁, K₂, K₃, α` are chosen before `P₀`. -/
def EnvCubeEstimatesAS (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1) (prob : unitInterval) :
    Prop :=
  ∃ s θ L C₁ K₂ K₃ α : ℝ, 0 < s ∧ 0 < θ ∧ 1 ≤ L ∧ Real.sqrt d ≤ L ∧ 0 ≤ C₁ ∧ 0 ≤ K₂ ∧
    0 ≤ K₃ ∧ 0 < α ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 0 ≤ X a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
        ∀ hU : HasUniqueInfiniteOpenComponent (openEdges a),
        ∀ R : ℝ, ∀ u : uniqueInfiniteComponent hU → ℝ,
          IsEnvHarmonicInBall a (uniqueInfiniteComponent hU) R u →
          ∀ j : ℕ, X a ≤ 3 ^ j → L * 3 ^ (j + 3) ≤ R →
            CubeEstimates (uniqueInfiniteComponent hU) C₁ K₂ K₃ α j u

/-- **Armstrong–Dario, Lemma 7.1, in dimension `d`, with conductances**
(`EnvCubeHarmonicApproximation`), from the estimates on cubes and the bound on the scales of the
partition cubes. -/
theorem envCubeHarmonicApproximation_of_cubeEstimates [NeZero d] (hd : 2 ≤ d)
    (hS : ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) ≤ 1 →
      EnvCubeEstimatesAS d lam p)
    (hM : ∀ p : unitInterval, criticalProbability d < (p : ℝ) → (p : ℝ) ≤ 1 →
      CubePartitionSizeScale d p) :
    EnvCubeHarmonicApproximation d lam := by
  have hd0 : 0 < d := by omega
  intro p hpc hp1
  obtain ⟨s₁, θ₁, L, C₁, K₂, K₃, α, hs₁, hθ₁, hL, hLd, hC₁, hK₂, hK₃, hα, hSP⟩ :=
    hS p hpc hp1
  obtain ⟨s₂, θ₂, hs₂, hθ₂, M, hMm, hM0, hMos, hMae⟩ := hM p hpc hp1
  have hθp : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  obtain ⟨s₃, θ₃, hs₃, hθ₃, hcube⟩ := exists_clusterCubeDensity_of_concentration hd p
    (cluster_density_concentration_le_one d hd p hpc hp1) (Real.sqrt d)
  obtain ⟨Md, hMdm, hMd0, hMdos, hMdae⟩ := hcube 0
  set A := 4374 * L with hAdef
  set K := cubeApproxConst d L K₂ K₃ with hKdef
  set c := cubeScale d (4374 * L) L C₁ K₂ α with hcdef
  have hc1 : 1 ≤ c := by
    rw [hcdef]; unfold cubeScale
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hc0 : 0 < c := by linarith
  -- the minimal scale of the open edges
  have hs23 : 0 < min s₂ s₃ := lt_min hs₂ hs₃
  obtain ⟨θ23, hθ23, h23⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₂ hs₃ hθ₂ hθ₃ hMm hMdm
    hMos hMdos
  have hone := isOsBond_const (p := p) (d := d) one_pos hs23
  obtain ⟨θ231, hθ231, h231⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs23 hs23 hθ23
    (by positivity) (hMm.max hMdm) measurable_const h23 hone
  have hcc := isOsBond_const (p := p) (d := d) hc0 (lt_min hs23 hs23)
  obtain ⟨θZ, hθZ, hZos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max (lt_min hs23 hs23)
    (lt_min hs23 hs23) hθ231 (by positivity) ((hMm.max hMdm).max measurable_const)
    measurable_const h231 hcc
  have hsZ : 0 < min (min (min s₂ s₃) (min s₂ s₃)) (min (min s₂ s₃) (min s₂ s₃)) :=
    lt_min (lt_min hs23 hs23) (lt_min hs23 hs23)
  have hZm : Measurable fun ω : Configuration d =>
      max (max (max (M ω) (Md ω)) 1) c :=
    ((hMm.max hMdm).max measurable_const).max measurable_const
  have hK0 : 0 ≤ K := by
    rw [hKdef]; unfold cubeApproxConst
    exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
  refine ⟨min (min (min (min s₂ s₃) (min s₂ s₃)) (min (min s₂ s₃) (min s₂ s₃))) s₁,
    isOsMaxScale (min (min (min s₂ s₃) (min s₂ s₃)) (min (min s₂ s₃) (min s₂ s₃))) s₁ θZ θ₁,
    A, α / 2, K, lt_min hsZ hs₁, isOsMaxScale_pos hθZ, by rw [hAdef]; linarith, by positivity,
    hK0, fun P₀ h hp => ?_⟩
  subst hp
  obtain ⟨X, hXm, hX0, hXos, hXae⟩ := hSP P₀ h rfl
  refine ⟨fun a => max (max (max (max (M (openEdges a)) (Md (openEdges a))) 1) c) (X a),
    (hZm.comp measurable_openEdges).max hXm,
    fun a => ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _),
    IsOs.max_explicit hsZ hs₁ hθZ hθ₁ (hZm.comp measurable_openEdges) hXm
      (IsOsBond.comp_openEdges h.carried hZm hZos) hXos, ?_⟩
  filter_upwards [hXae, ae_openEdges h.carried hMae, ae_openEdges h.carried hMdae] with
    ea hω₁ ⟨hP, hω₂⟩ hω₃ hU
  set C := uniqueInfiniteComponent hU with hCdef
  have hinf : C.supp.Infinite := uniqueInfiniteComponent_infinite hU
  set X₀ := max (X ea) (max (M (openEdges ea)) (Md (openEdges ea))) with hX₀def
  have hXX₀ : X ea ≤ X₀ := le_max_left _ _
  have hMX₀ : M (openEdges ea) ≤ X₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hMdX₀ : Md (openEdges ea) ≤ X₀ := (le_max_right _ _).trans (le_max_right _ _)
  set X₁ := max X₀ 1 with hX₁def
  have hX₁1 : 1 ≤ X₁ := le_max_right _ _
  have hX₀X₁ : X₀ ≤ X₁ := le_max_left _ _
  have hκ : 0 < theta d (openProbability P₀) / 2 := by positivity
  have hsub : ∀ j : ℕ, X₁ ≤ 3 ^ j → ∀ x ∈ crossingClusterVertices (openEdges ea) ⟨j, 0⟩, x ∈ C.supp
      := by
    intro j hj x hx
    have hsize := hω₂ j (hMX₀.trans (hX₀X₁.trans hj))
    have hres : PartitionResolved (openEdges ea) ⟨j, 0⟩ := by
      intro z hz
      have hz' : z ∈ triadicCubeFinset d j 0 := mem_cubeFinset_iff_vertices.2 hz
      have := hsize z hz'
      show (partitionCube (openEdges ea) z).scale ≤ j
      omega
    obtain ⟨x₀, hx₀⟩ := exists_mem_cubeFinset_of_clusterCubeDensity hd0 C hκ (hω₃ hU)
      (hMdX₀.trans (hX₀X₁.trans hj))
    exact mem_supp_of_mem_crossingClusterVertices hd0 hP hres C hinf
      (mem_cubeFinset_iff_vertices.1 hx₀) x₀.2 hx
  have hgeo : ∀ (m : ℕ) (r : ℝ), X₁ ≤ r → 2 * r ≤ 3 ^ m → ∀ x : C,
      dist (latticeEuclideanEmbedding x.val) (latticeEuclideanEmbedding (0 : Vertex d)) < r →
        x.val ∈ crossingClusterVertices (openEdges ea) ⟨m + 1, 0⟩ := by
    intro m r hr hm x hx
    have hsize := hω₂ m (by linarith)
    have hxm : x.val ∈ triadicCubeFinset d m 0 := mem_cubeFinset_of_dist_lt (by linarith)
    exact mem_crossingClusterVertices_succ hd0 hP C hinf hsize hxm x.2
  have hest : ∀ R : ℝ, ∀ u : C → ℝ, IsEnvHarmonicInBall ea C R u → ∀ j : ℕ, X₁ ≤ 3 ^ j →
      L * 3 ^ (j + 3) ≤ R → CubeEstimates C C₁ K₂ K₃ α j u :=
    fun R u hu j hj hjR => hω₁ hU R u hu j (hXX₀.trans (hX₀X₁.trans hj)) hjR
  have hYeq : max (max (max (M (openEdges ea)) (Md (openEdges ea))) 1) c ⊔ X ea = max X₁ c := by
    simp only [hX₁def, hX₀def]
    ac_rfl
  rw [hYeq]
  exact envCubeHarmonicApproximationAt_of_cubeEstimates hL hLd hC₁ hK₂ hK₃ hα ea C hX₁1 hsub hgeo
      hest

end Rigidity.Conductance
