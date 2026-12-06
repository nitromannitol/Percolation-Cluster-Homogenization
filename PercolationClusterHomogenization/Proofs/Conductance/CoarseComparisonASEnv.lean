import PercolationClusterHomogenization.Proofs.Conductance.CoarseComparisonEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityScalesLamEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHMeyersEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityStatementEnv
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCoarseComparisonAS
import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne

/-!
# The comparison (7.8) on triadic cubes, almost surely above a minimal scale, with conductances

The weighted version of `Proofs/Regularity/GeneralCoarseComparisonAS.lean` (Armstrong and Dario,
proof of Lemma 7.1, Step 3) for conductances in `{0} ∪ [λ, 1]`.
`envCubeCoarseComparisonAS_holds` is the statement `EnvCubeCoarseComparisonAS`: there are `s, θ, K₂`
depending only on `d, λ, 𝔭` and a minimal scale `𝒳 ≤ O_s(θ)`, a function of the open edges, such
that for every law `P₀` with occupation probability `𝔭`, almost surely in the environment, above
the scale, for `u` `a`-harmonic on `𝒞_∞ ∩ B_R` (`IsEnvHarmonicInBall`), `√d 3^{j+3} ≤ R`,
`‖u - [u]_𝒫‖_{L̲²(C_*(□_j))} ≤ K₂ 3^{-j} inf_c ‖u - c‖_{L̲²(C_*(□_{j+3}))}`.

The proof is that of the unit file with the weighted inputs: the cells of the reverse Hölder
partition with `rhGoodLam lam A₀` (`cubeRegularityScalesLam_holds`), the Meyers estimate for the
weighted Laplacian (`meyers_rh_uniform_env`) and the comparison on one cube with the Caccioppoli
inequality of `caccioppoli_env` (`coarseComparison_on_cube_env`); its constant is
`K₂ = C₃ (8 d 9^d / λ)^{1/2} (C_M^{1/q} K_ρ^{1/q'})^{1/2}`, the unit one with `λ⁻¹` under the first
square root. The minimal scales, the partition and the density of the infinite cluster
(`cluster_density_concentration`, for `𝔭 ≤ 1`) are statements about the law of the open edges, a
Bernoulli bond law of parameter `𝔭`: they are transported with `ae_openEdges` and
`IsOsBond.comp_openEdges`, and their constants depend on `d, λ, 𝔭` only, so that `s, θ, K₂` are
chosen before `P₀`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open Rigidity.Proofs.Regularity
open scoped Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Harmonicity on `𝒞 ∩ □_{j+3}` from `a`-harmonicity on `𝒞 ∩ B_R`, `√d 3^{j+3} ≤ R` (the weighted
version of `harm_on_cube_of_isHarmonicInBall`, in the form `envLaplacian a (extend C u) x = 0`). -/
theorem harm_on_cube_of_isEnvHarmonicInBall {a : Environment d lam} (hd : 0 < d)
    {C : OpenComponent (openEdges a)} {R : ℝ} {u : C → ℝ} (hu : IsEnvHarmonicInBall a C R u)
    {j : ℕ} (hjR : Real.sqrt d * 3 ^ (j + 3) ≤ R) :
    ∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0 := by
  intro x hx hxsq
  rw [envLaplacian_extend_eq_component_sum a C u hx]
  have hdx := dist_le_of_mem_cubeFinset hxsq
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h3 : (27 : ℝ) ≤ 3 ^ (j + 3) := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (j + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : Real.sqrt d * (3 ^ (j + 3) / 2) + Real.sqrt d * 1 < Real.sqrt d * 3 ^ (j + 3) := by
    have : (3 : ℝ) ^ (j + 3) / 2 + 1 < 3 ^ (j + 3) := by linarith
    nlinarith
  refine hu ⟨x, hx⟩ ?_ fun y hy => ?_
  · rw [mem_componentEuclideanBall]
    have : Real.sqrt d * (3 ^ (j + 3) / 2) < Real.sqrt d * 3 ^ (j + 3) := by linarith
    linarith
  · rw [mem_componentEuclideanBall]
    have hadj : (openGraph (openEdges a)).Adj x y.val := hy
    have hy1 : dist (latticeEuclideanEmbedding y.val) (latticeEuclideanEmbedding x) ≤
        Real.sqrt d * 1 := by
      apply dist_latticeEuclideanEmbedding_le zero_le_one
      intro i
      have := Rigidity.Proofs.S3.abs_coord_sub_le_one_of_adj (openGraph_le (openEdges a) hadj) i
      have e : (latticeEuclideanEmbedding x) i = (x i : ℝ) := rfl
      rw [e]
      exact_mod_cast this
    have := dist_triangle (latticeEuclideanEmbedding y.val) (latticeEuclideanEmbedding x)
      (latticeEuclideanEmbedding (0 : Vertex d))
    linarith

/-- The comparison (7.8) of the proof of Armstrong–Dario, Lemma 7.1, with conductances, in `L²` on
the cubes `□_j` of `ℤᵈ`: the constants `s, θ, K₂` are chosen before the law `P₀`, which has
occupation probability `𝔭`; the minimal scale `𝒳 ≤ O_s(θ)` is a function of the open edges, the
same for all laws (`IsOsBond` for the Bernoulli bond law of parameter `𝔭`); above it, for `u`
`a`-harmonic on `𝒞_∞ ∩ B_R`, `√d 3^{j+3} ≤ R`. -/
def EnvCubeCoarseComparisonAS (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (prob : unitInterval) : Prop :=
  ∃ s θ K₂ : ℝ, 0 < s ∧ 0 < θ ∧ 0 ≤ K₂ ∧
    ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧ IsOsBond d prob X s θ ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
        ∀ hU : HasUniqueInfiniteOpenComponent (openEdges a),
        ∀ R : ℝ, ∀ u : uniqueInfiniteComponent hU → ℝ,
          IsEnvHarmonicInBall a (uniqueInfiniteComponent hU) R u →
          ∀ j : ℕ, X (openEdges a) ≤ 3 ^ j → Real.sqrt d * 3 ^ (j + 3) ≤ R →
            clusterCubeL2 (openEdges a) j (fun x =>
                Rigidity.Section3.extend (uniqueInfiniteComponent hU) u x -
                  partitionCoarse (uniqueInfiniteComponent hU) u x) ≤
              K₂ / 3 ^ j * clusterCubeOsc (uniqueInfiniteComponent hU) u (j + 3)

/-- **The comparison (7.8) on triadic cubes almost surely, with conductances**, for
`𝔭_c(d) < 𝔭 ≤ 1`, `d ≥ 2`. -/
theorem envCubeCoarseComparisonAS_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) (hp1 : (prob : ℝ) ≤ 1) :
    EnvCubeCoarseComparisonAS d lam prob := by
  have hd0 : 0 < d := by omega
  obtain ⟨s₃, θ₃, hs₃, hθ₃, M₃, hM₃m, hM₃0, hM₃os, hM₃ae⟩ := cubePartitionSizeScale_holds hd hpc
  obtain ⟨A₀, sc, hcellae, hmoms⟩ := cubeRegularityScalesLam_holds hd lam hpc
  obtain ⟨ε, hε, t, ht, hMK⟩ := meyers_rh_uniform_env (d := d) (by omega) lam A₀
  have hq : 1 < 1 + ε / 2 := by linarith
  obtain ⟨K₁, r₁, θ₁, hK₁, hr₁, hθ₁, M₁, hM₁m, hM₁0, hM₁os, hM₁ae⟩ :=
    hmoms t ht (1 / 2) (by norm_num)
  obtain ⟨CM, hCM, hMey⟩ := hMK K₁ hK₁
  have hpq := Real.HolderConjugate.conjExponent hq
  have hτ : 0 < (2 : ℝ) * d * Real.conjExponent (1 + ε / 2) := by
    have := hpq.symm.pos
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    positivity
  obtain ⟨Kr, r₂, θ₂, hKr, hr₂, hθ₂, M₂, hM₂m, hM₂0, hM₂os, hM₂ae⟩ :=
    hmoms ((2 : ℝ) * d * Real.conjExponent (1 + ε / 2)) hτ (1 / 2) (by norm_num)
  have hθp : 0 < theta d prob := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d prob hpc
  obtain ⟨s₄, θ₄, hs₄, hθ₄, hcube⟩ := exists_clusterCubeDensity_of_concentration hd prob
    (cluster_density_concentration_le_one d hd prob hpc hp1) (Real.sqrt d)
  obtain ⟨M₄, hM₄m, hM₄0, hM₄os, hM₄ae⟩ := hcube 0
  -- the minimal scale
  set r := min (min r₁ r₂) (min s₃ s₄) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hs₃ hs₄)
  have hr1 : r ≤ r₁ := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ r₂ := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ s₃ := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ s₄ := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 := IsOsBond.mono_exponent hr hr1 hM₁m hM₁os
  have h2 := IsOsBond.mono_exponent hr hr2 hM₂m hM₂os
  have h3 := IsOsBond.mono_exponent hr hr3 hM₃m hM₃os
  have h4 := IsOsBond.mono_exponent hr hr4 hM₄m hM₄os
  have h12 := IsOsBond.max hr (by positivity) (by positivity) hM₁m hM₂m h1 h2
  have h34 := IsOsBond.max hr (by positivity) (by positivity) hM₃m hM₄m h3 h4
  have h1234 := IsOsBond.max hr (by positivity) (by positivity) (hM₁m.max hM₂m)
    (hM₃m.max hM₄m) h12 h34
  obtain ⟨θX, hθX, hXos⟩ : ∃ θ : ℝ, 0 < θ ∧ IsOsBond d prob
      (fun ω => max (max (M₁ ω) (M₂ ω)) (max (M₃ ω) (M₄ ω))) r θ := ⟨_, by positivity, h1234⟩
  have hK₂0 : 0 ≤ partitionCoarseConst d * Real.sqrt (8 * d * 9 ^ d / lam) *
      Real.sqrt (CM ^ (1 / (1 + ε / 2)) * Kr ^ (1 / Real.conjExponent (1 + ε / 2))) := by
    have := partitionCoarseConst_nonneg d; positivity
  refine ⟨r, θX, _, hr, hθX, hK₂0, _, (hM₁m.max hM₂m).max (hM₃m.max hM₄m),
    fun ω => (hM₁0 ω).trans ((le_max_left _ _).trans (le_max_left _ _)), hXos,
    fun P₀ h hp => ?_⟩
  subst hp
  filter_upwards [ae_openEdges h.carried hcellae, ae_openEdges h.carried hM₁ae,
    ae_openEdges h.carried hM₂ae, ae_openEdges h.carried hM₃ae,
    ae_openEdges h.carried hM₄ae] with
    a hcells hω₁ hω₂ hω₃' hω₄ hU
  obtain ⟨hP, hω₃⟩ := hω₃'
  obtain ⟨hcell, hnb, hrh⟩ := hcells
  set C := uniqueInfiniteComponent hU with hCdef
  intro R u hu j hj hjR
  have hinf := uniqueInfiniteComponent_infinite hU
  have hle : ∀ m, j ≤ m → (3 : ℝ) ^ j ≤ 3 ^ m := fun m hm => pow_le_pow_right₀ (by norm_num) hm
  have hj1 : M₁ (openEdges a) ≤ 3 ^ j := ((le_max_left _ _).trans (le_max_left _ _)).trans hj
  have hj2 : M₂ (openEdges a) ≤ 3 ^ j := ((le_max_right _ _).trans (le_max_left _ _)).trans hj
  have hj3 : M₃ (openEdges a) ≤ 3 ^ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have hj4 : M₄ (openEdges a) ≤ 3 ^ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hres : ∀ m, j ≤ m → PartitionResolved (openEdges a) ⟨m, 0⟩ := by
    intro m hm z hz
    have hz' : z ∈ triadicCubeFinset d m 0 := mem_cubeFinset_iff_vertices.2 hz
    have := hω₃ m (hj3.trans (hle m hm)) z hz'
    show (partitionCube (openEdges a) z).scale ≤ m
    omega
  have hκ : 0 < theta d (openProbability P₀) / 2 := by positivity
  have hsub : ∀ m, j ≤ m → ∀ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, x ∈ C.supp := by
    intro m hm x hx
    obtain ⟨x₀, hx₀⟩ := exists_mem_cubeFinset_of_clusterCubeDensity hd0 C hκ (hω₄ hU)
      (hj4.trans (hle m hm))
    exact mem_supp_of_mem_crossingClusterVertices hd0 hP (hres m hm) C hinf
      (mem_cubeFinset_iff_vertices.1 hx₀) x₀.2 hx
  have hsucc : ∀ m, j ≤ m → ∀ x ∈ triadicCubeFinset d m 0, x ∈ C.supp →
      x ∈ crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩ := fun m hm x hx hxC =>
    mem_crossingClusterVertices_succ hd0 hP C hinf (hω₃ m (hj3.trans (hle m hm))) hx hxC
  have h02 : crossingClusterVertices (openEdges a) ⟨j, 0⟩ ⊆ crossingClusterVertices (openEdges a)
      ⟨j + 2, 0⟩ := by
    intro x hx
    have hxC := hsub j le_rfl x hx
    have hx1 : x ∈ triadicCubeFinset d (j + 1) 0 :=
      mem_cubeFinset_mono (by omega) (mem_cubeFinset_of_mem_crossingClusterVertices hx)
    exact hsucc (j + 1) (by omega) x hx1 hxC
  have hharm := harm_on_cube_of_isEnvHarmonicInBall hd0 hu hjR
  -- the Meyers estimate
  have hω₁' := hω₁ (j + 1) (hj1.trans (hle (j + 1) (by omega)))
  have hsize : ∀ z ∈ cube (j + 1) (0 : Vertex d), sc (openEdges a) z ≤ j + 1 := fun z hz => by
    have := two_mul_le_of_three_pow_le_rpow_half' (hω₁'.2.1 z hz)
    omega
  have hmemenl : ∀ b ∈ enl 1 j (0 : Vertex d), b ∈ triadicCubeFinset d (j + 1) 0 := by
    intro b hb
    rw [enl_one_zero_eq_cube_succ] at hb
    exact mem_cubeFinset_of_mem_cube_zero hb
  have hMeyj := hMey a (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩)
    (Rigidity.Section3.extend C u) j 0 (sc (openEdges a)) (fun p0 ha b hab hb => by
      have hbV : b ∈ (⟨j + 2, 0⟩ : TriadicCube d).vertices :=
        mem_cubeFinset_iff_vertices.1 (mem_cubeFinset_mono (by omega) (hmemenl b hb))
      exact mem_crossingClusterVertices.2
        (mem_crossingCluster_of_adj (mem_crossingClusterVertices.1 ha) hbV hab))
    (fun p0 ha hae _ => by
      have haC := hsub (j + 2) (by omega) p0 ha
      exact hharm p0 haC (mem_cubeFinset_mono (by omega) (hmemenl p0 hae)))
    hcell hnb (fun z hz => by
      rw [enl_one_zero_eq_cube_succ] at hz ⊢
      intro w hw'
      have hle' := hsize z hz
      have h1 : w ∈ cube (j + 1) z := cube_mono hle' z hw'
      rw [cube_eq_of_mem hz] at h1
      exact h1)
    (fun k y hk _ => hrh k y hk) (hω₁ j hj1).1
  -- the moments of the reach scales
  have hω₂j := hω₂ j hj2
  have hfin : ∀ x ∈ cube j (0 : Vertex d), partitionReach (openEdges a) x ≠ ⊤ := fun x hx =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hω₂j.2.2.2 x hx)
  have hreach := sum_reachScale_rpow_le_of_reach hd0 hP (hres j le_rfl) hτ hfin hω₂j.2.2.1 hKr
  have hreach' : ∑ z ∈ crossingClusterVertices (openEdges a) ⟨j, 0⟩,
      (((3 : ℝ) ^ (partitionCoarseData hd0 hP ⟨j, 0⟩ (hres j le_rfl)).reachScale z) ^
        ((2 : ℝ) * d)) ^ Real.conjExponent (1 + ε / 2) ≤ Kr * ((3 : ℝ) ^ j) ^ d := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) hreach
    rw [← Real.rpow_mul (by positivity)]
  exact coarseComparison_on_cube_env a hd0 hP C u (hres j le_rfl) h02 (hsub (j + 2) (by omega))
    (hsucc (j + 2) (by omega)) hharm hq hCM hKr hMeyj hreach'

end Rigidity.Conductance
