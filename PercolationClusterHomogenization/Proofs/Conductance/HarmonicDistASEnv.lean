import PercolationClusterHomogenization.Proofs.Conductance.CoarseBoundASEnv
import PercolationClusterHomogenization.Proofs.Conductance.FixedMeyersOnCubesEnv
import PercolationClusterHomogenization.Proofs.Conductance.HarmonicDistEnv
import PercolationClusterHomogenization.Proofs.Conductance.DiscreteTheoremOneEnv
import PercolationClusterHomogenization.Proofs.Conductance.GradNormBoundEnv
import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneInputsEnv
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDistAS
import PercolationClusterHomogenization.Proofs.Conductance.DensityUniquenessLeOne

/-!
# The harmonic approximation (7.7) of the coarsened function on triadic cubes, almost surely, with
conductances

The weighted version of `Proofs/Regularity/GeneralHarmonicDistAS.lean` (Armstrong and Dario, proof
of Lemma 7.1, Steps 1 and 2) for conductances in `{0} ∪ [λ, 1]`.
`envCubeHarmonicDistAS_holds` is the statement `EnvCubeHarmonicDistAS`: there are `s, θ, C₁, α > 0`
depending only on `d, λ, 𝔭` such that for every law `P₀` with occupation probability `𝔭` there is
a minimal scale `𝒳 ≤ O_s(θ)` for the law of the environment above which, for `u` `a`-harmonic on
`𝒞_∞ ∩ B_R` (`IsEnvHarmonicInBall`), `√d 3^{j+4} ≤ R`,
`inf_{w ∈ Ā(□_j)} ‖[u]_𝒫 - w‖_{L̲²(□_j)} ≤ C₁ 3^{-jα} inf_c ‖u - c‖_{L̲²(C_*(□_{j+3}))}`,
with `Ā(□_j)` the functions harmonic for the lattice Laplacian on `□_j`.

The proof is that of the unit file with the weighted inputs: Theorem 1 with conductances and the
discrete homogenized solution (`envCubeHomogenizationError_holds`, whose scale depends on `P₀`
through `ā`), the gradient norm bound (`cubeGradNorm_le_env`, with `λ⁻¹` under the square root of
its constant `c`), the cells of the reverse Hölder partition with `rhGoodLam lam A₀`
(`cubeRegularityScalesLam_fixed_holds`), the Meyers estimate with a fixed cell moment for the
weighted Laplacian (`exists_fixed_meyers_cube_scale_env` of `FixedMeyersOnCubesEnv.lean`, with
`ε` and `K` chosen before `P₀`) and the conductance-free
inputs (minimal scales of Proposition 2.4, density of the infinite cluster for `𝔭 ≤ 1`). The
comparison of `[u]_𝒫` with the homogenized solution on one cube is the unit
`cubeHarmonicDist_le_of_theoremOne_cube`, used as it is at `ω = openEdges a`. The minimal scale is
the maximum of the minimal scale of Theorem 1 and of a function of the open edges
(`IsOsBond.comp_openEdges`, `IsOs.max_explicit`), so that `s` and `θ` are explicit and independent
of `P₀`.
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.External
open Rigidity.Percolation Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster
open Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Regularity
open scoped Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The harmonic approximation (7.7) of the proof of Armstrong–Dario, Lemma 7.1, with conductances,
on the cubes `□_j` of `ℤᵈ`: the constants `s, θ, C₁, α` are chosen before the law `P₀`, which has
occupation probability `𝔭`; the minimal scale `𝒳 ≤ O_s(θ)` is for the law of the environment (it
contains the scale of Theorem 1, which depends on `P₀` through `ā`); above it, for `u` `a`-harmonic
on `𝒞_∞ ∩ B_R`, `√d 3^{j+4} ≤ R`. -/
def EnvCubeHarmonicDistAS (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (prob : unitInterval) : Prop :=
  ∃ s θ C₁ α : ℝ, 0 < s ∧ 0 < θ ∧ 0 ≤ C₁ ∧ 0 < α ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 0 ≤ X a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
        ∀ hU : HasUniqueInfiniteOpenComponent (openEdges a),
        ∀ R : ℝ, ∀ u : uniqueInfiniteComponent hU → ℝ,
          IsEnvHarmonicInBall a (uniqueInfiniteComponent hU) R u →
          ∀ j : ℕ, X a ≤ 3 ^ j → Real.sqrt d * 3 ^ (j + 4) ≤ R →
            cubeHarmonicDist d j (partitionCoarse (uniqueInfiniteComponent hU) u) ≤
              C₁ / ((3 : ℝ) ^ j) ^ α * clusterCubeOsc (uniqueInfiniteComponent hU) u (j + 3)

/-- **The harmonic approximation (7.7) on triadic cubes almost surely, with conductances**, from
Theorem 1 with conductances and the discrete homogenized solution and the minimal scales of
Proposition 2.4, for `𝔭_c(d) < 𝔭 ≤ 1`, `d ≥ 2`. The constant is the unit one with `c` of
`cubeGradNorm_le_env` (`λ⁻¹` under the square root) and the constant `Ch` of Theorem 1 with
conductances. -/
theorem envCubeHarmonicDistAS_holds [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ))
    (hp1 : (prob : ℝ) ≤ 1) : EnvCubeHarmonicDistAS d lam prob := by
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hl : (0 : ℝ) < lam := lam.2.1
  obtain ⟨s₃, θ₃, hs₃, hθ₃, M₃, hM₃m, hM₃0, hM₃os, hM₃ae⟩ := cubePartitionSizeScale_holds hd hpc
  obtain ⟨A₀, ε, K₁, CM, θ₁, hε, hK₁, hCM, hθ₁, hscale₁⟩ :=
    exists_fixed_meyers_cube_scale_env hd lam hpc
  obtain ⟨s₁, M₁, hM₁m, hM₁0, hM₁os, hM₁ae⟩ := hscale₁
  let r₁ := cubeRegularityExponent d (2 * d) (1 / 2)
  have hr₁ : 0 < r₁ := cubeRegularityExponent_pos d _ (by norm_num)
  have hq : 1 < 1 + ε / 2 := by linarith
  obtain ⟨sh, αh, Ch, hsh, hαh, hCh, hXh⟩ :=
    envCubeHomogenizationError_holds hd lam hpc (p' := 2 * (1 + ε / 2)) (by linarith)
  obtain ⟨α', hα'def⟩ : ∃ a : ℝ, a = min αh 1 := ⟨_, rfl⟩
  have hα'0 : 0 < α' := by rw [hα'def]; exact lt_min hαh one_pos
  have hα'α : α' ≤ αh := by rw [hα'def]; exact min_le_left _ _
  have hα'1 : α' ≤ 1 := by rw [hα'def]; exact min_le_right _ _
  obtain ⟨β, hβdef⟩ : ∃ b : ℝ, b = α' / (2 * d) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβdef]; positivity
  have hβα : d * β ≤ αh := by
    rw [hβdef, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hβ1 : β ≤ 1 / 2 := by
    rw [hβdef, div_le_iff₀ (by positivity)]; nlinarith
  have ht₆ : 1 ≤ d / β - d := by
    rw [hβdef, div_div_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hα'0]
    nlinarith
  obtain ⟨r₆, C₆, hr₆, hC₆, M₆, hM₆m, hM₆0, hM₆os, hM₆ae⟩ :=
    Rigidity.Dirichlet.cubeMinimalScales_holds hd hpc _ ht₆
  have hθp : 0 < theta d prob := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d prob hpc
  obtain ⟨s₄, θ₄, hs₄, hθ₄, hcube⟩ := exists_clusterCubeDensity_of_concentration hd prob
    (cluster_density_concentration_le_one d hd prob hpc hp1) (Real.sqrt d)
  obtain ⟨M₄, hM₄m, hM₄0, hM₄os, hM₄ae⟩ := hcube 0
  -- the minimal scale of the open edges
  obtain ⟨θb, hθb, hb⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs₃ hs₄ hθ₃ hθ₄ hM₃m hM₄m
    hM₃os hM₄os
  obtain ⟨θc, hθc, hc⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hr₆ hr₆ hC₆ (by positivity)
    hM₆m measurable_const hM₆os
    (isOsBond_const (p := prob) (d := d) (by positivity : (0 : ℝ) < 3 ^ (d + 7)) hr₆)
  obtain ⟨θab, hθab, hab⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hr₁ (lt_min hs₃ hs₄) hθ₁
    hθb hM₁m (hM₃m.max hM₄m) hM₁os hb
  obtain ⟨θX, hθX, hXos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max
    (lt_min hr₁ (lt_min hs₃ hs₄)) (lt_min hr₆ hr₆) hθab hθc
    (hM₁m.max (hM₃m.max hM₄m)) (hM₆m.max measurable_const) hab hc
  have hsX : 0 < min (min r₁ (min s₃ s₄)) (min r₆ r₆) :=
    lt_min (lt_min hr₁ (lt_min hs₃ hs₄)) (lt_min hr₆ hr₆)
  have hXm : Measurable fun ω : Configuration d => max (max (M₁ ω) (max (M₃ ω) (M₄ ω)))
      (max (M₆ ω) (3 ^ (d + 7))) :=
    (hM₁m.max (hM₃m.max hM₄m)).max (hM₆m.max measurable_const)
  -- the constant
  set c : ℝ := CM ^ (1 / (2 * (1 + ε / 2))) * √(8 * d * 3 ^ d / lam) with hcdef
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = √(9 * c ^ 2 * (2 * 3 ^ d * Ch ^ 2 + 2 * (d : ℝ) ^ 2 * 4 ^ d *
      (10 * (d : ℝ)) ^ d * ((3 : ℝ) ^ (d + 3)) ^ d * Ch)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; exact Real.sqrt_nonneg _
  refine ⟨min (min (min r₁ (min s₃ s₄)) (min r₆ r₆)) sh,
    isOsMaxScale (min (min r₁ (min s₃ s₄)) (min r₆ r₆)) sh θX Ch, K, β / 2,
    lt_min hsX hsh, isOsMaxScale_pos hθX, hK0, by positivity, fun P₀ h hp => ?_⟩
  subst hp
  obtain ⟨σ, -, -, -, Xh, hXhm, hXh0, hXhos, hXhae⟩ := hXh P₀ h rfl
  refine ⟨fun a => max (max (M₁ (openEdges a)) (max (M₃ (openEdges a)) (M₄ (openEdges a))))
      (max (M₆ (openEdges a)) (3 ^ (d + 7))) ⊔ Xh a,
    (hXm.comp measurable_openEdges).max hXhm,
    fun a => (hXh0 a).trans (le_max_right _ _),
    IsOs.max_explicit hsX hsh hθX hCh (hXm.comp measurable_openEdges) hXhm
      (IsOsBond.comp_openEdges h.carried hXm hXos) hXhos, ?_⟩
  filter_upwards [hM₁ae P₀ h rfl, ae_openEdges h.carried hM₃ae,
    ae_openEdges h.carried hM₄ae, ae_openEdges h.carried hM₆ae, hXhae] with
    a hω₁' hω₃' hω₄ hω₆ hωh hU
  obtain ⟨hP, hω₃⟩ := hω₃'
  obtain ⟨-, -, -, hω₁⟩ := hω₁'
  set C := uniqueInfiniteComponent hU with hCdef
  intro R u hu j hj hjR
  have hinf := uniqueInfiniteComponent_infinite hU
  have hjh : Xh a ≤ 3 ^ j := (le_max_right _ _).trans hj
  have hjc : max (max (M₁ (openEdges a)) (max (M₃ (openEdges a)) (M₄ (openEdges a))))
      (max (M₆ (openEdges a)) (3 ^ (d + 7))) ≤ 3 ^ j := (le_max_left _ _).trans hj
  have hjc1 : max (M₁ (openEdges a)) (max (M₃ (openEdges a)) (M₄ (openEdges a))) ≤ 3 ^ j :=
    (le_max_left _ _).trans hjc
  have hj1 : M₁ (openEdges a) ≤ 3 ^ j := (le_max_left _ _).trans hjc1
  have hj3 : M₃ (openEdges a) ≤ 3 ^ j :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hjc1
  have hj4 : M₄ (openEdges a) ≤ 3 ^ j :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hjc1
  have hj6 : M₆ (openEdges a) ≤ 3 ^ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hjc
  have hj7 : (3 : ℝ) ^ (d + 7) ≤ 3 ^ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hjc
  have hj7' : d + 7 ≤ j := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hj7
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have hid : d ≤ i := by omega
  have hle : ∀ m, i + 2 ≤ m → (3 : ℝ) ^ (i + 2) ≤ 3 ^ m := fun m hm =>
    pow_le_pow_right₀ (by norm_num) hm
  have hres : ∀ m, i + 2 ≤ m → PartitionResolved (openEdges a) ⟨m, 0⟩ := by
    intro m hm z hz
    have hz' : z ∈ triadicCubeFinset d m 0 := mem_cubeFinset_iff_vertices.2 hz
    have := hω₃ m (hj3.trans (hle m hm)) z hz'
    show (partitionCube (openEdges a) z).scale ≤ m
    omega
  have hκ : 0 < theta d (openProbability P₀) / 2 := by positivity
  have hsub : ∀ m, i + 2 ≤ m → ∀ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, x ∈ C.supp := by
    intro m hm x hx
    obtain ⟨x₀, hx₀⟩ := exists_mem_cubeFinset_of_clusterCubeDensity hd0 C hκ (hω₄ hU)
      (hj4.trans (hle m hm))
    exact mem_supp_of_mem_crossingClusterVertices hd0 hP (hres m hm) C hinf
      (mem_cubeFinset_iff_vertices.1 hx₀) x₀.2 hx
  have hsucc : ∀ m, i + 2 ≤ m → ∀ x ∈ triadicCubeFinset d m 0, x ∈ C.supp →
      x ∈ crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩ := fun m hm x hx hxC =>
    mem_crossingClusterVertices_succ hd0 hP C hinf (hω₃ m (hj3.trans (hle m hm))) hx hxC
  have hincl : ∀ m n, i + 2 ≤ m → m < n →
      crossingClusterVertices (openEdges a) ⟨m, 0⟩ ⊆
        crossingClusterVertices (openEdges a) ⟨n, 0⟩ := by
    intro m n hm hmn x hx
    have hxC := hsub m hm x hx
    have hx1 : x ∈ triadicCubeFinset d (n - 1) 0 :=
      mem_cubeFinset_mono (by omega) (mem_cubeFinset_of_mem_crossingClusterVertices hx)
    have := hsucc (n - 1) (by omega) x hx1 hxC
    rwa [show n - 1 + 1 = n by omega] at this
  have hjR' : Real.sqrt d * 3 ^ (i + 3 + 3) ≤ R := by
    rw [show i + 3 + 3 = i + 2 + 4 by ring]; exact hjR
  have hharm6 := harm_on_cube_of_isEnvHarmonicInBall hd0 hu hjR'
  have hharm5 : ∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (i + 2 + 3) 0 →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0 := fun x hx hxs =>
    hharm6 x hx (mem_cubeFinset_mono (by omega) hxs)
  -- the scales of the partition cubes
  have hsize6 : ∀ m : ℕ, i + 2 ≤ m → ∀ y ∈ triadicCubeFinset d m 0,
      (3 : ℝ) ^ (partitionCube (openEdges a) y).scale ≤ ((3 : ℝ) ^ m) ^ β := by
    intro m hm y hy
    have hb6 := (hω₆ m (hj6.trans (hle m hm))).2 y (mem_cubeFinset_iff_vertices.1 hy)
    have e : (d : ℝ) * m / (d + (d / β - d)) = β * m := by
      rw [show (d : ℝ) + (d / β - d) = d / β by ring]
      field_simp
    rw [e] at hb6
    rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ) β]
    exact hb6
  have htwo : ∀ m : ℕ, i + 2 ≤ m → ∀ y ∈ triadicCubeFinset d m 0,
      (partitionCube (openEdges a) y).scale * 2 ≤ m := by
    intro m hm y hy
    refine two_mul_le_of_three_pow_le_rpow_half' ((hsize6 m hm y hy).trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hβ1
  have hsc : ∀ x ∈ triadicCubeFinset d (i + 2 + 3) 0,
      (partitionCube (openEdges a) x).scale ≤ i + 2 :=
    fun x hx => by have := htwo (i + 2 + 3) (by omega) x hx; omega
  have hsmall : ∀ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCube (openEdges a) y).scale ≤ i :=
    fun y hy => by have := htwo (i + 2) le_rfl y hy; omega
  have hδ : ∀ y ∈ triadicCubeFinset d (i + 3) 0,
      (3 : ℝ) ^ (partitionCube (openEdges a) y).scale ≤ ((3 : ℝ) ^ (i + 3)) ^ β :=
    hsize6 (i + 3) (by omega)
  have hin : ∀ x, x ∈ C.supp → (∀ k, 2 * |x k| < 17 * 3 ^ (i + 2)) →
      x ∈ crossingClusterVertices (openEdges a) ⟨i + 2 + 3, 0⟩ := fun x hxC hx =>
    mem_crossingClusterVertices_inner_cube hd0 hP C hinf hsc hxC hx
  -- the Meyers estimate
  have hMeyj := (hω₁ (i + 3) (hj1.trans (hle _ (by omega)))).2.2 C u
    (hsub (i + 3 + 2) (by omega)) hharm6
  -- Theorem 1 at the scale `i + 3`
  obtain ⟨-, -, hfun⟩ := hωh (i + 3) (hjh.trans (hle _ (by omega)))
  have hharm3 := extend_mem_envCubeHarmonic (U := ⟨i + 3, 0⟩) C (u := u)
    fun x hxV _ => hharm6 x (hsub (i + 3) (by omega) x hxV)
      (mem_cubeFinset_mono (by omega) (mem_cubeFinset_of_mem_crossingClusterVertices hxV))
  obtain ⟨w, hw, -, hE, hL⟩ := hfun (Rigidity.Section3.extend C u) hharm3
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = cubeGradNorm (openEdges a) (i + 3) (2 * (1 + ε / 2))
      (Rigidity.Section3.extend C u) := ⟨_, rfl⟩
  rw [← hMdef] at hE hL
  have hM0 : 0 ≤ M := by rw [hMdef]; exact cubeGradNorm_nonneg _ _ _ _
  have hMb : ∀ c0 : ℝ, M ≤ c / 3 ^ (i + 2) *
      clusterCubeL2 (openEdges a) (i + 2 + 3) (fun x => Rigidity.Section3.extend C u x - c0) := by
    intro c0
    have hMb := cubeGradNorm_le_env a C u (j := i + 2) (hincl _ _ (by omega) (by omega))
      (hsub (i + 2 + 3) (by omega)) hin hharm5 hq hCM hMeyj c0
    rw [hMdef]
    exact hMb
  have hfin := cubeHarmonicDist_le_of_theoremOne_cube hd0 hP C u hid (hres (i + 3) (by omega))
    hw hβ0 hβα hβ1 hδ hsmall hCh.le hM0 hE hL hMb
  rw [← hKdef] at hfin
  exact hfin

end Rigidity.Conductance
