import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneInputsEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralTheoremOne

/-!
# Theorem 1 with conductances: the discrete homogenized solution

The weighted version of `canonicalCubeHomogenizationError_of_inputs`
(`Proofs/Dirichlet/GeneralTheoremOne.lean`): from the mesoscopic convergence of `μ` and `ν`
(`EnvMesoscopicConvergence`, taken as a hypothesis as in the unit `_of_inputs` theorem; it is proved
from Proposition 5.13 in `envMesoscopicConvergence_of_unif`) and the minimal scales of the partition
(`EnvMinimalScalesUnif`, proved in `envMinimalScalesUnif_holds`), for every environment law with
occupation probability `prob` and `ā = σ I` with `c ≤ σ ≤ c⁻¹`, the homogenized solution
`u_hom = dirichletSolution (σ) (interior of □_m) w̃`, `w̃ = cubeDatum`, satisfies the harmonicity,
boundary, energy and `L²` bounds of Theorem 1, with the scale `𝒳 ≤ O_s(C)` for the law of the
environment. The constants `s, α, C` depend only on `d, λ, prob, p', c` (and on the constants of
the two hypotheses), not on the law.

The changes with respect to the unit theorem:

* `σ` is not chosen from the law but is any number with `c ≤ σ ≤ c⁻¹` and `envAhom h = σ I`, and
  the constants `C₃`, `C_A` are those of `envCube_error_chain_unif`, independent of `σ`;
* the error chain has the `λ⁻¹` factors of `ErrorChainEnv.lean`; its constant is the unit
  `cubeChainBound` for the Poincaré constant `λ⁻¹ K₀` (`envCube_chain_le`), bounded for
  `c ≤ σ ≤ c⁻¹` by `cubeChainBoundBar` with `S = c⁻¹` (`cubeChainBound_le_bar`), so the final
  constant `C` is monotone in `c⁻¹` and `λ⁻¹`;
* the scales are combined with the explicit scale `isOsMaxScale` (`IsOs.max_explicit`).
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Homogenization error with conductances for the canonical solution with the full lattice
boundary datum given by the cluster boundary values and coarsening: constants chosen before the
law, `ā = σ I` with `c ≤ σ ≤ c⁻¹`. -/
def EnvCanonicalCubeHomogenizationError (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (prob : unitInterval) (p' c : ℝ) (hd : 0 < d) : Prop :=
  ∃ s α C : ℝ, 0 < s ∧ 0 < α ∧ 0 < C ∧
    ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
    ∀ σ : ℝ, c ≤ σ → σ ≤ c⁻¹ → envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) →
    ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 0 ≤ X a) ∧
      IsOs (environmentLaw d lam P₀ h.carried) X s C ∧
      ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, ∀ m : ℕ, X a ≤ 3 ^ m →
        ∃ (hP : PartitionEvent (openEdges a)) (hU : PartitionResolved (openEdges a) ⟨m, 0⟩),
          ∀ u : Vertex d → ℝ,
            (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈
              envCubeHarmonic a ⟨m, 0⟩ →
            let uHom := dirichletSolution (constCond fun _ => σ)
              (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u);
              (∀ x ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
                condLaplacian (constCond fun _ => (1 : ℝ)) uHom x = 0) ∧
              (∀ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
                x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube → uHom x = u x) ∧
              innerEdgeEnergy (constCond fun _ => (1 : ℝ)) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
                  uHom / ((3 : ℝ) ^ m) ^ d ≤ C * cubeGradNorm (openEdges a) m p' u ^ 2 ∧
              (3 : ℝ) ^ (-(m : ℝ)) *
                  √((∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
                      (u x - uHom x) ^ 2) / ((3 : ℝ) ^ m) ^ d) ≤
                C * (3 : ℝ) ^ (-(α * m)) * cubeGradNorm (openEdges a) m p' u

/-- **Theorem 1 with conductances, with the canonical homogenized solution**, from the mesoscopic
convergence and the minimal scales. -/
theorem envCanonicalCubeHomogenizationError_of_inputs [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hconv : EnvMesoscopicConvergence d lam prob c) (hms : EnvMinimalScalesUnif d lam prob)
    {p' : ℝ} (hp' : 2 < p') :
    EnvCanonicalCubeHomogenizationError d lam prob p' c (by omega) := by
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdR0 : (0 : ℝ) < d := by linarith
  have hdne : (d : ℝ) ≠ 0 := hdR0.ne'
  have hl : 0 < (lam : ℝ) := lam.2.1
  obtain ⟨sN, αc, Cc, hsN, hαc, hCc, hconvP⟩ := hconv
  obtain ⟨t, ht, htp⟩ : ∃ t : ℝ, 2 < t ∧ t < p' := ⟨(2 + p') / 2, by linarith, by linarith⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨γ, hγ0, hγ, hγt⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 16 ∧ γ * (t / (t - 2)) < 1 := by
    refine ⟨min (1 / 16) ((t - 2) / (2 * t)), lt_min (by norm_num)
      (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
    have ht2 : t - 2 ≠ 0 := by linarith
    have h3 : (t - 2) / (2 * t) * (t / (t - 2)) = 1 / 2 := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero ht0.ne') ht2)]
      ring
    calc min (1 / 16) ((t - 2) / (2 * t)) * (t / (t - 2)) ≤ (t - 2) / (2 * t) * (t / (t - 2)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (by linarith) (by linarith))
      _ = 1 / 2 := h3
      _ < 1 := by norm_num
  obtain ⟨c₀, hc₀0, hc₀α, hc₀h, hc₀t, hc₀γ⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 8 * αc ∧ c₀ ≤ 1 / 2 ∧
      c₀ ≤ 4 * (1 - 2 / t) ∧ c₀ ≤ 4 * γ := by
    have h2t : 2 / t < 1 := (div_lt_one ht0).2 ht
    exact ⟨min (8 * αc) (min (1 / 2) (min (4 * (1 - 2 / t)) (4 * γ))),
      lt_min (by linarith) (lt_min (by norm_num) (lt_min (by linarith) (by linarith))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hc₀ne : c₀ ≠ 0 := hc₀0.ne'
  have hq2 : 0 < p' - 2 := by linarith
  have hqt : 0 < p' - t := by linarith
  have hq2' : 1 ≤ p' / (p' - 2) := by rw [le_div_iff₀ hq2]; linarith
  have hqt' : 1 ≤ p' / (p' - t) := by rw [le_div_iff₀ hqt]; linarith
  obtain ⟨s1, C1, hs1, hC1, hMP1⟩ :=
    hms ((2 * (d : ℝ) - 1) * (p' / (p' - 2)))
      (one_le_mul_of_one_le_of_one_le (by linarith) hq2')
  obtain ⟨s2, C2, hs2, hC2, hMP2⟩ :=
    hms ((2 * (d : ℝ)) * (p' / (p' - 2)) + d) (by
      have : 0 ≤ (2 * (d : ℝ)) * (p' / (p' - 2)) := by positivity
      linarith)
  obtain ⟨s3, C3, hs3, hC3, hMP3⟩ :=
    hms ((t * (d : ℝ) - 1) * (p' / (p' - t)))
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hqt')
  obtain ⟨s4, C4, hs4, hC4, hMP4⟩ :=
    hms ((t * (d : ℝ)) * (p' / (p' - t)) + d) (by
      have : 0 ≤ (t * (d : ℝ)) * (p' / (p' - t)) := by positivity
      linarith)
  obtain ⟨s5, C5, hs5, hC5, hMP5⟩ :=
    hms (96 * (d : ℝ) ^ 2 / c₀) (by
      rw [le_div_iff₀ hc₀0]
      nlinarith)
  obtain ⟨K₀, C₃, CA, hK₀0, hC₃, hCA, hchain⟩ := envCube_error_chain_unif hd lam
  set CM := max (max C1 C2) (max C3 C4)
  have hCM0 : 0 ≤ CM := hC1.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  set A2 := cubeDatumConst d 2 p' CM
  set At := cubeDatumConst d t p' CM
  have hA20 : 0 ≤ A2 := cubeDatumConst_nonneg hCM0
  have hAt0 : 0 ≤ At := cubeDatumConst_nonneg hCM0
  set E := Cc * (3 : ℝ) ^ (7 * αc) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hK₀0' : 0 ≤ (lam : ℝ)⁻¹ * K₀ := by positivity
  have hS1 : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.2 hc1
  set B := cubeChainBoundBar d c⁻¹ E γ t ((lam : ℝ)⁻¹ * K₀) CA A2 At C₃ with hBdef
  set θ1 := isOsMaxScale sN s1 Cc C1 with hθ1def
  have hθ1 : 0 < θ1 := isOsMaxScale_pos hCc
  set θ2 := isOsMaxScale (min sN s1) s2 θ1 C2 with hθ2def
  have hθ2 : 0 < θ2 := isOsMaxScale_pos hθ1
  set θ3 := isOsMaxScale (min (min sN s1) s2) s3 θ2 C3 with hθ3def
  have hθ3 : 0 < θ3 := isOsMaxScale_pos hθ2
  set θ4 := isOsMaxScale (min (min (min sN s1) s2) s3) s4 θ3 C4 with hθ4def
  have hθ4 : 0 < θ4 := isOsMaxScale_pos hθ3
  set θ5 := isOsMaxScale (min (min (min (min sN s1) s2) s3) s4) s5 θ4 C5 with hθ5def
  have hθ5 : 0 < θ5 := isOsMaxScale_pos hθ4
  set θ6 := isOsMaxScale (min (min (min (min (min sN s1) s2) s3) s4) s5) 1 θ5
    (3 ^ 11 * 3 ^ (1 / (1 : ℝ))) with hθ6def
  have hθ6 : 0 < θ6 := isOsMaxScale_pos hθ5
  set sX := min (min (min (min (min (min sN s1) s2) s3) s4) s5) 1 with hsXdef
  have hsX0 : 0 < sX :=
    lt_min (lt_min (lt_min (lt_min (lt_min (lt_min hsN hs1) hs2) hs3) hs4) hs5) one_pos
  set Cf := max (max A2 √(B * 3 ^ (c₀ / 16))) θ6 with hCfdef
  have hCf0 : 0 < Cf := lt_of_lt_of_le hθ6 (le_max_right _ _)
  refine ⟨sX, c₀ / 32, Cf, hsX0, by positivity, hCf0, ?_⟩
  intro P₀ hS hprob σ hσ1 hσ2 hA
  have hσpos : 0 < σ := hc.trans_le hσ1
  have hSσ : 1 / σ ≤ c⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hc hσ1
  have hBB : cubeChainBound d σ E γ t A2 At ((lam : ℝ)⁻¹ * K₀) C₃ CA ≤ B :=
    cubeChainBound_le_bar hσpos hσ2 hS1 hSσ hγt hE0 hA20 hAt0 hK₀0' hCA
  have hB0 : 0 ≤ B := (cubeChainBound_nonneg hσpos hγt hE0 hA20 hAt0 hK₀0' hC₃ hCA).trans hBB
  obtain ⟨N, hNm, -, hNos, hNae⟩ := hconvP P₀ hS hprob σ hσ1 hσ2 hA
  obtain ⟨M1, hM1m, -, hM1os, hM1ae⟩ := hMP1 P₀ hS hprob
  obtain ⟨M2, hM2m, -, hM2os, hM2ae⟩ := hMP2 P₀ hS hprob
  obtain ⟨M3, hM3m, -, hM3os, hM3ae⟩ := hMP3 P₀ hS hprob
  obtain ⟨M4, hM4m, -, hM4os, hM4ae⟩ := hMP4 P₀ hS hprob
  obtain ⟨M5, hM5m, -, hM5os, hM5ae⟩ := hMP5 P₀ hS hprob
  have hmeas := ((((hNm.max hM1m).max hM2m).max hM3m).max hM4m).max hM5m
  have hos1 := IsOs.max_explicit hsN hs1 hCc hC1 hNm hM1m hNos hM1os
  have hos2 := IsOs.max_explicit (lt_min hsN hs1) hs2 hθ1 hC2 (hNm.max hM1m) hM2m hos1 hM2os
  have hos3 := IsOs.max_explicit (lt_min (lt_min hsN hs1) hs2) hs3 hθ2 hC3
    ((hNm.max hM1m).max hM2m) hM3m hos2 hM3os
  have hos4 := IsOs.max_explicit (lt_min (lt_min (lt_min hsN hs1) hs2) hs3) hs4 hθ3 hC4
    (((hNm.max hM1m).max hM2m).max hM3m) hM4m hos3 hM4os
  have hos5 := IsOs.max_explicit (lt_min (lt_min (lt_min (lt_min hsN hs1) hs2) hs3) hs4) hs5
    hθ4 hC5 ((((hNm.max hM1m).max hM2m).max hM3m).max hM4m) hM5m hos4 hM5os
  have hos6 := IsOs.max_explicit (lt_min (lt_min (lt_min (lt_min (lt_min hsN hs1) hs2) hs3) hs4)
    hs5) one_pos hθ5 (by positivity : (0 : ℝ) < 3 ^ 11 * 3 ^ (1 / (1 : ℝ))) hmeas
    (measurable_const (a := (3 : ℝ) ^ 11)) hos5
    (isOs_const (by positivity : (0 : ℝ) < 3 ^ 11) one_pos)
  refine ⟨fun a => max (max (max (max (max (max (N a) (M1 a)) (M2 a)) (M3 a)) (M4 a)) (M5 a))
      (3 ^ 11), hmeas.max measurable_const, fun a => le_max_of_le_right (by positivity),
    IsOs.mono_scale hsX0 hθ6 (le_max_right _ _) (hmeas.max measurable_const) hos6, ?_⟩
  filter_upwards [ae_openEdges hS.carried (partition_estimates hS.two_le hS.supercritical).1,
    hNae, hM1ae, hM2ae, hM3ae, hM4ae, hM5ae] with a hP hN h1 h2 h3 h4 h5
  intro m hXm
  simp only [max_le_iff] at hXm
  obtain ⟨⟨⟨⟨⟨⟨hNm', h1m⟩, h2m⟩, h3m⟩, h4m⟩, h5m⟩, h11⟩ := hXm
  have hm11 : 11 ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h11
  set k := (m + 7) / 8
  have h8k : 8 * k ≤ m + 7 := by omega
  have hmk : m ≤ 8 * k := by omega
  have hscale : ∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices,
      ((partitionCube (openEdges a) x).scale : ℝ) ≤ c₀ / (96 * d) * ((m : ℝ) + 1) := fun x hx =>
    scale_le_of_three_pow_le hc₀0 hdR0
      ((h5 (m + 1) (h5m.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)))).2 x hx)
  set k₀ := ⌊c₀ / (96 * d) * ((m : ℝ) + 1)⌋₊
  have hk₀sc : ∀ x ∈ (⟨m + 1, 0⟩ : TriadicCube d).vertices,
      (partitionCube (openEdges a) x).scale ≤ k₀ :=
    fun x hx => Nat.le_floor (hscale x hx)
  have hk₀r : (k₀ : ℝ) ≤ c₀ / (96 * d) * ((m : ℝ) + 1) := Nat.floor_le (by positivity)
  have hk₀k : k₀ ≤ k := floor_le_div_eight hc₀0 hc₀h hdR m
  have hk₀m : k₀ ≤ m := hk₀k.trans (by omega)
  have hU : PartitionResolved (openEdges a) ⟨m, 0⟩ := fun z hz =>
    (hk₀sc z (origin_vertices_subset_succ' m hz)).trans hk₀m
  have hbig : 2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 3 ^ m := by
    have h4k : 4 * k + 2 ≤ m := by omega
    have ha : 3 ^ k ≤ 3 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ha3 : 3 ≤ 3 ^ (4 * k) :=
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (3 ^ (4 * k) + 3) + 3 * 3 ^ k ≤ 9 * 3 ^ (4 * k) := by linarith only [ha, ha3]
      _ = 3 ^ (4 * k + 2) := by ring
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) h4k
  have hconvT := hN m hNm'
  have hμ : ∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
      ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + envCubeMu a T q| ≤
        Cc * (3 : ℝ) ^ (-(αc * m)) * ∑ j, q j ^ 2 := by
    intro T hT hTs q
    have h := (hconvT T hT hTs q 0).1
    rw [hA, smul_one_inv_mulVec_eq hσpos.ne'] at h
    rw [show (∑ j, q j ^ 2 / σ) / 2 + envCubeMu a T q = envCubeMu a T q + (∑ j, q j ^ 2 / σ) / 2
      from add_comm _ _]
    refine h.trans (le_of_eq ?_)
    ring
  have hν : ∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
      ∀ ξ : Fin d → ℝ, |envCubeNu a T ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤
        Cc * (3 : ℝ) ^ (-(αc * m)) * ∑ j, ξ j ^ 2 := by
    intro T hT hTs ξ
    have h := (hconvT T hT hTs 0 ξ).2
    rw [hA, smul_one_mulVec_eq] at h
    refine h.trans (le_of_eq ?_)
    ring
  have hε : Cc * (3 : ℝ) ^ (-(αc * m)) ≤ E * ((3 : ℝ) ^ k) ^ (-c₀) := by
    have hexp : -(αc * m) ≤ 7 * αc + -(c₀ * k) := by
      have h1 : (8 * k : ℝ) ≤ m + 7 := by exact_mod_cast h8k
      have h2 : c₀ * k ≤ 8 * αc * k := mul_le_mul_of_nonneg_right hc₀α (by positivity)
      have h3 : 8 * αc * k ≤ αc * (m + 7) := by
        have := mul_le_mul_of_nonneg_left h1 hαc.le
        linarith only [this]
      linarith only [h2, h3]
    calc Cc * (3 : ℝ) ^ (-(αc * m)) ≤ Cc * (3 : ℝ) ^ (7 * αc + -(c₀ * k)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            hCc.le
      _ = E * ((3 : ℝ) ^ k) ^ (-c₀) := by
        rw [Real.rpow_add (by norm_num), ← Real.rpow_natCast (3 : ℝ) k,
          ← Real.rpow_mul (by norm_num), show (k : ℝ) * -c₀ = -(c₀ * k) by ring, hEdef, mul_assoc]
  have hm1 := ((h1 m h1m).1).trans
    ((le_max_left C1 C2).trans (le_max_left (max C1 C2) (max C3 C4)))
  have hm2 := ((h2 m h2m).1).trans
    ((le_max_right C1 C2).trans (le_max_left (max C1 C2) (max C3 C4)))
  have hm3 := ((h3 m h3m).1).trans
    ((le_max_left C3 C4).trans (le_max_right (max C1 C2) (max C3 C4)))
  have hm4 := ((h4 m h4m).1).trans
    ((le_max_right C3 C4).trans (le_max_right (max C1 C2) (max C3 C4)))
  refine ⟨hP, hU, fun u hu => ?_⟩
  set M := cubeGradNorm (openEdges a) m p' u
  have hM0 : 0 ≤ M := cubeGradNorm_nonneg (openEdges a) m p' u
  have hd2 := sum_abs_grad_cubeDatum_rpow_div_le hd0 hP hU (s := 2) (p' := p') (CM := CM)
    (by norm_num) hp' hm1 hm2 u
  have hdt := sum_abs_grad_cubeDatum_rpow_div_le hd0 hP hU (s := t) (p' := p') (CM := CM)
    (by linarith) htp hm3 hm4 u
  simp only [Real.rpow_two, sq_abs] at hd2
  have hS2div : innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum hd0 hP m hU u) /
      ((3 : ℝ) ^ m) ^ d ≤ A2 * M ^ 2 := hd2
  have hS2 : innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum hd0 hP m hU u) ≤
      ((3 : ℝ) ^ m) ^ d * (A2 * M ^ 2) :=
    ((div_le_iff₀ (by positivity)).1 hS2div).trans_eq (mul_comm _ _)
  have hSt : innerRpowSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum hd0 hP m hU u) t /
      ((3 : ℝ) ^ m) ^ d ≤ At * M ^ t := hdt
  have hc := hchain hσpos a hP m k k₀ hk₀k hbig hk₀sc hU (by positivity) hμ hν hγ0 hγ ht hγt u hu
  have hb := envCube_chain_le (by omega : 1 ≤ d) (k₀ := k₀) (l := (lam : ℝ)) hl hσpos ht hγ0
    hγt hE0 hA20 hAt0 hM0 hK₀0 hC₃ hCA hc₀h hc₀t hc₀γ h8k hε (innerSqSum_nonneg _ _) hS2
    (innerRpowSum_nonneg _ _ _) hSt
  have hb2 := hb.trans (mul_le_mul_of_nonneg_right hBB (by positivity))
  have hrate := cube_three_pow_rate_le hd0 hc₀0 hmk hk₀r
  set R := (3 : ℝ) ^ (-(c₀ / 32 * (m : ℝ)))
  have hsum : ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
      (u x - dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u) x) ^ 2 ≤
      B * 3 ^ (c₀ / 16) * (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2 * R ^ 2) := by
    refine (hc.trans hb2).trans ?_
    calc B * ((((3 : ℝ) ^ k₀) ^ (3 * d)) ^ 2 *
          (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2 * ((3 : ℝ) ^ k) ^ (-c₀)))
        = B * (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2) *
          ((((3 : ℝ) ^ k₀) ^ (3 * d)) ^ 2 * ((3 : ℝ) ^ k) ^ (-c₀)) := by ring
      _ ≤ B * (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2) * (3 ^ (c₀ / 16) * R ^ 2) :=
          mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = B * 3 ^ (c₀ / 16) * (((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * M ^ 2 * R ^ 2) := by ring
  refine ⟨fun x hx => condLaplacian_constCond_one_eq_zero hd0 hσpos _ _ hx,
    fun x hx hxi => ?_, ?_, ?_⟩
  · rw [dirichletSolution_eq_of_not_mem _ _ _ hxi]
    exact boundaryInterpolation_of_mem _ u (Finset.mem_filter.2 ⟨hx, hxi⟩)
  · calc innerEdgeEnergy (constCond fun _ => (1 : ℝ)) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
          (dirichletSolution (constCond fun _ => σ)
            (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u)) /
            ((3 : ℝ) ^ m) ^ d
        ≤ innerSqSum (⟨m, 0⟩ : TriadicCube d).toIntegerCube (cubeDatum hd0 hP m hU u) /
            ((3 : ℝ) ^ m) ^ d :=
          div_le_div_of_nonneg_right (innerEdgeEnergy_constCond_one_le hd0 hσpos _ _)
            (by positivity)
      _ ≤ A2 * M ^ 2 := hS2div
      _ ≤ Cf * M ^ 2 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
          (sq_nonneg _)
  · set Bs := √(B * 3 ^ (c₀ / 16))
    have hBs : Bs ^ 2 = B * 3 ^ (c₀ / 16) := Real.sq_sqrt (by positivity)
    have hBs0 : 0 ≤ Bs := Real.sqrt_nonneg _
    have hR0 : 0 ≤ R := by positivity
    have hdiv : (∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
        (u x - dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
            (cubeDatum hd0 hP m hU u) x) ^ 2) /
          ((3 : ℝ) ^ m) ^ d ≤ (Bs * (3 : ℝ) ^ m * M * R) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine hsum.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, hBs]
      ring
    have hsq := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
    have h3m : (3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ m = 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
    calc _ ≤ (3 : ℝ) ^ (-(m : ℝ)) * (Bs * (3 : ℝ) ^ m * M * R) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Bs * R * M := by
          rw [show (3 : ℝ) ^ (-(m : ℝ)) * (Bs * (3 : ℝ) ^ m * M * R) =
            ((3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ m) * (Bs * R * M) by ring, h3m, one_mul]
      _ ≤ Cf * R * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) hR0) hM0

end Rigidity.Conductance
