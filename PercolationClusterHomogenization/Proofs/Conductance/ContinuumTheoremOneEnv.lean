import PercolationClusterHomogenization.Proofs.Conductance.HomogenizedBridgeEnv
import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneEnv
import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneStatement
import PercolationClusterHomogenization.Proofs.Conductance.UniformNuLowerEnv
import PercolationClusterHomogenization.Proofs.Conductance.CubeMinimalScalesEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumTheoremOne

/-!
# Theorem 1 with conductances: the continuum homogenized solution

The weighted version of `cubeContinuumHomogenizationError_holds`
(`Proofs/Dirichlet/ContinuumTheoremOne.lean`). On the good event of the canonical theorem with
conductances (`envCanonicalCubeHomogenizationError_of_inputs`), the continuum chain of the unit
theorem is conductance-free and is reused for the open edges `openEdges a`: the lattice datum is
the same, the discrete solution is harmonic for the unit conductance, and the scales of the
unit chain (higher integrability of the homogenized solution and of the mollified datum, minimal
scales of the partition) are transported to the law of the environment by `IsOsBond.comp_openEdges`
and `ae_openEdges`. The homogenized equation for `ā = σ I` is that of the unit `ā = σ' I`
(`isEnvHomogenizedHarmonic_iff`). The only hypothesis besides the uniform bounds on `σ` is the
mesoscopic convergence (the content of Proposition 5.13).
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open PercolationClusterHomogenization.Continuum
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The uniform bounds on `σ`** from `envCubeAhom_bounds_unif`: there is `c ∈ (0, 1]` with
`c ≤ σ ≤ c⁻¹` whenever `ā = σ I`, for every law with occupation probability `prob`. -/
theorem exists_envAhom_unif_bounds [NeZero d] (hd : 2 ≤ d) {prob : unitInterval}
    (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ σ : ℝ,
        envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → c ≤ σ ∧ σ ≤ c⁻¹ := by
  obtain ⟨σlo, σhi, hlo, hb⟩ := envCubeAhom_bounds_unif (lam := lam) hd hpc
  have hM : 0 < max σhi 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min (min σlo (max σhi 1)⁻¹) 1, lt_min (lt_min hlo (inv_pos.2 hM)) one_pos,
    min_le_right _ _, fun P₀ h hp σ hσ => ?_⟩
  obtain ⟨h1, h2⟩ := hb P₀ h hp σ (by rw [← envAhom_eq_envCubeAhom]; exact hσ)
  refine ⟨((min_le_left _ _).trans (min_le_left _ _)).trans h1, ?_⟩
  have hc0 : 0 < min (min σlo (max σhi 1)⁻¹) 1 := lt_min (lt_min hlo (inv_pos.2 hM)) one_pos
  have hcm : min (min σlo (max σhi 1)⁻¹) 1 ≤ (max σhi 1)⁻¹ :=
    (min_le_left _ _).trans (min_le_right _ _)
  calc σ ≤ max σhi 1 := h2.trans (le_max_left _ _)
    _ = ((max σhi 1)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (min (min σlo (max σhi 1)⁻¹) 1)⁻¹ := inv_anti₀ hc0 hcm

/-- **Armstrong and Dario, Theorem 1 (AD18.tex:428–455), conductances in `{0} ∪ [λ, 1]`, with the
continuum homogenized solution**, from the mesoscopic convergence at `c` (the content of
Proposition 5.13) and the uniform bounds `c ≤ σ ≤ c⁻¹` on `ā = σ I`
(`exists_envAhom_unif_bounds`). The minimal scales of the partition are proved. -/
theorem envCubeContinuumHomogenizationError_of_mesoscopic [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) {p' : ℝ} (hp' : 2 < p')
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hσ : ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
      openProbability P₀ = prob → ∀ σ : ℝ,
        envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) → c ≤ σ ∧ σ ≤ c⁻¹)
    (hmeso : EnvMesoscopicConvergence d lam prob c) :
    EnvCubeContinuumHomogenizationError d lam prob p' := by
  have hd0 : 0 < d := by omega
  -- the canonical theorem with conductances
  obtain ⟨s1, α1, C1, hs1, hα1, hC1, hcanP⟩ := envCanonicalCubeHomogenizationError_of_inputs
    (lam := lam) hd hc hc1 hmeso (envMinimalScalesUnif_holds hd hpc) hp'
  -- the higher integrability of the continuum solution
  obtain ⟨r, hr2, -, CMv, hCMv, hreg⟩ :=
    Rigidity.Continuum.exists_mollifiedHomogenized_regularity_geometricMeyers_scale hd hp'
  obtain ⟨ε2, CM2, K2, s2, θ2, -, -, hK2, hs2, hθ2, X2, hX2m, hX20, hX2os, hX2⟩ :=
    hreg prob hpc (Rigidity.Continuum.narrowCellKernel d)
  -- the higher integrability of the mollified datum
  obtain ⟨ε3, CM3, K3, s3, θ3, -, -, hK3, hs3, hθ3, X3, hX3m, hX30, hX3os, hX3⟩ :=
    Rigidity.Continuum.exists_mollifiedCubeDatumGraph_gradient_geometricMeyers_scale hd hpc hp'
      (Rigidity.Continuum.narrowCellKernel d)
  -- the higher integrability of the lattice datum
  have ht2 : 2 < (p' + 2) / 2 := by linarith
  have htp : (p' + 2) / 2 < p' := by linarith
  have hqt : 0 < p' - (p' + 2) / 2 := by linarith
  have hqt' : 1 ≤ p' / (p' - (p' + 2) / 2) := by rw [le_div_iff₀ hqt]; linarith
  have hdR2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s4, C4, hs4, hC4, X4, hX4m, hX40, hX4os, hX4⟩ :=
    cubeMinimalScales_holds hd hpc (((p' + 2) / 2 * (d : ℝ) - 1) * (p' / (p' - (p' + 2) / 2)))
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hqt')
  obtain ⟨s5, C5, hs5, hC5, X5, hX5m, hX50, hX5os, hX5⟩ :=
    cubeMinimalScales_holds hd hpc (((p' + 2) / 2 * (d : ℝ)) * (p' / (p' - (p' + 2) / 2)) + d) (by
      have : 0 ≤ ((p' + 2) / 2 * (d : ℝ)) * (p' / (p' - (p' + 2) / 2)) := by positivity
      linarith)
  -- the comparison
  obtain ⟨Kn, Cs, hKn, hCs, hrate⟩ := exists_sum_sq_discrete_sub_continuum_rate_le d hd0
  -- the exponent of the layer estimates
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (1 - 2 / r) (1 - 2 / ((p' + 2) / 2)) := ⟨_, rfl⟩
  have hκr : κ ≤ 1 - 2 / r := hκdef ▸ min_le_left _ _
  have hκt : κ ≤ 1 - 2 / ((p' + 2) / 2) := hκdef ▸ min_le_right _ _
  have hκ0 : 0 < κ := by
    rw [hκdef]
    refine lt_min ?_ ?_
    · rw [sub_pos, div_lt_one (by linarith)]
      exact hr2
    · rw [sub_pos, div_lt_one (by linarith)]
      exact ht2
  -- the constants
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = ⌈16 / κ⌉₊ := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, cv = CMv.toReal * K2 := ⟨_, rfl⟩
  have hcv0 : 0 ≤ cv := by rw [hcv]; exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
  have hK30 : 0 ≤ K3 := by linarith
  obtain ⟨At, hAt⟩ : ∃ At : ℝ, At = cubeDatumConst d ((p' + 2) / 2) p' (max C4 C5) := ⟨_, rfl⟩
  have hAt0 : 0 ≤ At := by
    rw [hAt]
    exact cubeDatumConst_nonneg (le_max_of_le_left hC4.le)
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = 36 * (d : ℝ) ^ 2 * (Kn * 36 * (24 * d * (cv ^ 2 + K3 ^ 2))) +
      8 * d * (4 * (d : ℝ) ^ 2 * At ^ (2 / ((p' + 2) / 2))) := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by rw [hKa]; positivity
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = 2 * (4 * Ka + 96 * (Cs * cv ^ 2) * 9) := ⟨_, rfl⟩
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = √(2 * C1 ^ 2 + 2 * cc) := ⟨_, rfl⟩
  -- the homogenized matrix of the unit model
  obtain ⟨σB, hσB, hB⟩ := exists_cubeAhom_eq_smul_one hd hpc
  -- the random scale, with explicit scales
  set θa := isOsMaxScale s1 s2 C1 θ2 with hθadef
  have hθa : 0 < θa := isOsMaxScale_pos hC1
  set θb := isOsMaxScale (min s1 s2) s3 θa θ3 with hθbdef
  have hθb : 0 < θb := isOsMaxScale_pos hθa
  set θc := isOsMaxScale (min (min s1 s2) s3) s4 θb C4 with hθcdef
  have hθc : 0 < θc := isOsMaxScale_pos hθb
  set θd := isOsMaxScale (min (min (min s1 s2) s3) s4) s5 θc C5 with hθddef
  have hθd : 0 < θd := isOsMaxScale_pos hθc
  set θe := isOsMaxScale (min (min (min (min s1 s2) s3) s4) s5) 1 θd
    (3 ^ m0 * 3 ^ (1 / (1 : ℝ))) with hθedef
  have hθe : 0 < θe := isOsMaxScale_pos hθd
  set sX := min (min (min (min (min s1 s2) s3) s4) s5) 1 with hsXdef
  have hsX0 : 0 < sX := lt_min (lt_min (lt_min (lt_min (lt_min hs1 hs2) hs3) hs4) hs5) one_pos
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = max (max (max (cv ^ 2) Ce) θe) c⁻¹ := ⟨_, rfl⟩
  have hCf0 : 0 < Cf := by
    rw [hCf]
    exact lt_of_lt_of_le hθe ((le_max_right _ _).trans (le_max_left _ _))
  have hCfv : cv ^ 2 ≤ Cf := by
    rw [hCf]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCfe : Ce ≤ Cf := by
    rw [hCf]; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hCft : θe ≤ Cf := by rw [hCf]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hCfc : c⁻¹ ≤ Cf := by rw [hCf]; exact le_max_right _ _
  refine ⟨sX, min α1 (κ / 8), Cf, hsX0, lt_min hα1 (by positivity), hCf0, ?_⟩
  intro P₀ h hprob
  subst hprob
  obtain ⟨σ, hσ0, hA⟩ := exists_envAhom_eq_smul_one h
  obtain ⟨hσ1, hσ2⟩ := hσ P₀ h rfl σ hA
  refine ⟨σ, ?_, hσ2.trans hCfc, hA, ?_⟩
  · calc Cf⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hc) hCfc
      _ = c := inv_inv c
      _ ≤ σ := hσ1
  obtain ⟨X1, hX1m, hX10, hX1os, hX1⟩ := hcanP P₀ h rfl σ hσ1 hσ2 hA
  have hX2m' : Measurable fun a : Environment d lam => X2 (openEdges a) :=
    hX2m.comp measurable_openEdges
  have hX3m' : Measurable fun a : Environment d lam => X3 (openEdges a) :=
    hX3m.comp measurable_openEdges
  have hX4m' : Measurable fun a : Environment d lam => X4 (openEdges a) :=
    hX4m.comp measurable_openEdges
  have hX5m' : Measurable fun a : Environment d lam => X5 (openEdges a) :=
    hX5m.comp measurable_openEdges
  have hmeas := (((hX1m.max hX2m').max hX3m').max hX4m').max hX5m'
  have hos1 := IsOs.max_explicit hs1 hs2 hC1 hθ2 hX1m hX2m' hX1os
    (IsOsBond.comp_openEdges h.carried hX2m hX2os)
  have hos2 := IsOs.max_explicit (lt_min hs1 hs2) hs3 hθa hθ3 (hX1m.max hX2m') hX3m' hos1
    (IsOsBond.comp_openEdges h.carried hX3m hX3os)
  have hos3 := IsOs.max_explicit (lt_min (lt_min hs1 hs2) hs3) hs4 hθb hC4
    ((hX1m.max hX2m').max hX3m') hX4m' hos2 (IsOsBond.comp_openEdges h.carried hX4m hX4os)
  have hos4 := IsOs.max_explicit (lt_min (lt_min (lt_min hs1 hs2) hs3) hs4) hs5 hθc hC5
    (((hX1m.max hX2m').max hX3m').max hX4m') hX5m' hos3
    (IsOsBond.comp_openEdges h.carried hX5m hX5os)
  have hos5 := IsOs.max_explicit (lt_min (lt_min (lt_min (lt_min hs1 hs2) hs3) hs4) hs5)
    one_pos hθd (by positivity : (0 : ℝ) < 3 ^ m0 * 3 ^ (1 / (1 : ℝ))) hmeas
    (measurable_const (a := (3 : ℝ) ^ m0)) hos4
    (isOs_const (by positivity : (0 : ℝ) < 3 ^ m0) one_pos)
  refine ⟨fun a => max (max (max (max (max (X1 a) (X2 (openEdges a))) (X3 (openEdges a)))
      (X4 (openEdges a))) (X5 (openEdges a))) (3 ^ m0), hmeas.max measurable_const,
    fun a => le_max_of_le_right (by positivity),
    IsOs.mono_scale hsX0 hθe hCft (hmeas.max measurable_const) hos5, ?_⟩
  filter_upwards [hX1, ae_openEdges h.carried hX2, ae_openEdges h.carried hX3,
    ae_openEdges h.carried hX4, ae_openEdges h.carried hX5] with a h1 h2 h3 h4 h5
  intro m hXm
  simp only [max_le_iff] at hXm
  obtain ⟨⟨⟨⟨⟨h1m, h2m⟩, h3m⟩, h4m⟩, h5m⟩, h0m⟩ := hXm
  have hmm0 : m0 ≤ m := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h0m
  obtain ⟨hP, hU, hcan⟩ := h1 m h1m
  obtain ⟨hP2, -, hreg2⟩ := h2
  obtain ⟨hU2, hreg2m⟩ := hreg2 m h2m
  obtain ⟨hP3, -, hdat3⟩ := h3
  obtain ⟨hU3, hdat3m⟩ := hdat3 m h3m
  have hmom4 := (h4 m h4m).1
  have hmom5 := (h5 m h5m).1
  refine ⟨hP, hU, fun u hu => ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = cubeGradNorm (openEdges a) m p' u := ⟨_, rfl⟩
  rw [← hMdef]
  have hM0 : 0 ≤ M := hMdef ▸ cubeGradNorm_nonneg (openEdges a) m p' u
  have hNpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  -- the discrete solution
  obtain ⟨hlap, hbd, -, herr⟩ := hcan u hu
  rw [← hMdef] at herr
  -- the higher integrability of the lattice datum
  have hdt := sum_abs_grad_cubeDatum_rpow_div_le hd0 hP hU (s := (p' + 2) / 2) (p' := p')
    (CM := max C4 C5) (by linarith) htp (hmom4.trans (le_max_left _ _))
    (hmom5.trans (le_max_right _ _)) u
  rw [← hMdef, ← hAt] at hdt
  -- the continuum solution
  have hFs := contDiff_narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices
    (cubeDatum hd0 hP m hU u)
  have hFc := hasCompactSupport_narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices
    (cubeDatum hd0 hP m hU u)
  have hFg : ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∀ q : Point d,
      (∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) →
        narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices (cubeDatum hd0 hP m hU u) q =
          cubeDatum hd0 hP m hU u z :=
    fun z hz q hq => Rigidity.Continuum.cellMollification_narrow_comp_eq _ hz hq
  obtain ⟨v, hvsame, hvharm⟩ := exists_sameTrace_isHomogenizedHarmonic hd hpc m
    (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
    (weakW1_mono_exponent (Rigidity.Continuum.mollifiedCubeDatumGraph hd0 hP2 m hU2 u
      (Rigidity.Continuum.narrowCellKernel d) (ENNReal.ofReal ((p' + 2) / 2))) (by
        simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ (p' + 2) / 2 by linarith)))
  obtain ⟨-, hvreg, -⟩ := hreg2m u v hvsame hvharm
  have hdat := hdat3m u
  rw [← hMdef] at hvreg hdat
  obtain ⟨σ', hσ', hcs⟩ := isScalarHarmonic_of_isHomogenizedHarmonic hd hpc v hvharm
  have hsame' : SameTrace v (cubeSmoothGraph m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
      (narrowDatum (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices (cubeDatum hd0 hP m hU u))
      hFs hFc) := hvsame
  obtain ⟨uc, huccont, hucout, hvuc, hucs, huch⟩ :=
    exists_continuousOn_closure_of_sameTrace hd0 hFs hFc hσ'.ne' hcs hsame'
  -- the higher integrability of the continuum solution in real form
  have hvreg' : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
      r (gradMagnitude v.grad) ≤ ENNReal.ofReal (cv * M) := by
    refine hvreg.trans (le_of_eq ?_)
    rw [hcv, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCMv.ne]
  -- the comparison of the discrete and the continuum solutions
  have hm16 : (16 : ℝ) / κ ≤ m := by
    have h1 : (16 : ℝ) / κ ≤ (m0 : ℝ) := by
      rw [hm0]
      exact Nat.le_ceil _
    exact h1.trans (by exact_mod_cast hmm0)
  have hS := hrate m hr2 ht2 hκ0 hκr hκt hm16 (mul_nonneg hcv0 hM0) (mul_nonneg hK30 hM0)
    (mul_nonneg hAt0 (Real.rpow_nonneg hM0 ((p' + 2) / 2))) (cubeDatum hd0 hP m hU u)
    (dirichletSolution (constCond fun _ => σ)
      (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u))
    hlap (fun x hx => dirichletSolution_eq_of_not_mem _ _ _ hx) _ hFs hFc hFg uc hucs huch
    hucout v hvuc (mem_zeroTraceSubmodule.mpr hsame') hvreg' hdat hdt
  have hS' : ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      (dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u) x -
          uc (fun i => (x i : ℝ))) ^ 2 ≤
      ((3 : ℝ) ^ m) ^ d * ((3 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ (-(κ / 4 * m)) * (cc * M ^ 2) := by
    refine hS.trans (le_of_eq ?_)
    rw [mul_rpow_two_div (t := (p' + 2) / 2) hAt0 hM0 (by linarith), hcc, hKa]
    ring
  refine ⟨uc, v, huccont, hvuc,
    (isEnvHomogenizedHarmonic_iff h hσ0.ne' hσB.ne' hA hB v).2 hvharm, ?_, ?_, ?_⟩
  · -- the boundary values
    intro x hx hxi
    have hxQ : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices :=
      ((⟨m, 0⟩ : TriadicCube d).mem_toIntegerCube_vertices x).mpr
        ((⟨m, 0⟩ : TriadicCube d).crossingCluster_subset (openEdges a)
          (mem_crossingClusterVertices.mp hx))
    rw [hucout _ (not_mem_triadicOpenCube_of_not_mem_cubeInterior hxQ hxi),
      hFg x hxQ _ fun i => by simp,
      ← dirichletSolution_eq_of_not_mem (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd0 hP m hU u) hxi]
    exact hbd x hx hxi
  · -- the energy
    rw [div_le_iff₀ hNpos]
    calc ∫ y in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ i, v.grad i y ^ 2 ≤ ((3 : ℝ) ^ m) ^ d * (cv * M) ^ 2 :=
          setIntegral_sum_sq_grad_le hr2 (mul_nonneg hcv0 hM0) v hvreg'
      _ = cv ^ 2 * M ^ 2 * ((3 : ℝ) ^ m) ^ d := by ring
      _ ≤ Cf * M ^ 2 * ((3 : ℝ) ^ m) ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfv (sq_nonneg _))
            hNpos.le
  · -- the error
    have hsubC : crossingClusterVertices (openEdges a) ⟨m, 0⟩ ⊆
        (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices := fun x hx =>
      ((⟨m, 0⟩ : TriadicCube d).mem_toIntegerCube_vertices x).mpr
        ((⟨m, 0⟩ : TriadicCube d).crossingCluster_subset (openEdges a)
          (mem_crossingClusterVertices.mp hx))
    refine (error_combine hsubC u _ uc hM0 hcc0 herr hS').trans ?_
    rw [← hCe]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCfe (by positivity)) hM0


/-- **Theorem 1 with conductances, with the continuum homogenized solution**, from the mesoscopic
convergence of `μ` and `ν` (Proposition 5.13) for every `c ∈ (0, 1]`: the uniform bounds on `σ`
are proved (`exists_envAhom_unif_bounds`). -/
theorem envCubeContinuumHomogenizationError_of_mesoscopic_all [NeZero d] (hd : 2 ≤ d)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) {p' : ℝ} (hp' : 2 < p')
    (hmeso : ∀ c : ℝ, 0 < c → c ≤ 1 → EnvMesoscopicConvergence d lam prob c) :
    EnvCubeContinuumHomogenizationError d lam prob p' := by
  obtain ⟨c, hc, hc1, hσ⟩ := exists_envAhom_unif_bounds (lam := lam) hd hpc
  exact envCubeContinuumHomogenizationError_of_mesoscopic hd hpc hp' hc hc1 hσ (hmeso c hc hc1)

end Rigidity.Conductance
