import PercolationClusterHomogenization.Proofs.Conductance.CubeLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeVariations
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuLimit

/-!
# Polarization of the weighted cube `ν` and the expectations of the weighted cube means

On a triadic cube, `ν(U, ·)` is a quadratic form for every environment `a`: if `v_i` solves the
first variation equation of `ν(U, e_i)`, then `∑_i ξ_i v_i` solves it for `ξ`, so that

`ν(U, ξ) = (1/2) ∑_{i,j} ξ_i ξ_j (ν(U, e_i + e_j) - ν(U, e_i) - ν(U, e_j))`
(`envCubeNu_eq_sum_polarization`). The expectations `E[ν(□_m, ξ)]` of the weighted cube formula on
the triadic cubes `□_m` of scale `m` centred at the origin, under the law of the environment
(`envCubeNuMean`), are therefore quadratic forms in the slope as well
(`envCubeNuMean_eq_sum_polarization`), the polarization identity needed to define the homogenized
matrix of Armstrong and Dario, Definition 5.1 (AD18.tex, Section 5).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The weighted flux pairing is linear in the slope. -/
theorem envFlux_eq_sum_single (a : Environment d lam) (S : Finset (Vertex d)) (ξ : Fin d → ℝ)
    (w : FiniteClusterFun S) :
    envFlux a S ξ w = ∑ i, ξ i * envFlux a S (Pi.single i 1) w := by
  let F : (Fin d → ℝ) →+ ℝ :=
    { toFun := fun p => envFlux a S p w
      map_zero' := by
        have h := envFlux_smul_add_smul a S (0 : Fin d → ℝ) 0 0 0 w
        simp only [smul_zero, add_zero, zero_mul] at h
        exact h
      map_add' := fun p q => by
        have h := envFlux_smul_add_smul a S p q 1 1 w
        simpa only [one_smul, one_mul] using h }
  have hξ : ξ = ∑ i, ξ i • (Pi.single i 1 : Fin d → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : envFlux a S ξ w = F (∑ i, ξ i • (Pi.single i 1 : Fin d → ℝ)) := by
    change envFlux a S ξ w = envFlux a S (∑ i, ξ i • Pi.single i 1) w
    rw [← hξ]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := envFlux_smul_add_smul a S (Pi.single i 1) 0 (ξ i) 0 w
  simp only [smul_zero, add_zero, zero_mul] at h
  exact h

/-- **Polarization of the weighted `ν`.** On every triadic cube, `ν(U, ·)` is the quadratic form
`ν(U, ξ) = (1/2) ∑_{i,j} ξ_i ξ_j (ν(U, e_i + e_j) - ν(U, e_i) - ν(U, e_j))`. -/
theorem envCubeNu_eq_sum_polarization (a : Environment d lam) (U : TriadicCube d)
    (ξ : Fin d → ℝ) :
    envCubeNu a U ξ = 1 / 2 * ∑ i, ∑ j, ξ i * ξ j *
      (envCubeNu a U (Pi.single i 1 + Pi.single j 1) - envCubeNu a U (Pi.single i 1) -
        envCubeNu a U (Pi.single j 1)) := by
  have hex : ∀ i : Fin d, ∃ v ∈ envCubeHarmonic a U, ∀ w ∈ envCubeHarmonic a U,
      envForm a (crossingClusterVertices (openEdges a) U) w v =
        envFlux a (crossingClusterVertices (openEdges a) U) (Pi.single i 1) w := fun i => by
    obtain ⟨v, hv, hvar, -⟩ := exists_envCubeNu_maximizer a (U := U) (Pi.single i 1)
    exact ⟨v, hv, hvar⟩
  choose v hv hvar using hex
  have hvol := U.latticeVolume_pos
  -- the solution for `ξ`
  have hξ : envCubeNu a U ξ =
      envForm a (crossingClusterVertices (openEdges a) U) (∑ i, ξ i • v i) (∑ i, ξ i • v i) / 2 /
        U.latticeVolume := by
    refine envCubeNu_eq_of_forall_envForm_eq a
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)) fun w hw => ?_
    rw [map_sum, envFlux_eq_sum_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hvar i w hw]
  have hpair : ∀ i j, envCubeNu a U (Pi.single i 1 + Pi.single j 1) =
      envForm a (crossingClusterVertices (openEdges a) U) (v i + v j) (v i + v j) / 2 /
        U.latticeVolume := by
    intro i j
    refine envCubeNu_eq_of_forall_envForm_eq a (Submodule.add_mem _ (hv i) (hv j))
      fun w hw => ?_
    rw [map_add, hvar i w hw, hvar j w hw]
    have h := envFlux_smul_add_smul a (crossingClusterVertices (openEdges a) U)
      (Pi.single i 1) (Pi.single j 1) 1 1 w
    simp only [one_smul, one_mul] at h
    rw [h]
  have hone : ∀ i, envCubeNu a U (Pi.single i 1) =
      envForm a (crossingClusterVertices (openEdges a) U) (v i) (v i) / 2 / U.latticeVolume :=
    fun i => envCubeNu_eq_of_forall_envForm_eq a (hv i) (hvar i)
  have hexp : envForm a (crossingClusterVertices (openEdges a) U) (∑ i, ξ i • v i)
      (∑ i, ξ i • v i) = ∑ i, ∑ j, ξ i * ξ j *
        envForm a (crossingClusterVertices (openEdges a) U) (v i) (v j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [envForm_symm a (crossingClusterVertices (openEdges a) U) (v j) (v i)]
    ring
  have hBij : ∀ i j, envCubeNu a U (Pi.single i 1 + Pi.single j 1) -
      envCubeNu a U (Pi.single i 1) - envCubeNu a U (Pi.single j 1) =
      envForm a (crossingClusterVertices (openEdges a) U) (v i) (v j) / U.latticeVolume := by
    intro i j
    rw [hpair i j, hone i, hone j]
    simp only [map_add, LinearMap.add_apply]
    rw [envForm_symm a (crossingClusterVertices (openEdges a) U) (v j) (v i)]
    field_simp
    ring
  rw [hξ, hexp]
  simp only [hBij]
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- The expectation `E[ν(□_m, ξ)]` of the weighted cube formula on the triadic cube of scale `m`
centred at the origin. -/
noncomputable def envCubeNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) (ξ : Fin d → ℝ) : ℝ :=
  ∫ a, envCubeNu a (⟨m, 0⟩ : TriadicCube d) ξ ∂(environmentLaw d lam P₀ h.carried)

/-- The expectations are quadratic forms in the slope. -/
theorem envCubeNuMean_eq_sum_polarization [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (m : ℕ) (ξ : Fin d → ℝ) :
    envCubeNuMean h m ξ = 1 / 2 * ∑ i, ∑ j, ξ i * ξ j *
      (envCubeNuMean h m (Pi.single i 1 + Pi.single j 1) - envCubeNuMean h m (Pi.single i 1) -
        envCubeNuMean h m (Pi.single j 1)) := by
  have hint := fun η => integrable_envCubeNu (d := d) (lam := lam) h.carried ⟨m, 0⟩ η
  unfold envCubeNuMean
  rw [integral_congr_ae (ae_of_all _ fun a => envCubeNu_eq_sum_polarization a ⟨m, 0⟩ ξ),
    integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_sub, integral_sub]
      all_goals first | exact hint _ | exact (hint _).sub (hint _)
    · intro j _
      exact (((hint _).sub (hint _)).sub (hint _)).const_mul _
  · intro i _
    exact integrable_finsetSum _ fun j _ => (((hint _).sub (hint _)).sub (hint _)).const_mul _

end Rigidity.Conductance
