import PercolationClusterHomogenization.Proofs.Conductance.NuMeans
import PercolationClusterHomogenization.Proofs.Conductance.UnitBridge

/-!
# The homogenized matrix `ā` with conductances

Armstrong and Dario, Definition 5.1 (AD18.tex:2684–2689): `ā` is the unique positive definite
matrix with `(1/2) p · ā p = lim_n E[ν(□_n, p)]`. The limits exist and form a quadratic form with
the polarization matrix `envCubeAhom` (`tendsto_envNuMean_envCubeAhom`); a lower bound on that
matrix makes it positive definite, and a symmetric matrix is determined by its quadratic form.
At `λ = 1` and `P₀ = unitLaw p` the weighted objects are the unit objects of the library
(`Conductance/UnitBridge.lean`), so `envCubeAhom` is `cubeAhom p`.
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The quadratic form of a matrix as a double sum. -/
theorem dotProduct_mulVec_eq_sum (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) :
    p ⬝ᵥ (A *ᵥ p) = ∑ i, ∑ j, p i * A i j * p j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A symmetric matrix is determined by its quadratic form. -/
theorem eq_of_dotProduct_mulVec_eq {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (h : ∀ p : Fin d → ℝ, p ⬝ᵥ (A *ᵥ p) = p ⬝ᵥ (B *ᵥ p)) : A = B := by
  have pol : ∀ (M : Matrix (Fin d) (Fin d) ℝ), (∀ i j, M i j = M j i) → ∀ i j,
      2 * M i j = (Pi.single i 1 + Pi.single j 1 : Fin d → ℝ) ⬝ᵥ
          (M *ᵥ (Pi.single i 1 + Pi.single j 1 : Fin d → ℝ)) -
        (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) -
        (Pi.single j 1 : Fin d → ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) := by
    intro M hM i j
    have e : ∀ a b, M.col a b = M b a := fun _ _ => rfl
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
      single_one_dotProduct, e]
    linarith [hM i j]
  ext i j
  have h1 := pol A hA i j
  have h2 := pol B hB i j
  rw [h, h _, h _] at h1
  linarith

/-- Part F from a lower bound on the polarization matrix of the cube means. -/
theorem existsUnique_envAhom_of_lower_bound [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ ξ : Fin d → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ 1 / 2 * ∑ i, ∑ j, ξ i * envCubeAhom h i j * ξ j) :
    ∃! A : Matrix (Fin d) (Fin d) ℝ, A.PosDef ∧ ∀ p : Fin d → ℝ,
      Tendsto (fun n => envNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (A *ᵥ p)))) := by
  obtain ⟨c, hc, hlow⟩ := hlow
  have hsymm : ∀ A : Matrix (Fin d) (Fin d) ℝ, A.PosDef → ∀ i j, A i j = A j i := fun A hA i j => by
    have := Matrix.IsHermitian.ext_iff.1 hA.isHermitian j i
    simpa using this
  refine ⟨envCubeAhom h, ⟨?_, tendsto_envNuMean_envCubeAhom h⟩, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
    · simpa using envCubeAhom_symm h j i
    · have hpos : 0 < ∑ i, x i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, 
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
      have := hlow x
      rw [← dotProduct_mulVec_eq_sum] at this
      simp only [star_trivial]
      nlinarith [mul_pos hc hpos]
  · rintro A ⟨hA, hlim⟩
    refine eq_of_dotProduct_mulVec_eq (hsymm A hA) (envCubeAhom_symm h) fun p => ?_
    have := tendsto_nhds_unique (hlim p) (tendsto_envNuMean_envCubeAhom h p)
    linarith

/-- At `λ = 1` and `P₀ = unitLaw p` the polarization matrix of the weighted cube means is
`cubeAhom p`. -/
theorem envCubeAhom_unitLaw [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    envCubeAhom (sourceAssumptions_unitLaw hd hpc) = cubeAhom p := by
  have hmean : ∀ (m : ℕ) (ξ : Fin d → ℝ),
      envCubeNuMean (sourceAssumptions_unitLaw hd hpc) m ξ = cubeNuMean p m ξ := by
    intro m ξ
    unfold envCubeNuMean cubeNuMean
    rw [← environmentLaw_unitLaw_map_openEdges p]
    show _ = ∫ ω, cubeNu ω (⟨m, 0⟩ : TriadicCube d) ξ
      ∂(Measure.map (unitEnvironmentEquiv d) (environmentLaw d 1 (unitLaw p) (unitLaw_carried p)))
    rw [integral_map_equiv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => envCubeNu_one a _ ξ)
  have hlim : ∀ ξ : Fin d → ℝ,
      envCubeNuLimit (sourceAssumptions_unitLaw hd hpc) ξ = cubeNuLimit p ξ := by
    intro ξ
    unfold envCubeNuLimit cubeNuLimit
    simp only [hmean]
  ext i j
  unfold envCubeAhom cubeAhom
  simp only [hlim]

end Rigidity.Conductance
