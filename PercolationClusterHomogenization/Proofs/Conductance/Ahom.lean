import PercolationClusterHomogenization.Proofs.Conductance.CubeNuLowerBoundMean
import PercolationClusterHomogenization.Proofs.Conductance.NuMeans
import PercolationClusterHomogenization.Proofs.Conductance.UnitBridge
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuLowerBoundMean

/-!
# The homogenized matrix `ā` with conductances

Armstrong and Dario, Definition 5.1 (AD18.tex:2684–2689): `ā` is the unique positive definite
matrix with `(1/2) p · ā p = lim_n E[ν(□_n, p)]`. The limits exist and form a quadratic form with
the polarization matrix `envCubeAhom` (`tendsto_envNuMean_envCubeAhom`); the lower bound
`exists_envCubeAhom_lower_bound` (Lemma 4.7, (4.31), in expectation) makes it positive definite, and
a symmetric matrix is determined by its quadratic form.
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

/-- A symmetric matrix whose quadratic form is bounded below by `c |ξ|²`, `c > 0`, is positive
definite. -/
theorem posDef_of_lower_bound {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, A i j = A j i)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ ξ : Fin d → ℝ, c * ∑ i, ξ i ^ 2 ≤ 1 / 2 * ∑ i, ∑ j, ξ i * A i j * ξ j) :
    A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · simpa using hA j i
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
    have := hlow x
    rw [← dotProduct_mulVec_eq_sum] at this
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

/-- Existence and uniqueness of the matrix of Definition 5.1, given a lower bound
`c |ξ|² ≤ ½ ξ · A ξ` on the polarization matrix `A = envCubeAhom h` of the limits of the cube
means. -/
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
  refine ⟨envCubeAhom h, ⟨posDef_of_lower_bound (envCubeAhom_symm h) hc hlow,
    tendsto_envNuMean_envCubeAhom h⟩, ?_⟩
  rintro A ⟨hA, hlim⟩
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

/-! ## The homogenized matrix (AD18.tex:2684–2689, Definition 5.1) -/

/-- AD18.tex:2674–2689: under the standing assumptions there is exactly one symmetric positive
definite matrix `ā` with `½ p·āp = lim_n E[ν(□_n, p)]` for every `p`. -/
theorem existsUnique_envAhom [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃! A : Matrix (Fin d) (Fin d) ℝ, A.PosDef ∧ ∀ p : Fin d → ℝ,
      Tendsto (fun n => envNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (A *ᵥ p)))) :=
  existsUnique_envAhom_of_lower_bound h (exists_envCubeAhom_lower_bound h)

/-- AD18.tex:2684–2689, Definition 5.1: the homogenized matrix `ā`, the matrix of
`existsUnique_envAhom`. -/
noncomputable def envAhom [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : Matrix (Fin d) (Fin d) ℝ :=
  Classical.choose (existsUnique_envAhom h).exists

/-- The matrix `ā` is characterized by being positive definite with the limits of the means. -/
theorem eq_envAhom_iff [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    A = envAhom h ↔ A.PosDef ∧ ∀ p : Fin d → ℝ,
      Tendsto (fun n => envNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (A *ᵥ p)))) := by
  have hspec := Classical.choose_spec (existsUnique_envAhom h).exists
  constructor
  · rintro rfl
    exact hspec
  · intro hA
    exact (existsUnique_envAhom h).unique hA hspec

/-- The means `E[ν(□_n, p)]` converge to `½ p · ā p`. -/
theorem tendsto_envNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ} (h : SourceAssumptions d lam P₀)
    (p : Fin d → ℝ) :
    Tendsto (fun n => envNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (envAhom h *ᵥ p)))) :=
  ((eq_envAhom_iff h (envAhom h)).1 rfl).2 p

/-- At `λ = 1` and `P₀ = unitLaw p` the homogenized matrix is the one of the unit library. -/
theorem envAhom_unitLaw [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    envAhom (sourceAssumptions_unitLaw hd hpc) = cubeAhom p := by
  obtain ⟨c, hc, hlow⟩ := exists_cubeAhom_lower_bound hd hpc
  symm
  rw [eq_envAhom_iff]
  refine ⟨posDef_of_lower_bound (cubeAhom_symm p) hc hlow, fun q => ?_⟩
  rw [← envCubeAhom_unitLaw hd hpc]
  exact tendsto_envNuMean_envCubeAhom _ q

end Rigidity.Conductance
