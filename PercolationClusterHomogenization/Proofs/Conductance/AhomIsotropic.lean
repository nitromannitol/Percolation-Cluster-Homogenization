import PercolationClusterHomogenization.Proofs.Conductance.Ahom
import PercolationClusterHomogenization.Proofs.Conductance.Symmetry

/-!
# The homogenized matrix with conductances is a multiple of the identity

The weighted analogue of `Proofs/Cluster/GeneralAhomIsotropic.lean` (Armstrong and Dario, the
remark after (5.22): `ā` is a multiple of the identity, by the invariance of the model under the
permutations and reflections of the coordinate axes). The law of the environment is invariant under
the signed permutations (`measurePreserving_envMap`), and `ν(φ · a, φ(U), φ_* p) = ν(a, U, p)`
(`envCubeNu_signedPerm`), so the expectations of `ν` on the cubes at the origin, their limits, and
the matrix `envCubeAhom` are invariant (`envCubeNuLimit_signedPermSlope`). The reflection of one
coordinate kills the off-diagonal entries, and the transpositions equalize the diagonal ones
(`exists_envCubeAhom_eq_smul_one`). The positivity of the scalar is the lower bound
`exists_envCubeAhom_lower_bound` evaluated at the first coordinate vector; the statement is the
unit one. The matrix `envAhom` of Definition 5.1 is `envCubeAhom` (`envAhom_eq_envCubeAhom`),
hence `ā = σ I` (`exists_envAhom_eq_smul_one`).
-/

open MeasureTheory Filter Topology LatticeProb.Percolation Rigidity.Percolation
  Rigidity.Proofs.S3 Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Invariance of the limit of the expectations of `ν`** under the signed permutations of the
coordinates. -/
theorem envCubeNuLimit_signedPermSlope [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (p : Fin d → ℝ) :
    envCubeNuLimit h (signedPermSlope π s p) = envCubeNuLimit h p := by
  unfold envCubeNuLimit
  congr 1
  funext m
  exact integral_envCubeNu_signedPermSlope π s h.carried m p

/-- **The homogenized matrix with conductances is a multiple of the identity** (Armstrong and
Dario, the remark after (5.22)): `envCubeAhom h = σ I` with `σ > 0`. -/
theorem exists_envCubeAhom_eq_smul_one [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ σ : ℝ, 0 < σ ∧ envCubeAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hL := envCubeNuLimit_eq_envCubeAhom h
  have hoff : ∀ i j, i ≠ j → envCubeAhom h i j = 0 := by
    intro i j hij
    have h1 := envCubeNuLimit_signedPermSlope h (Equiv.refl (Fin d)) (reflectAt i)
      (Pi.single i 1 + Pi.single j 1)
    rw [signedPermSlope_reflectAt_single_add hij] at h1
    have hpar := quadForm_parallelogram (envCubeAhom h) (Pi.single j 1) (Pi.single i 1)
    rw [← hL, ← hL, ← hL, ← hL] at hpar
    have e1 : (Pi.single j 1 + Pi.single i 1 : Fin d → ℝ) = Pi.single i 1 + Pi.single j 1 :=
      add_comm _ _
    have e2 : (Pi.single j 1 - Pi.single i 1 : Fin d → ℝ) = -Pi.single i 1 + Pi.single j 1 := by
      abel
    rw [e1, e2, h1] at hpar
    change envCubeNuLimit h (Pi.single i 1 + Pi.single j 1) - envCubeNuLimit h (Pi.single i 1) -
      envCubeNuLimit h (Pi.single j 1) = 0
    linarith
  have hdiag : ∀ i, envCubeAhom h i i = envCubeAhom h 0 0 := by
    intro i
    by_cases hi : i = 0
    · rw [hi]
    have h1 := envCubeNuLimit_signedPermSlope h (Equiv.swap i 0) (fun _ => 1) (Pi.single i 1)
    rw [signedPermSlope_swap_single] at h1
    have h2 := envCubeNuLimit_signedPermSlope h (Equiv.swap i 0) (fun _ => 1)
      (Pi.single i 1 + Pi.single i 1)
    rw [signedPermSlope_add, signedPermSlope_swap_single] at h2
    change envCubeNuLimit h (Pi.single i 1 + Pi.single i 1) - envCubeNuLimit h (Pi.single i 1) -
        envCubeNuLimit h (Pi.single i 1) =
      envCubeNuLimit h (Pi.single 0 1 + Pi.single 0 1) - envCubeNuLimit h (Pi.single 0 1) -
        envCubeNuLimit h (Pi.single 0 1)
    rw [← h1, ← h2]
  obtain ⟨c, hc, hlow⟩ := exists_envCubeAhom_lower_bound h
  have hpos : 0 < envCubeAhom h 0 0 := by
    have hl := hlow (Pi.single 0 1)
    have hs1 : ∑ i : Fin d, (Pi.single (0 : Fin d) (1 : ℝ) i) ^ 2 = (1 : ℝ) := by
      simp [Pi.single_apply]
    have hs2 : ∑ i : Fin d, ∑ j : Fin d, (Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ) i *
        envCubeAhom h i j * (Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ) j =
          envCubeAhom h 0 0 := by
      simp [Pi.single_apply]
    rw [hs1, hs2] at hl
    linarith
  refine ⟨envCubeAhom h 0 0, hpos, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one, hdiag]
  · rw [Matrix.one_apply_ne hij, mul_zero, hoff i j hij]

/-- The matrix `ā` of Definition 5.1 is the polarization matrix `envCubeAhom` of the limits of the
cube means. -/
theorem envAhom_eq_envCubeAhom [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) : envAhom h = envCubeAhom h := by
  obtain ⟨c, hc, hlow⟩ := exists_envCubeAhom_lower_bound h
  symm
  rw [eq_envAhom_iff]
  exact ⟨posDef_of_lower_bound (envCubeAhom_symm h) hc hlow, tendsto_envNuMean_envCubeAhom h⟩

/-- **The homogenized matrix with conductances is a multiple of the identity**: `ā = σ I` with
`σ > 0`. -/
theorem exists_envAhom_eq_smul_one [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ σ : ℝ, 0 < σ ∧ envAhom h = σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨σ, hσ, hA⟩ := exists_envCubeAhom_eq_smul_one h
  exact ⟨σ, hσ, by rw [envAhom_eq_envCubeAhom, hA]⟩

end Rigidity.Conductance
