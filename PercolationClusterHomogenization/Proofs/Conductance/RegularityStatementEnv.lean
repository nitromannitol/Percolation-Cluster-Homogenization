import PercolationClusterHomogenization.Proofs.Conductance.TheoremOneStatement
import PercolationClusterHomogenization.Proofs.Regularity.ClusterContinuumNorm
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicPolynomialLiftSums
import PercolationClusterHomogenization.Proofs.Regularity.OrderZeroLiouville

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Proofs.Regularity Filter

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The operator `u ↦ ∇·a∇u` on the open component `C` (the sign of `componentLaplacian`, opposite
to `−∇·a∇` of AD18.tex:322–325): `x ↦ ∑_{y ∼ x in C} a({x, y}) (u(y) − u(x))`. -/
noncomputable def envComponentLaplacian (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (u : C → ℝ) (x : C) : ℝ :=
  ∑ y ∈ (componentGraph C).neighborFinset x, edgeConductance a x.1 y.1 * (u y - u x)

theorem envComponentLaplacian_add (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (u v : C → ℝ) (x : C) :
    envComponentLaplacian a C (u + v) x =
      envComponentLaplacian a C u x + envComponentLaplacian a C v x := by
  simp only [envComponentLaplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem envComponentLaplacian_smul (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (c : ℝ) (u : C → ℝ) (x : C) :
    envComponentLaplacian a C (c • u) x = c * envComponentLaplacian a C u x := by
  simp only [envComponentLaplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `a`-harmonicity on `C ∩ B_R(0)` (AD18.tex:328–330, the space `𝒜(𝒞_∞ ∩ B_R)`, with the
`a`-interior of AD18.tex:269): `−∇·a∇u = 0` at the vertices of `C ∩ B_R` all of whose neighbours in
`C` lie in the ball. -/
def IsEnvHarmonicInBall (a : Environment d lam) (C : OpenComponent (openEdges a))
    (R : ℝ) (u : C → ℝ) : Prop :=
  ∀ x ∈ componentEuclideanBall C 0 R,
    (∀ y : C, (componentGraph C).Adj x y → y ∈ componentEuclideanBall C 0 R) →
      envComponentLaplacian a C u x = 0

/-- The space `𝒜_k(𝒞_∞)` (AD18.tex:462–465): `a`-harmonic functions on `C` with
`R^{-(k+1)} ‖u‖_{L̲²(C ∩ B_R)} → 0`. -/
noncomputable def envHarmonicGrowthSpace (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ) : Submodule ℝ (C → ℝ) where
  carrier := {u | (∀ x, envComponentLaplacian a C u x = 0) ∧ componentL2Subpolynomial C k u}
  zero_mem' := ⟨fun x => by simp [envComponentLaplacian], componentL2Subpolynomial_const C k 0⟩
  add_mem' := by
    rintro u v ⟨hu, hgu⟩ ⟨hv, hgv⟩
    exact ⟨fun x => by rw [envComponentLaplacian_add, hu, hv, add_zero],
      componentL2Subpolynomial_add C k hgu hgv⟩
  smul_mem' := by
    rintro c u ⟨hu, hgu⟩
    exact ⟨fun x => by rw [envComponentLaplacian_smul, hu, mul_zero],
      componentL2Subpolynomial_smul C k hgu c⟩

/-- The three conclusions of Theorem 2 on one component at one degree `k`, above one scale `X`,
with exponent `δ` and constant `K` (the unit `ComponentPolynomialRegularityAt` with the
`a`-harmonic spaces): (i) AD18.tex:479–483, (ii) 489–490, (iii) 493–497. -/
def EnvComponentPolynomialRegularityAt (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ) (X δ K : ℝ) : Prop :=
  let N := componentBallL2 C 0
  let A := fun r (p : harmonicPolynomials d k) =>
    continuumBallSeminorm 0 r (continuumPolynomial p.val)
  let E := fun (r : ℝ) (u : C → ℝ) (p : harmonicPolynomials d k) =>
    N r (u - restrictContinuumPolynomial C p.val) ≤ K * r ^ (-δ) * A r p
  (∀ u ∈ envHarmonicGrowthSpace a C k, ∃ p, ∀ r, X ≤ r → E r u p) ∧
  (∀ p, ∃ u ∈ envHarmonicGrowthSpace a C k, ∀ r, X ≤ r → E r u p) ∧
  ∀ R : ℝ, 2 * X ≤ R → ∀ u : C → ℝ, IsEnvHarmonicInBall a C R u →
    ∃ w ∈ envHarmonicGrowthSpace a C k, ∀ r, X ≤ r → r ≤ R / 2 →
      N r (u - w) ≤ K * (r / R) ^ (k + 1) * N R u

/-- **Theorem 2 of Armstrong and Dario with conductances in `{0} ∪ [λ, 1]`**
(AD18.tex:469–500). The exponents `s`, `δ`, the constant `θ` of `X ≤ O_s(θ)` (AD18.tex:471–475)
and the constants `K k` of (i)–(iii) (AD18.tex:479, 489, 493) are chosen before the law `P₀`, as
the source lets them depend on `d, 𝔭, λ` (and `k`) only. The `ā`-harmonic polynomials `Ā_k` of
(i)–(ii) are `harmonicPolynomials d k`: since `ā = σ I` with `σ > 0`
(`exists_envAhom_eq_smul_one`), a polynomial is `ā`-harmonic exactly when it is harmonic. -/
def EnvHigherOrderRegularity (d : ℕ) [NeZero d] (lam : Set.Ioc (0 : ℝ) 1)
    (prob : unitInterval) : Prop :=
  ∃ s δ θ : ℝ, 0 < s ∧ 0 < δ ∧ 0 < θ ∧
    ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧
      ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀), openProbability P₀ = prob →
        ∃ X : Environment d lam → ℝ, Measurable X ∧ (∀ a, 1 ≤ X a) ∧
          IsOs (environmentLaw d lam P₀ h.carried) X s θ ∧
          ∀ᵐ a ∂environmentLaw d lam P₀ h.carried, openEdges a ∈ uniqueInfiniteComponentEvent d ∧
            ∀ hu : HasUniqueInfiniteOpenComponent (openEdges a),
              let C := uniqueInfiniteComponent hu
              (∀ r : ℝ, X a ≤ r → (componentEuclideanBall C 0 r).Nonempty) ∧
              ∀ k, EnvComponentPolynomialRegularityAt a C k (X a) δ (K k)

end Rigidity.Conductance
