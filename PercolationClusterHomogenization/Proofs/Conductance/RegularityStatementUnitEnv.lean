import PercolationClusterHomogenization.Proofs.Conductance.RegularityStatementEnv
import PercolationClusterHomogenization.Proofs.Conductance.UnitBridge
import PercolationClusterHomogenization.Proofs.Regularity.ComponentPolynomialRegularity

/-!
# The regularity statement with conductances at `λ = 1`

For `λ = 1` the environment is determined by its open edges (`unitEnvironmentEquiv`), and the
weighted operator of an open component is the operator of the unit statement: every open edge has
conductance `1` (`edgeConductance_one`). Hence the spaces `𝒜(C ∩ B_R)` and `𝒜_k(C)` and the
conclusions (i)–(iii) on one component of `EnvHigherOrderRegularity` are those of
`ComponentPolynomialRegularityAt`.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External
  Rigidity.Proofs.Regularity Filter

variable {d : ℕ}

open Classical in
/-- For `λ = 1` the weighted operator of an open component is the unit one. -/
theorem envComponentLaplacian_one (a : Environment d 1) (C : OpenComponent (openEdges a))
    (u : C → ℝ) (x : C) : envComponentLaplacian a C u x = componentLaplacian C u x := by
  unfold envComponentLaplacian componentLaplacian
  refine Finset.sum_congr rfl fun y hy => ?_
  have hadj : (componentGraph C).Adj x y := by simpa using hy
  have hopen : (openGraph (openEdges a)).Adj x.1 y.1 := hadj
  rw [edgeConductance_one, if_pos hopen, one_mul]

/-- For `λ = 1` weighted harmonicity in a ball is the unit one. -/
theorem isEnvHarmonicInBall_one_iff (a : Environment d 1) (C : OpenComponent (openEdges a))
    (R : ℝ) (u : C → ℝ) : IsEnvHarmonicInBall a C R u ↔ IsHarmonicInBall C R u := by
  simp only [IsEnvHarmonicInBall, IsHarmonicInBall, envComponentLaplacian_one]

/-- For `λ = 1` the weighted space `𝒜_k(C)` is the unit one. -/
theorem envHarmonicGrowthSpace_one (a : Environment d 1) (C : OpenComponent (openEdges a))
    (k : ℕ) : envHarmonicGrowthSpace a C k = harmonicGrowthSpace C k := by
  ext u
  simp only [envHarmonicGrowthSpace, harmonicGrowthSpace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq, envComponentLaplacian_one]

/-- Constants lie in the weighted space `𝒜_k(C)`. -/
theorem const_mem_envHarmonicGrowthSpace {lam : Set.Ioc (0 : ℝ) 1} (a : Environment d lam)
    (C : OpenComponent (openEdges a)) (k : ℕ) (c : ℝ) :
    (fun _ => c) ∈ envHarmonicGrowthSpace a C k :=
  ⟨fun x => by simp [envComponentLaplacian], componentL2Subpolynomial_const C k c⟩

/-- For `λ = 1` the conclusions (i)–(iii) on one component are those of the unit statement. -/
theorem envComponentPolynomialRegularityAt_one_iff (a : Environment d 1)
    (C : OpenComponent (openEdges a)) (k : ℕ) (X δ K : ℝ) :
    EnvComponentPolynomialRegularityAt a C k X δ K ↔
      ComponentPolynomialRegularityAt C k X δ K := by
  unfold EnvComponentPolynomialRegularityAt ComponentPolynomialRegularityAt
  simp only [envHarmonicGrowthSpace_one, isEnvHarmonicInBall_one_iff]

end Rigidity.Conductance
