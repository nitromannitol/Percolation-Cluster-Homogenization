import PercolationClusterHomogenization.Proofs.Regularity.HigherRegularityInputsAt
import PercolationClusterHomogenization.Proofs.Regularity.LocalBallPolynomialLifts
import PercolationClusterHomogenization.Proofs.Regularity.LatticeBalls
import LatticeProb.Prob.Percolation.LatticeBondProbability

/-!
# Higher-order regularity inputs for the fully open lattice

Deterministic sampling and mesoscopic estimates combine with the cube Dirichlet lifts
at bond parameter one to give the common higher-order regularity inputs.
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External

variable {d : ℕ}

/-- Deterministic lattice density and mesoscopic decay yield the common higher-order inputs
for the fully open bond law. -/
theorem exists_fullyOpenHigherRegularityInputs [NeZero d] (hd : 2 ≤ d)
    (hpc : criticalProbability d < (1 : ℝ)) {X₀ κ₀ : ℝ}
    (hX₀ : 1 ≤ X₀) (hκ₀ : 0 < κ₀)
    (hDensity : PolynomialSamplingDensity (latticeComponent d) X₀ 1 κ₀)
    (K : ℕ → ℝ) (_hK : ∀ k, 0 < K k)
    (hMeso : ∀ k, MesoscopicContinuumPolynomialDecayAt (latticeComponent d) k X₀ (K k) 1) :
    ∃ s θ δ : ℝ, 0 < s ∧ 0 < θ ∧ 0 < δ ∧ δ < 1 ∧
      ∃ A : ℕ → ℝ, (∀ k, 0 < A k) ∧
        ∃ X : Configuration d → ℝ, Measurable X ∧ (∀ ω, 1 ≤ X ω) ∧ IsOsBond d 1 X s θ ∧
          ∀ᵐ ω ∂latticeBondLaw d 1, ∀ h : HasUniqueInfiniteOpenComponent ω,
            let C := uniqueInfiniteComponent h
            PolynomialSamplingDensity C (X ω) 1 κ₀ ∧
              (∀ k, MesoscopicContinuumPolynomialDecayAt C k (X ω) (K k) 1) ∧
              ∀ k, LocalHomogeneousPolynomialLiftsAt C k (X ω) (A k) δ := by
  obtain ⟨J, hJ, s, δ, θL, hs, hδ, hδ₁, hθL, L, hLm, hL₁, hLos, B, hB, hLifts⟩ :=
    exists_cube_harmonic_lifts (p := 1) hd (by simpa using hpc)
  obtain ⟨A, hA, hBall⟩ := exists_localBallPolynomialLifts_of_cubeLifts (d := d)
    (δ := δ) hJ hκ₀ B hB
  have hX₀pos : 0 < X₀ := one_pos.trans_le hX₀
  obtain ⟨θ, hθ, hXos⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hs hs hθL
    (show 0 < X₀ * (3 : ℝ) ^ (1 / s) by positivity) hLm measurable_const hLos
    (Rigidity.Proofs.S2.isOsBond_const (d := d) (p := 1) hX₀pos hs)
  let X : Configuration d → ℝ := fun ω => max (L ω) X₀
  have hX₁ (ω : Configuration d) : 1 ≤ X ω := hX₀.trans (le_max_right _ _)
  have hLX (ω : Configuration d) : L ω ≤ X ω := le_max_left _ _
  have hX₀X (ω : Configuration d) : X₀ ≤ X ω := le_max_right _ _
  have hXos' : IsOsBond d 1 X s θ := by simpa only [min_self] using hXos
  refine ⟨s, θ, δ, hs, hθ, hδ, hδ₁, A, hA, X, hLm.max measurable_const, hX₁, hXos', ?_⟩
  have hOpen : ∀ᵐ ω ∂latticeBondLaw d 1, ω = allOpen d := by
    rw [latticeBondLaw_one, ae_dirac_eq]
    simp only [Filter.eventually_pure]
  filter_upwards [hOpen, hLifts] with ω hω hLiftsω
  subst ω
  intro h
  have hC : uniqueInfiniteComponent h = latticeComponent d :=
    ((eq_uniqueInfiniteComponent_iff h (latticeComponent d)).2
      (allOpen_mem_infiniteComponentEvent (0 : Vertex d))).symm
  rw [hC]
  have hXX : X₀ ≤ X (allOpen d) := hX₀X _
  have hDensity' : PolynomialSamplingDensity (latticeComponent d) (X (allOpen d)) 1 κ₀ := by
    refine ⟨fun r hr => hDensity.1 r (hXX.trans hr), ?_⟩
    intro m j hm
    exact hDensity.2 m j (hXX.trans hm)
  refine ⟨hDensity', ?_, ?_⟩
  · intro k R hR u hu
    dsimp only
    intro r hr hrR
    exact hMeso k R (by linarith) u hu r (hXX.trans hr) hrR
  · have hd₀ : 0 < d := by omega
    exact hBall (latticeComponent d) hd₀ (allOpen_mem_infiniteComponentEvent (0 : Vertex d))
      (X (allOpen d)) (hX₁ _) hDensity'.1
      (fun n hn hnX => hLiftsω n hn ((hLX _).trans hnX))

end Rigidity.Proofs.Regularity
