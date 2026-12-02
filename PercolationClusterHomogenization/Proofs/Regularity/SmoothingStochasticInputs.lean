import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralMesoscopicFixedTail
import PercolationClusterHomogenization.Proofs.Dirichlet.SubquadraticDatumFixedScale
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRegularityScales
import PercolationClusterHomogenization.Proofs.Cluster.MesoscopicReachMoment
import PercolationClusterHomogenization.Proofs.Regularity.ClusterCubeDensityOfConcentration
import PercolationClusterHomogenization.Proofs.Density.ClusterDensityConcentration

/-!
# Common stochastic inputs for the smoothed comparison

A single scale with a dimension-dependent exponent controls the variational
rates, partition and cell moments, mesoscopic reach moments, and cluster density.
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster
  Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical ENNReal Matrix

variable {d : ℕ}

/-- A common dimension-dependent exponent for the five smoothed-comparison scales. -/
noncomputable def smoothingInputExponent (d : ℕ) : ℝ :=
  min (min (min (min (centeredRhoTailExponent d / 8) (datumPartitionScaleExponent d))
    (cubeRegularityExponent d (rhReachExp d) (1 / 2))) (rhConcExp d / 8))
    (densityScaleExponent d)

/-- The common exponent is positive in every dimension at least two. -/
theorem smoothingInputExponent_pos (hd : 2 ≤ d) : 0 < smoothingInputExponent d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : 0 < centeredRhoTailExponent d / 8 := by have := centeredRhoTailExponent_pos d; positivity
  have hb : 0 < datumPartitionScaleExponent d := by
    unfold datumPartitionScaleExponent
    exact lt_min (by positivity) (by positivity)
  have hc : 0 < cubeRegularityExponent d (rhReachExp d) (1 / 2) :=
    cubeRegularityExponent_pos d _ (by norm_num)
  have he : 0 < rhConcExp d / 8 := by have := rhConcExp_pos d; positivity
  exact lt_min (lt_min (lt_min (lt_min ha hb) hc) he) (densityScaleExponent_pos hd)

/-- A common scale for the stochastic inputs of the smoothed Dirichlet comparison. -/
theorem exists_smoothing_stochastic_inputs [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ σ α Cvar Cpart A₀ Kreg Ktile θ : ℝ,
      0 < σ ∧ cubeAhom (d := d) p = σ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < α ∧ 0 < Cvar ∧ 0 < Cpart ∧ 0 ≤ Kreg ∧ 0 < Ktile ∧ 0 < θ ∧
      ∃ (sc : Configuration d → Vertex d → ℕ) (X : Configuration d → ℝ),
        Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧
        IsOsBond d p X (smoothingInputExponent d) θ ∧
        ∀ᵐ ω ∂latticeBondLaw d p, PartitionEvent ω ∧
          ((∀ x, ∀ z ∈ cube (sc ω x) x, sc ω z = sc ω x) ∧
            (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → sc ω y ≤ sc ω x + 1) ∧
            ∀ (k : ℕ) (y : Vertex d), sc ω y ≤ k →
              (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω) ∧
          (∀ h : HasUniqueInfiniteOpenComponent ω,
            ClusterCubeDensity (uniqueInfiniteComponent h) 0 (Real.sqrt d) (X ω) (theta d p / 2)) ∧
          ∀ m : ℕ, X ω ≤ 3 ^ m →
            (∀ T : TriadicCube d, T.scale = (m + 7) / 8 →
              T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices → ∀ q ξ : Fin d → ℝ,
                |cubeMu ω T q + 1 / 2 * ∑ i, q i * ((cubeAhom p)⁻¹ *ᵥ q) i| ≤
                    Cvar * (∑ i, q i ^ 2) * (((3 : ℝ) ^ m) ^ (-α)) ∧
                  |cubeNu ω T ξ - 1 / 2 * ∑ i, ξ i * (cubeAhom p *ᵥ ξ) i| ≤
                    Cvar * (∑ i, ξ i ^ 2) * (((3 : ℝ) ^ m) ^ (-α))) ∧
            ((∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
                ((3 : ℝ) ^ (partitionCube ω x).scale) ^ (datumPartitionMomentOrder d : ℝ)) /
                ((3 : ℝ) ^ m) ^ d ≤ Cpart ∧
              ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
                (3 : ℝ) ^ (partitionCube ω x).scale ≤
                  (3 : ℝ) ^ ((d : ℝ) * m / (d + datumPartitionMomentOrder d))) ∧
            ((∑ x ∈ cube m (0 : Vertex d), ((3 : ℝ) ^ sc ω x) ^ rhReachExp d) ≤
                Kreg * (cube m (0 : Vertex d)).card ∧
              (∀ x ∈ cube m (0 : Vertex d), (3 : ℝ) ^ sc ω x ≤ ((3 : ℝ) ^ m) ^ (1 / 2 : ℝ)) ∧
              (∑ x ∈ cube m (0 : Vertex d), partitionReach ω x ^ rhReachExp d) ≤
                ENNReal.ofReal (Kreg * (cube m (0 : Vertex d)).card) ∧
              ∀ x ∈ cube m (0 : Vertex d), partitionReach ω x ≤
                ENNReal.ofReal (((3 : ℝ) ^ m) ^ (1 / 2 : ℝ))) ∧
            ∀ T ∈ (originCube d m).subcubesAt ((m + 7) / 8),
              ∑ z ∈ T.toIntegerCube.vertices, partitionReach ω z ^ (d * d) ≤
                ENNReal.ofReal (Ktile * T.latticeVolume) := by
  obtain ⟨σ, hσ, hσeq⟩ := exists_cubeAhom_eq_smul_one hd hpc
  obtain ⟨α, Cvar, hvarexp, hα, hCvar, Nvar, hNvarm, hNvar0, hNvaros, hvar⟩ :=
    cubeMesoscopicConvergence_holds_with_dimension_exponent hd hpc
  have hN : (1 : ℝ) ≤ datumPartitionMomentOrder d := by
    have h : 1 ≤ datumPartitionMomentOrder d := by unfold datumPartitionMomentOrder; omega
    exact_mod_cast h
  obtain ⟨rpart, Cpart, hrpart, hCpart, hrpartdef, Mpart, hMpartm, hMpart0, hMpartos, hpart⟩ :=
    cubeMinimalScales_with_exponent hd hpc (datumPartitionMomentOrder d : ℝ) hN
  have hpart_exp : rpart = datumPartitionScaleExponent d := by
    rw [hrpartdef]
    simp only [Nat.ceil_natCast, datumPartitionScaleExponent]
  rw [hpart_exp] at hrpart hMpartos
  obtain ⟨A₀, sc, hcell, hscale⟩ := cubeRegularityScales_holds_with_exponent hd hpc
  have hreachpos : (0 : ℝ) < rhReachExp d := by
    unfold rhReachExp
    have hd0 : 0 < d := by omega
    positivity
  obtain ⟨Kreg, θreg, hKreg, hregexpo, hθreg, Mreg, hMregm, hMreg0, hMregos, hreg⟩ :=
    hscale (rhReachExp d : ℝ) hreachpos (1 / 2) (by norm_num)
  simp only [Nat.ceil_natCast] at hregexpo hMregos
  simp only [Nat.ceil_natCast, Real.rpow_natCast] at hreg
  obtain ⟨Ktile, θtile, hKtile, hθtile, Ntile, hNtilem, hNtile0, hNtileos, htile⟩ :=
    exists_mesoscopic_reach_moment_scale hd hpc
  obtain ⟨θden, hθden, hden⟩ := exists_clusterCubeDensity_of_concentration_dimensionExponent hd p
    (cluster_density_concentration d hd p hpc hp1) (Real.sqrt d)
  obtain ⟨Nden, hNdenm, hNden0, hNdenos, hdensity⟩ := hden 0
  obtain ⟨θ₁₂, hθ₁₂, hOs₁₂⟩ := Rigidity.Dirichlet.IsOsBond.exists_max hvarexp hrpart hCvar hCpart
    hNvarm hMpartm hNvaros hMpartos
  obtain ⟨θ₁₂₃, hθ₁₂₃, hOs₁₂₃⟩ := Rigidity.Dirichlet.IsOsBond.exists_max
    (lt_min hvarexp hrpart) hregexpo hθ₁₂ hθreg (hNvarm.max hMpartm) hMregm hOs₁₂ hMregos
  have htileexp : 0 < rhConcExp d / 8 := by have := rhConcExp_pos d; positivity
  obtain ⟨θ₁₂₃₄, hθ₁₂₃₄, hOs₁₂₃₄⟩ := Rigidity.Dirichlet.IsOsBond.exists_max
    (lt_min (lt_min hvarexp hrpart) hregexpo) htileexp hθ₁₂₃ hθtile
    ((hNvarm.max hMpartm).max hMregm) hNtilem hOs₁₂₃ hNtileos
  obtain ⟨θ, hθ, hOs⟩ := Rigidity.Dirichlet.IsOsBond.exists_max
    (lt_min (lt_min (lt_min hvarexp hrpart) hregexpo) htileexp) (densityScaleExponent_pos hd)
    hθ₁₂₃₄ hθden (((hNvarm.max hMpartm).max hMregm).max hNtilem) hNdenm hOs₁₂₃₄ hNdenos
  let X : Configuration d → ℝ := fun ω =>
    max (max (max (max (Nvar ω) (Mpart ω)) (Mreg ω)) (Ntile ω)) (Nden ω)
  have hXm : Measurable X := (((hNvarm.max hMpartm).max hMregm).max hNtilem).max hNdenm
  have hNvar (ω) : Nvar ω ≤ X ω :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hX0 (ω) : 0 ≤ X ω := (hNvar0 ω).trans (hNvar ω)
  have hMpart (ω) : Mpart ω ≤ X ω :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hMreg (ω) : Mreg ω ≤ X ω :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hNtile (ω) : Ntile ω ≤ X ω := (le_max_right _ _).trans (le_max_left _ _)
  have hNden (ω) : Nden ω ≤ X ω := le_max_right _ _
  refine ⟨σ, α, Cvar, Cpart, A₀, Kreg, Ktile, θ, hσ, hσeq, hα, hCvar, hCpart, hKreg,
    hKtile, hθ, sc, X, hXm, hX0, ?_, ?_⟩
  · exact hOs
  · filter_upwards [hvar, hpart, hcell, hreg, htile, hdensity, (partition_estimates hd hpc).1] with
      ω hvar' hpart' hcell' hreg' htile' hden' hP
    refine ⟨hP, hcell', ?_, ?_⟩
    · intro h m k hm hk
      exact hden' h m k ((hNden ω).trans hm) hk
    · intro m hm
      have hrate : (3 : ℝ) ^ (-(α * (m : ℝ))) = ((3 : ℝ) ^ m) ^ (-α) := by
        rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      refine ⟨?_, hpart' m ((hMpart ω).trans hm), hreg' m ((hMreg ω).trans hm),
        htile' m ((hNtile ω).trans hm)⟩
      intro T hT hTU q ξ
      simpa only [hrate] using hvar' m ((hNvar ω).trans hm) T hT hTU q ξ

end Rigidity.Proofs.Regularity
