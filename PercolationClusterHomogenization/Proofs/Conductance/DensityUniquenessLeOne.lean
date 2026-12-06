import PercolationClusterHomogenization.Proofs.Density.ClusterDensityConcentration
import PercolationClusterHomogenization.Proofs.Density.ClusterDensityBounds
import PercolationClusterHomogenization.Proofs.Percolation.BondUniqueness

/-!
# The density concentration and the uniqueness of the infinite cluster for `𝔭_c(d) < 𝔭 ≤ 1`

The two statements of the unit library that are consumed by the proof of Theorem 2 with the
hypothesis `𝔭 < 1`: the concentration of the density of the infinite cluster in triadic cubes
(Dario–Gu, Proposition A.1, `cluster_density_concentration`) and the uniqueness of the infinite
cluster (`supercritical_bond_uniqueness`), in the same form with `𝔭 ≤ 1`.

* `cluster_density_concentration_le_one` is `cluster_density_concentration` for `𝔭_c(d) < 𝔭 ≤ 1`,
  as the instance `ClusterDensityConcentrationAt d 𝔭`: for `𝔭 < 1` it is the existing theorem; for
  `𝔭 = 1` the bond law is the Dirac mass at the fully open configuration, where every vertex lies in
  the infinite cluster and `θ(1) = 1`, so the fluctuation vanishes almost surely and is `O_s(θ)`
  for every `s, θ > 0`.
* `supercritical_bond_uniqueness_le_one` is the second part of `supercritical_bond_uniqueness` for
  `𝔭_c(d) < 𝔭 ≤ 1`: the proof of the unit library (`θ(𝔭) > 0`, zero–one law and Burton–Keane) does
  not use `𝔭 < 1`.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb.Percolation Rigidity.External Rigidity.Proofs.S2

/-- **Concentration of the density of the infinite cluster for `𝔭_c(d) < 𝔭 ≤ 1`** (Dario–Gu,
Proposition A.1 for `𝔭 < 1`; at `𝔭 = 1` the fluctuation is zero almost surely). The statement is
`ClusterDensityConcentrationAt d 𝔭`, so it replaces `cluster_density_concentration d hd p hpc hp1`
with `hp1 : 𝔭 < 1` at the same place. -/
theorem cluster_density_concentration_le_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) :
    ClusterDensityConcentrationAt d p := by
  rcases hp1.lt_or_eq with hlt | heq
  · exact cluster_density_concentration d hd p hpc hlt
  have hp : p = 1 := Subtype.ext (by simpa using heq)
  subst hp
  refine ⟨1, one_pos, fun m k => ?_⟩
  have hden : 0 < ((triadicCube d m k).ncard : ℝ) := by
    rw [ncard_triadicCube]
    positivity
  have hzero : ∀ᵐ ω ∂latticeBondLaw d 1,
      |(infiniteClusterCount (triadicCube d m k) ω : ℝ) /
        ((triadicCube d m k).ncard : ℝ) - theta d 1| = 0 := by
    rw [latticeBondLaw_one, ae_dirac_eq]
    simp only [Filter.eventually_pure]
    have hcount : infiniteClusterCount (triadicCube d m k) (allOpen d) =
        (triadicCube d m k).ncard := by
      classical
      rw [infiniteClusterCount_triadicCube, ncard_triadicCube, ← card_triadicCubeFinset m k,
        Finset.filter_true_of_mem fun y _ => allOpen_mem_infiniteComponentEvent y]
    rw [hcount, theta_one, div_self hden.ne', sub_self, abs_zero]
  set s : ℝ := 2 * ((d : ℝ) - 1) / (3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) - 1) with hs
  have hs0 : 0 < s := densityExponent_pos d hd
  set θ : ℝ := (3 : ℝ) ^ (-((d : ℝ) * (m : ℝ)) / 2) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hconst : ∀ᵐ ω ∂latticeBondLaw d 1,
      Real.exp (Real.rpow (max (|(infiniteClusterCount (triadicCube d m k) ω : ℝ) /
        ((triadicCube d m k).ncard : ℝ) - theta d 1| / (1 * θ)) 0) s) = 1 := by
    filter_upwards [hzero] with ω h0
    rw [h0, zero_div, max_self]
    change Real.exp ((0 : ℝ) ^ s) = 1
    rw [Real.zero_rpow hs0.ne', Real.exp_zero]
  refine ⟨?_, ?_⟩
  · exact (integrable_const (1 : ℝ)).congr (hconst.mono fun ω h => h.symm)
  · rw [integral_congr_ae hconst]
    simp

/-- **Uniqueness of the infinite cluster for `𝔭_c(d) < 𝔭 ≤ 1`**: the second part of
`supercritical_bond_uniqueness` with `𝔭 ≤ 1`, in the same arguments (`hd` and `hp1` are not
needed by the proof: the zero–one law and Burton–Keane give uniqueness from `θ(𝔭) > 0`, which holds
for `𝔭_c(d) < 𝔭`). -/
theorem supercritical_bond_uniqueness_le_one (d : ℕ) [NeZero d] (_hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < (p : ℝ)) (_hp1 : (p : ℝ) ≤ 1) :
    latticeBondLaw d p (uniqueInfiniteComponentEvent d) = 1 :=
  Rigidity.Percolation.uniqueInfiniteComponentEvent_eq_one_of_criticalProbability_lt d p hpc

end Rigidity.Conductance
