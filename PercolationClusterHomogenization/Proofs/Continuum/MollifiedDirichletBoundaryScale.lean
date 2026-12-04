import PercolationClusterHomogenization.Proofs.Continuum.MollifiedDirichletAverages

/-!
# The boundary-layer scale for the homogenized Dirichlet solution

The scale `⌈7m/8⌉₊` lies strictly below `m` for `m ≥ 8`, giving the
positive-side-length inner cube used in the physical-volume estimates. The
source prints `m ≤ l` near the definition of `l`; the ceiling formula instead
gives `l < m` in this range. The regularity application uses the gradient of
the boundary datum and the Hessian of the solution, correcting the variables
in the preceding displayed estimates. The estimates hold above the common
geometric–Meyers threshold; comparison with the original Meyers threshold is
not asserted.
-/

open MeasureTheory LatticeProb.Percolation Rigidity.Dirichlet Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open PercolationClusterHomogenization.Continuum
open scoped ENNReal

namespace Rigidity.Continuum

/-- The source boundary-layer scale is positive and strictly below the outer scale. -/
theorem seven_eighths_ceil_bounds {m : ℕ} (hm : 8 ≤ m) :
    1 ≤ ⌈7 * (m : ℝ) / 8⌉₊ ∧ ⌈7 * (m : ℝ) / 8⌉₊ < m := by
  have hmreal : (8 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · exact Nat.ceil_pos.mpr (by linarith)
  · have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 7 * (m : ℝ) / 8 by positivity)
    have h : (⌈7 * (m : ℝ) / 8⌉₊ : ℝ) < m := by linarith
    exact_mod_cast h

/-- The gradient and interior Hessian estimates at the source boundary-layer
scale, above the common geometric–Meyers scale. -/
theorem exists_mollifiedHomogenized_averages_seven_eighths
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ℝ} (hp : 2 < p) :
    ∃ r : ℝ, 2 < r ∧ r < (p + 2) / 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (prob : unitInterval), criticalProbability d < (prob : ℝ) → ∀ (ρ : CellKernel d),
    ∃ K s θ : ℝ, 1 ≤ K ∧ 0 < s ∧ 0 < θ ∧
      ∃ M : Configuration d → ℝ, Measurable M ∧ (∀ ω, 0 ≤ M ω) ∧ IsOsBond d prob M s θ ∧
        ∀ᵐ ω ∂latticeBondLaw d prob, ∃ hP : PartitionEvent ω,
          ∀ m : ℕ, 8 ≤ m → M ω ≤ (3 : ℝ) ^ m →
            ∃ hU : PartitionResolved ω (originCube d m),
            ∀ u : Vertex d → ℝ,
              let corner : Point d := fun _ => -(((3 : ℝ) ^ m - 1) / 2)
              let f := mollifiedCubeDatumGraph (by omega : 0 < d) hP m hU u ρ
                (ENNReal.ofReal ((p + 2) / 2))
              ∀ v : WeakW1 (triadicOpenCube m corner) 2,
                SameTrace v (weakW1_mono_exponent f (by
                  simpa using ENNReal.ofReal_le_ofReal
                    (show (2 : ℝ) ≤ (p + 2) / 2 by linarith))) →
                IsHomogenizedHarmonic prob v →
                volumeAveragePower (triadicOpenCube m corner) r (gradMagnitude v.grad) ≤
                  C * ENNReal.ofReal (K * cubeGradNorm ω m p u) ∧
                let l := ⌈7 * (m : ℝ) / 8⌉₊
                let innerCorner : Point d := fun _ => -(((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2)
                let side : ℝ := (3 : ℝ) ^ m - (3 : ℝ) ^ l
                ∃ (w : WeakW1 (openCube innerCorner side) 2) (h : WeakH2 _ w),
                  w.value =ᵐ[volume.restrict (openCube innerCorner side)] v.value ∧
                  (∀ i, w.grad i =ᵐ[volume.restrict (openCube innerCorner side)] v.grad i) ∧
                  ENNReal.ofReal ((3 : ℝ) ^ l) *
                    volumeAveragePower (openCube innerCorner side) 2 (hessMagnitude h.hess) ≤
                  C * ENNReal.ofReal (K * cubeGradNorm ω m p u) := by
  obtain ⟨r, hr, hrt, C, hC, hregularity⟩ :=
    exists_mollifiedHomogenized_averages_geometricMeyers_scale hd hp
  refine ⟨r, hr, hrt, C, hC, ?_⟩
  intro prob hpc ρ
  obtain ⟨ε, CM, K, s, θ, hε, hCM, hK, hs, hθ, M, hMm, hM0, hMos, hM⟩ :=
    hregularity prob hpc ρ
  refine ⟨K, s, θ, hK, hs, hθ, M, hMm, hM0, hMos, ?_⟩
  filter_upwards [hM] with ω hω
  obtain ⟨hP, hQ, hscales⟩ := hω
  refine ⟨hP, fun m hm hMscale => ?_⟩
  obtain ⟨hU, hbound⟩ := hscales m hMscale
  refine ⟨hU, fun u v htrace hv => ?_⟩
  obtain ⟨hl, hlm⟩ := seven_eighths_ceil_bounds hm
  exact (hbound u v htrace hv _ hl hlm).2

end Rigidity.Continuum
