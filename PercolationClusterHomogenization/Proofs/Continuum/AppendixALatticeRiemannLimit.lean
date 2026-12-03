import PercolationClusterHomogenization.Proofs.Continuum.AppendixALatticeRiemannEstimate

/-!
# Centered lattice Riemann sums

The mean of a continuous function over the physical lattice centers tends to
its normalized integral over the physical cube.
-/

open MeasureTheory Set Filter LatticeProb.Percolation Rigidity.Percolation
open scoped BigOperators Topology

namespace PercolationClusterHomogenization.Continuum

noncomputable section

/-- The normalized centered lattice sums converge to the normalized physical integral. -/
theorem tendsto_appendixALattice_mean (d m : ℕ) (f : Point d → ℝ)
    (hf : ContinuousOn f (Metric.closedBall 0 ((3 : ℝ) ^ m / 2))) :
    Tendsto (fun N : ℕ =>
      (((originCube d (m + N)).toIntegerCube.vertices.card : ℝ)⁻¹) *
        ∑ z ∈ (originCube d (m + N)).toIntegerCube.vertices,
          f (fun i => ((3 : ℝ) ^ N)⁻¹ * (z i : ℝ))) atTop
      (𝓝 (appendixAAverage m (appendixACube d m) f)) := by
  let R : ℝ := (3 : ℝ) ^ m / 2
  let K : Set (Point d) := Metric.closedBall 0 R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hK : IsCompact K := isCompact_closedBall _ _
  have hball (x : Point d) (hx : x ∈ appendixAHalfOpenCube d m) : x ∈ K := by
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(hx i).1, le_of_lt (hx i).2⟩
  have hcell (N : ℕ) (z : Vertex d)
      (hz : z ∈ (originCube d (m + N)).toIntegerCube.vertices) :
      appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z ⊆ K := by
    intro x hx
    apply hball
    rw [← iUnion_appendixALatticeCell d m N]
    exact Set.mem_iUnion₂.mpr ⟨z, hz, hx⟩
  have hint (N : ℕ) (z : Vertex d)
      (hz : z ∈ (originCube d (m + N)).toIntegerCube.vertices) :
      IntegrableOn f (appendixALatticeCell (((3 : ℝ) ^ N)⁻¹) z) :=
    (hf.integrableOn_compact hK).mono_set (hcell N z hz)
  have hu := hK.uniformContinuousOn_of_continuous hf
  have hmesh : Tendsto (fun N : ℕ => ((3 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by positivity)
        (show (3 : ℝ)⁻¹ < 1 by norm_num))
  have hv : 0 < (volume (appendixACube d m)).toReal := by
    rw [volume_appendixACube_toReal]
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hmesh.eventually (Iio_mem_nhds hδ))
  refine ⟨N₀, fun N hN => ?_⟩
  let h : ℝ := ((3 : ℝ) ^ N)⁻¹
  let s := (originCube d (m + N)).toIntegerCube.vertices
  have hh : 0 < h := by dsimp [h]; positivity
  have he : ∀ z ∈ s, ∀ x ∈ appendixALatticeCell h z,
      |f (fun i => h * (z i : ℝ)) - f x| ≤ ε / 2 := by
    intro z hz x hx
    have hcenter : (fun i => h * (z i : ℝ)) ∈ K := by
      apply hball
      exact latticeCenter_mem_appendixAHalfOpenCube d m N z hz
    have hdist : dist x (fun i => h * (z i : ℝ)) < δ := by
      have hhδ : h < δ := hN₀ N hN
      have hd := dist_le_half_of_mem_appendixALatticeCell hh z hx
      linarith
    have hb := hδu x (hcell N z hz hx) _ hcenter hdist
    rw [Real.dist_eq] at hb
    exact le_of_lt (by simpa only [abs_sub_comm] using hb)
  have hb := abs_lattice_sum_sub_integral_le d m N f (ε / 2) (hint N) he
  have hn := appendixALatticeCell_volume_mul_card d m N (0 : Vertex d)
  rw [volume_appendixALatticeCell_toReal hh] at hn
  change h ^ d * (s.card : ℝ) = _ at hn
  have hs : (s.card : ℝ) ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hn
    linarith
  have hnorm : (s.card : ℝ)⁻¹ = (volume (appendixACube d m)).toReal⁻¹ * h ^ d := by
    rw [← hn]
    field_simp [ne_of_gt hh, hs]
  change dist ((s.card : ℝ)⁻¹ * ∑ z ∈ s, f (fun i => h * (z i : ℝ)))
    (appendixAAverage m (appendixACube d m) f) < ε
  rw [Real.dist_eq, appendixAAverage, smul_eq_mul, ← volume_appendixACube_toReal,
    hnorm, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hv)]
  calc
    _ ≤ (volume (appendixACube d m)).toReal⁻¹ *
        (ε / 2 * (volume (appendixACube d m)).toReal) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hv.le)
    _ = ε / 2 := by field_simp [ne_of_gt hv]
    _ < ε := half_lt_self hε

end
end PercolationClusterHomogenization.Continuum
