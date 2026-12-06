import PercolationClusterHomogenization.Proofs.Partition.SourcePartitionBridge
import PercolationClusterHomogenization.Proofs.Partition.SourcePartitionMeasurability
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeSizeMoments

/-!
# The bridge above a random scale for the partition of Armstrong and Dario

For supercritical bond percolation, almost surely the cube `□_𝒫(x)` of the paper's partition
exists at every point (AD18.tex:661) and its size has an exponential moment uniform in `x`
(AD18.tex:1084–1094, (2.25)): `□_𝒫(x)` is contained in the cube of the library's partition, whose
size has an exponential moment (`partition_estimates`). The cubes `□_𝒫(x)` form a partition on the
library's partition event (AD18.tex:661–662). Finally, for the random scale `X = size(𝒫(0))` of the
library's partition, every cube `□_m` with `X ≤ 3^m` is resolved by both partitions, so
`cl_𝒫(□_m) = □_m`, the crossing cluster of `□_m` is unique, and `C_*(□_m)` is the crossing cluster
(AD18.tex:1050, 1094–1099).
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation MeasureTheory Rigidity.External

variable {d : ℕ}

/-- AD18.tex:1084–1094, (2.25), for the paper's partition: for supercritical bond percolation,
almost surely the cube `□_𝒫(x)` exists at every point, and its size has an exponential moment
uniform in `x`. -/
theorem sourcePartition_estimates [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    (∀ᵐ ω ∂(latticeBondLaw d p), ∀ x, IsSourceCellAt ω x (sourcePartitionCube ω x)) ∧
      ∃ θ : ℝ, 0 < θ ∧ ∀ x : Vertex d,
        Integrable (fun ω => Real.exp ((3 : ℝ) ^ (sourcePartitionCube ω x).scale / θ))
          (latticeBondLaw d p) ∧
        ∫ ω, Real.exp ((3 : ℝ) ^ (sourcePartitionCube ω x).scale / θ)
          ∂(latticeBondLaw d p) ≤ 2 := by
  obtain ⟨hPae, ⟨θ, hθ, hmom⟩, -⟩ := partition_estimates hd hpc
  refine ⟨hPae.mono fun ω hP x => (isSourceCellAt_sourcePartitionCube hP x).1, θ, hθ,
    fun x => ?_⟩
  have hle : ∀ᵐ ω ∂(latticeBondLaw d p),
      Real.exp ((3 : ℝ) ^ (sourcePartitionCube ω x).scale / θ) ≤
        Real.exp (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x / θ) := by
    filter_upwards [hPae] with ω hP
    refine Real.exp_le_exp.2 ?_
    rw [stoppingSize_goodCubes_eq hP x]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (isSourceCellAt_sourcePartitionCube hP x).2) hθ.le
  have hmeas : Measurable fun ω : Configuration d =>
      Real.exp ((3 : ℝ) ^ (sourcePartitionCube ω x).scale / θ) :=
    Real.measurable_exp.comp ((measurable_three_pow_sourcePartitionCube_scale x).div_const θ)
  have hint : Integrable (fun ω => Real.exp ((3 : ℝ) ^ (sourcePartitionCube ω x).scale / θ))
      (latticeBondLaw d p) := by
    refine (hmom x).1.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hle] with ω h
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h
  exact ⟨hint, (integral_mono_ae hint (hmom x).1 hle).trans (hmom x).2⟩

/-- The cubes `□_𝒫(x)` form a partition (AD18.tex:661–662): on the library's partition event, the
cube of the paper's partition at a point of `□_𝒫(x)` is `□_𝒫(x)`. -/
theorem sourcePartitionCube_eq_of_mem {ω : Configuration d} (hP : PartitionEvent ω)
    {x z : Vertex d} (hz : z ∈ (sourcePartitionCube ω x).vertices) :
    sourcePartitionCube ω z = sourcePartitionCube ω x := by
  obtain ⟨hcell, -⟩ := isSourceCellAt_sourcePartitionCube hP x
  have hzstop : IsSourceStoppingAt ω z (sourcePartitionCube ω x) :=
    ⟨hz, hcell.1.2.1, hcell.1.2.2⟩
  refine sourcePartitionCube_eq_of_isSourceCellAt ⟨hzstop, fun R hR => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hsub := TriadicCube.vertices_subset_of_mem_of_scale_le hz hR.1 hlt.le
  exact absurd (hcell.2 R ⟨hsub hcell.1.1, hR.2.1, hR.2.2⟩) (not_le.2 hlt)

/-- **Bridge to the paper's partition.** For supercritical bond percolation there is a random scale
`X` with an exponential moment such that almost surely, for every `m` with `X ≤ 3^m`, the cube `□_m`
is resolved by both partitions, `cl_𝒫(□_m) = □_m` for the paper's partition, the crossing cluster
of `□_m` is unique, and the paper's `C_*(□_m)` is the crossing cluster of `□_m`. -/
theorem exists_sourcePartition_bridge [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ X : Configuration d → ℝ, Measurable X ∧ ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun ω => Real.exp (X ω / θ)) (latticeBondLaw d p) ∧
      ∫ ω, Real.exp (X ω / θ) ∂(latticeBondLaw d p) ≤ 2 ∧
      ∀ᵐ ω ∂(latticeBondLaw d p), ∀ m : ℕ, X ω ≤ (3 : ℝ) ^ m →
        PartitionEvent ω ∧ PartitionResolved ω ⟨m, 0⟩ ∧
        (∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
          IsSourceCellAt ω z (sourcePartitionCube ω z) ∧ (sourcePartitionCube ω z).scale ≤ m) ∧
        sourcePartitionClosure ω (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices =
          (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices ∧
        (((⟨m, 0⟩ : TriadicCube d).crossingCluster ω).Nonempty ∧
          ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).crossingCluster ω,
            ∀ y ∈ (⟨m, 0⟩ : TriadicCube d).crossingCluster ω,
              (openIn ω ((⟨m, 0⟩ : TriadicCube d).crossingCluster ω)).Reachable x y) ∧
        sourceClusterVertices ω (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices =
          crossingClusterVertices ω ⟨m, 0⟩ := by
  obtain ⟨hPae, ⟨θ, hθ, hmom⟩, -⟩ := partition_estimates hd hpc
  refine ⟨fun ω => TriadicCube.stoppingSize (TriadicCube.goodCubes ω) 0,
    measurable_stoppingSize_goodCubes 0, θ, hθ, (hmom 0).1, (hmom 0).2, ?_⟩
  filter_upwards [hPae] with ω hP m hm
  have hs0 : (partitionCube ω 0).scale ≤ m := by
    rw [stoppingSize_goodCubes_eq hP 0] at hm
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hm
  have h0 : (0 : Vertex d) ∈ (⟨m, 0⟩ : TriadicCube d).vertices := by
    intro i
    show |2 * (0 - (⟨m, 0⟩ : TriadicCube d).side * 0)| < (⟨m, 0⟩ : TriadicCube d).side
    simpa using (⟨m, 0⟩ : TriadicCube d).side_pos
  have hres : PartitionResolved ω ⟨m, 0⟩ := by
    intro z hz
    by_contra hlt
    rw [not_le] at hlt
    have hsub := TriadicCube.vertices_subset_of_mem_of_scale_le hz
      (mem_partitionCube hP z) (le_of_lt hlt)
    have heq := partitionCube_eq_of_mem hP (hsub h0)
    rw [heq] at hs0
    exact absurd hlt (not_lt.2 hs0)
  have h3 : 3 ≤ m := (three_le_scale_partitionCube hP 0).trans hs0
  have hcell : ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
      IsSourceCellAt ω z (sourcePartitionCube ω z) :=
    fun z _ => (isSourceCellAt_sourcePartitionCube hP z).1
  have hscale : ∀ z ∈ (⟨m, 0⟩ : TriadicCube d).vertices,
      (sourcePartitionCube ω z).scale ≤ (⟨m, 0⟩ : TriadicCube d).scale :=
    fun z hz => (isSourceCellAt_sourcePartitionCube hP z).2.trans (hres z hz)
  obtain ⟨hcl, hcr, hcc⟩ := sourcePartition_resolved (U := (⟨m, 0⟩ : TriadicCube d))
    (by change 2 ≤ m; omega) hcell hscale
  exact ⟨hP, hres, fun z hz => ⟨hcell z hz, hscale z hz⟩, hcl, hcr, hcc⟩

end Rigidity.Percolation
