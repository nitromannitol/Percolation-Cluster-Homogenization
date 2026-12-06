import PercolationClusterHomogenization.Proofs.Conductance.Ahom
import PercolationClusterHomogenization.Proofs.Conductance.SourcePartitionNuMeasurable
import PercolationClusterHomogenization.Proofs.Partition.SourcePartitionScale

/-!
# The homogenized matrix for the partition of Armstrong and Dario

On a triadic cube `U` of scale at least `2` resolved by the paper's partition, `cl_𝒫(U) = U` and
`C_*(U)` is the crossing cluster of `U`, so the paper's `ν(U, p)` (`sourceNu`) is the cube formula
`envCubeNu` (`sourceNu_eq_envCubeNu`). On the library's partition event and a cube resolved by the
library's partition, it is the library's `envNu` (`sourceNu_eq_envNu_of_resolved`). Above the random
scale of `exists_sourcePartition_bridge` the two responses agree (`exists_sourceNu_bridge`); as the
cube `□_n` is resolved with probability at least `1 - C exp(-c 3ⁿ)`, the means of the paper's
`ν(□_n, p)` converge to `½ p · ā p` (`tendsto_sourceNuMean`, AD18.tex:2674–2689), and Definition 5.1
for the paper's partition characterizes exactly the library's matrix `ā` (`isSourceAhom_iff`),
which at `λ = 1` is `cubeAhom` (`isSourceAhom_unitLaw_iff`).
-/

open MeasureTheory Filter Topology LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped Matrix

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- On a triadic cube of scale at least `2` resolved by the paper's partition, the paper's `ν` is
the cube formula `envCubeNu`. -/
theorem sourceNu_eq_envCubeNu (a : Environment d lam) {U : TriadicCube d} (hU : 2 ≤ U.scale)
    (hcell : ∀ z ∈ U.vertices,
      IsSourceCellAt (openEdges a) z (sourcePartitionCube (openEdges a) z))
    (hres : ∀ z ∈ U.vertices, (sourcePartitionCube (openEdges a) z).scale ≤ U.scale)
    (p : Fin d → ℝ) :
    sourceNu a U.toIntegerCube.vertices p = envCubeNu a U p := by
  classical
  obtain ⟨hcl, -, hcc⟩ := sourcePartition_resolved hU hcell hres
  have hint : ∀ x ∈ sourceClusterVertices (openEdges a) U.toIntegerCube.vertices,
      x ∉ latticeBoundary (sourcePartitionClosure (openEdges a) U.toIntegerCube.vertices) ↔
        U.IsLatticeInterior x := by
    intro x hx
    have hxcl : x ∈ sourcePartitionClosure (openEdges a) U.toIntegerCube.vertices :=
      (Finset.mem_filter.1 hx).1
    rw [hcl] at hxcl
    simp only [latticeBoundary, hcl, Set.mem_setOf_eq, not_and, not_not,
      TriadicCube.IsLatticeInterior]
    constructor
    · intro h y hy
      exact (U.mem_toIntegerCube_vertices y).1 (h hxcl y hy)
    · intro h _ y hy
      exact (U.mem_toIntegerCube_vertices y).2 (h y hy)
  have hc : ((sourcePartitionClosure (openEdges a) U.toIntegerCube.vertices).card : ℝ) =
      U.latticeVolume := by
    rw [hcl, TriadicCube.card_toIntegerCube_vertices]
  unfold sourceNu sourceHarmonic envCubeNu envCubeHarmonic
  rw [hc]
  exact iSup_envObjective_congr a hcc
    (T₁ := {x | x ∉ latticeBoundary (sourcePartitionClosure (openEdges a)
      U.toIntegerCube.vertices)})
    (T₂ := {x | U.IsLatticeInterior x}) hint p _

/-- **Agreement on the library's resolved cubes.** On the library's partition event, for a cube
resolved by the library's partition, the paper's `ν(U, p)` is the library's `envNu`. -/
theorem sourceNu_eq_envNu_of_resolved (hd : 0 < d) (a : Environment d lam)
    (hP : PartitionEvent (openEdges a)) {U : TriadicCube d}
    (hU : PartitionResolved (openEdges a) U) (p : Fin d → ℝ) :
    sourceNu a U.toIntegerCube.vertices p = envNu a U.toIntegerCube.vertices p := by
  have hc := U.center_mem
  have hgood := mem_goodCubes_of_partitionCube_le hP hc (hU _ hc)
  have h3 := TriadicCube.three_le_scale_of_mem_goodCubes hgood
  rw [sourceNu_eq_envCubeNu a (by omega) (fun z _ => (isSourceCellAt_sourcePartitionCube hP z).1)
    (fun z hz => (isSourceCellAt_sourcePartitionCube hP z).2.trans (hU z hz)) p,
    envNu_eq_envCubeNu hd hP hU p]

/-- **The responses agree above the random scale**: almost surely, for every `m` with `X ≤ 3^m`, the
paper's `ν(□_m, p)` is the library's, on the closure and on the cube. -/
theorem exists_sourceNu_bridge [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ X : Environment d lam → ℝ, Measurable X ∧ ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun a => Real.exp (X a / θ)) (environmentLaw d lam P₀ h.carried) ∧
      ∫ a, Real.exp (X a / θ) ∂(environmentLaw d lam P₀ h.carried) ≤ 2 ∧
      ∀ᵐ a ∂(environmentLaw d lam P₀ h.carried), ∀ m : ℕ, X a ≤ (3 : ℝ) ^ m →
        ∀ p : Fin d → ℝ,
          sourceNu a (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices p = envCubeNu a ⟨m, 0⟩ p ∧
          sourceNu a (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices p =
            envNu a (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices p := by
  obtain ⟨X, hXm, θ, hθ, hint, hle, hae⟩ :=
    exists_sourcePartition_bridge h.two_le h.supercritical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨fun a => X (openEdges a), hXm.comp measurable_openEdges, θ, hθ,
    integrable_comp_openEdges h hint, ?_, ?_⟩
  · rw [integral_comp_openEdges h hint]
    exact hle
  · filter_upwards [ae_openEdges h.carried hae] with a ha m hm p
    obtain ⟨hP, hres, -⟩ := ha m hm
    have hsn := sourceNu_eq_envNu_of_resolved hd a hP hres p
    exact ⟨hsn.trans (envNu_eq_envCubeNu hd hP hres p), hsn⟩

/-- The means of the paper's `ν(□_n, ·)` and of the library's `ν(□_n, ·)` differ by at most
`2 d (Σ |p_i|)² C exp(-c 3ⁿ)`. -/
theorem exists_abs_sourceNuMean_sub_envNuMean_le [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (n : ℕ) (p : Fin d → ℝ),
      |sourceNuMean h n p - envNuMean h n p| ≤
        2 * d * (∑ i, |p i|) ^ 2 * (C * Real.exp (-c * (3 : ℝ) ^ n)) := by
  classical
  obtain ⟨C₀, c, hc, hbd⟩ := exists_measure_not_resolved_le h.two_le h.supercritical
  refine ⟨max C₀ 0, c, le_max_right _ _, hc, fun n p => ?_⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set μ := environmentLaw d lam P₀ h.carried with hμ
  set R : TriadicCube d := ⟨n, 0⟩ with hR
  set E : Set (Environment d lam) := openEdges ⁻¹'
    {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} with hE
  have hEμ : μ E ≤ ENNReal.ofReal (max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n)) :=
    calc μ E ≤ μ.map openEdges
          {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} :=
          Measure.le_map_apply measurable_openEdges.aemeasurable _
      _ = latticeBondLaw d (openProbability P₀)
          {ω : Configuration d | ∃ z ∈ R.vertices, R.scale < (partitionCube ω z).scale} := by
          rw [hμ, environmentLaw_map_openEdges]
      _ ≤ ENNReal.ofReal (C₀ * Real.exp (-c * (3 : ℝ) ^ n)) := hbd R
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hEreal : μ.real E ≤ max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hEμ
  have hdiff : sourceNuMean h n p - envNuMean h n p =
      ∫ a : Environment d lam,
        (sourceNu a R.toIntegerCube.vertices p - envNu a R.toIntegerCube.vertices p) ∂μ :=
    (integral_sub (integrable_sourceNu_cube h R p) (integrable_envNu h R p)).symm
  have hvanish : ∀ᵐ a ∂μ, a ∉ E →
      sourceNu a R.toIntegerCube.vertices p - envNu a R.toIntegerCube.vertices p = 0 := by
    filter_upwards [ae_partitionEvent_environmentLaw h] with a ha haE
    have hres : PartitionResolved (openEdges a) R := fun z hz => by
      by_contra hlt
      exact haE ⟨z, hz, not_le.1 hlt⟩
    rw [sourceNu_eq_envNu_of_resolved hd a ha hres p, sub_self]
  have hM : ∀ a : Environment d lam,
      ‖sourceNu a R.toIntegerCube.vertices p - envNu a R.toIntegerCube.vertices p‖ ≤
        d * (∑ i, |p i|) ^ 2 := by
    intro a
    rw [Real.norm_eq_abs, abs_le]
    have h1 := sourceNu_nonneg a R.toIntegerCube.vertices p
    have h2 := sourceNu_le a R.toIntegerCube.vertices p
    have h3 := envNu_nonneg a R.toIntegerCube.vertices p
    have h4 := envNu_le a R.toIntegerCube.vertices p
    constructor <;> linarith
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := E)
    (f := fun a => sourceNu a R.toIntegerCube.vertices p - envNu a R.toIntegerCube.vertices p)
    (lt_of_le_of_lt hEμ ENNReal.ofReal_lt_top) fun a _ => hM a
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hvanish, ← hdiff, Real.norm_eq_abs] at hnorm
  have hM0 : 0 ≤ (d : ℝ) * (∑ i, |p i|) ^ 2 := by positivity
  refine hnorm.trans ?_
  calc (d : ℝ) * (∑ i, |p i|) ^ 2 * μ.real E
      ≤ d * (∑ i, |p i|) ^ 2 * (max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hEreal hM0
    _ ≤ 2 * d * (∑ i, |p i|) ^ 2 * (max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n)) := by
        have : 0 ≤ max C₀ 0 * Real.exp (-c * (3 : ℝ) ^ n) :=
          mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
        nlinarith [mul_nonneg hM0 this]

/-- The difference of the means of the paper's `ν(□_n, p)` and of the library's tends to `0`. -/
theorem tendsto_sourceNuMean_sub_envNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (p : Fin d → ℝ) :
    Tendsto (fun n => sourceNuMean h n p - envNuMean h n p) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := exists_abs_sourceNuMean_sub_envNuMean_le h
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c * (3 : ℝ) ^ n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).const_mul_atTop_of_neg
        (neg_neg_of_pos hc))
  refine squeeze_zero_norm (fun n => ?_) (by
    simpa only [mul_zero] using
      (hexp.const_mul C).const_mul (2 * d * (∑ i, |p i|) ^ 2))
  rw [Real.norm_eq_abs]
  exact hbd n p

/-- The means of the paper's `ν(□_n, p)` converge to `½ p · ā p`. -/
theorem tendsto_sourceNuMean [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (p : Fin d → ℝ) :
    Tendsto (fun n => sourceNuMean h n p) atTop (𝓝 (1 / 2 * (p ⬝ᵥ (envAhom h *ᵥ p)))) := by
  have := (tendsto_sourceNuMean_sub_envNuMean h p).add (tendsto_envNuMean h p)
  simpa only [sub_add_cancel, zero_add] using this

/-- **The homogenized matrices are equal**: Definition 5.1 for the paper's partition characterizes
exactly the library's `ā`. -/
theorem isSourceAhom_iff [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (h : SourceAssumptions d lam P₀) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsSourceAhom h A ↔ A = envAhom h := by
  rw [eq_envAhom_iff]
  refine and_congr_right fun _ => forall_congr' fun p => ?_
  constructor
  · intro hlim
    have := hlim.sub (tendsto_sourceNuMean_sub_envNuMean h p)
    simpa only [sub_sub_cancel, sub_zero] using this
  · intro hlim
    have := (tendsto_sourceNuMean_sub_envNuMean h p).add hlim
    simpa only [sub_add_cancel, zero_add] using this

/-- At `λ = 1` and `P₀ = 𝔭 δ₁ + (1 − 𝔭) δ₀`, the matrix of Definition 5.1 for the paper's partition
is the unit library's `cubeAhom 𝔭`. -/
theorem isSourceAhom_unitLaw_iff [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsSourceAhom (sourceAssumptions_unitLaw hd hpc) A ↔ A = cubeAhom p := by
  rw [isSourceAhom_iff, envAhom_unitLaw hd hpc]

end Rigidity.Conductance
