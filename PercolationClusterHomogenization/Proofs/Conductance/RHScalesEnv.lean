import PercolationClusterHomogenization.Proofs.Conductance.RHEventEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHEvent

/-!
# The reverse Hölder event with conductances holds on cubes with small partition cubes

The weighted version of `rhCube_of_scales` (`Proofs/Cluster/GeneralRHEvent.lean`), Lemma 3.6 of
Armstrong and Dario, deterministic part. For every environment `a` with the partition event at
`openEdges a`, a cube `cube k x₀` whose triple has partition cubes of scale at most `k - 2` and
reach moment `∑_{3□} partitionReach^{2d(d+2)} ≤ C_G |3□|` satisfies `RHCubeEnv` with the constant
`rhConstEnv lam d CS CG = rhConst d CS CG / λ` (`rhCubeEnv_of_scales`), the unit constant
divided by `λ` (`reverse_holder_clusterEnergy_env`), and so `RHCubeLam` holds for the
configuration (`rhCubeLam_of_scales`). The proof is that of `rhCube_of_scales`, the zero energy on
the parts of `C` closed under all open edges coming from `caccioppoli_env`
(`clusterGradSq_eq_zero_of_closed_env`); the cluster of the triple with its Sobolev weight
(`exists_box_rh_cube`) and the partition geometry do not involve the conductances.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Section5
open scoped BigOperators Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Scales

/-- **Zero energy on a closed set with conductances.** On a finite set closed under all open edges,
a function harmonic for `envLaplacian a` at every point has zero energy, by the Caccioppoli
inequality `caccioppoli_env` with an arbitrary radius. -/
theorem clusterGradSq_eq_zero_of_closed_env (a : Environment d lam) (hd : 0 < d)
    (D : Finset (Vertex d)) (hD : ∀ z ∈ D, ∀ w, (openGraph (openEdges a)).Adj z w → w ∈ D)
    (u : Vertex d → ℝ) (hu : ∀ z ∈ D, envLaplacian a u z = 0) {z : Vertex d} (hz : z ∈ D) :
    clusterGradSq (openEdges a) D u z = 0 := by
  have hlam : (0 : ℝ) < lam := lam.2.1
  set S := ∑ x ∈ D, clusterGradSq (openEdges a) D u x with hS
  set M := ∑ x ∈ D.filter (fun x => ¬ (x ∈ D ∧ ∀ y, (nearestNeighborGraph d).Adj x y → y ∈ D)),
    u x ^ 2 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hcac : ∀ r : ℝ, 0 < r → S ≤ 8 * d / (lam * r ^ 2) * M := fun r hr =>
    caccioppoli_env a D D subset_rfl hr (fun x _ z hz hex => by
      obtain ⟨y, hadj, hy⟩ := hex
      exact absurd (hD z hz y hadj) hy) u (fun x hx _ => hu x hx)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hS0 : S ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set r : ℝ := Real.sqrt (16 * d * (M + 1) / (lam * S)) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r ^ 2 = 16 * d * (M + 1) / (lam * S) := Real.sq_sqrt (by positivity)
    have h := hcac r hr0
    rw [hr2] at h
    have e : 8 * (d : ℝ) / (lam * (16 * d * (M + 1) / (lam * S))) * M =
        S * (M / (2 * (M + 1))) := by
      field_simp
      ring
    rw [e] at h
    have : M / (2 * (M + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  have hnn : ∀ x ∈ D, 0 ≤ clusterGradSq (openEdges a) D u x :=
    fun x _ => clusterGradSq_nonneg (openEdges a) D u x
  have hS' : S = 0 := le_antisymm hS0 (Finset.sum_nonneg hnn)
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hS' z hz

/-- The constant of the reverse Hölder inequality on the cubes of the triple with small partition
cubes, with conductances: `rhConst d CS CG / λ`. -/
noncomputable def rhConstEnv (lam : Set.Ioc (0 : ℝ) 1) (d : ℕ) (CS CG : ℝ) : ℝ :=
  8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) / (lam : ℝ) * (3 : ℝ) ^ (d + 2)

/-- The constant of the weighted reverse Hölder event is the unit constant `rhConst d CS CG`
divided by `λ`. -/
theorem rhConstEnv_eq (lam : Set.Ioc (0 : ℝ) 1) (d : ℕ) (CS CG : ℝ) :
    rhConstEnv lam d CS CG = rhConst d CS CG / lam := by
  unfold rhConstEnv rhConst
  ring

/-- **The reverse Hölder inequality on a cube with small partition cubes, for an environment**
(Lemma 3.6 of Armstrong and Dario, deterministic part, for every set of the triple closed under its
open edges): the statement of `rhCube_of_scales` for `RHCubeEnv`, with the constant divided by
`λ`. -/
theorem rhCubeEnv_of_scales (hd : 2 ≤ d) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ {CG : ℝ}, 0 ≤ CG → ∀ (b : Environment d lam),
      PartitionEvent (openEdges b) →
      ∀ (k : ℕ) (x₀ : Vertex d),
      (∀ z ∈ enl 1 k x₀, (partitionCube (openEdges b) z).scale + 2 ≤ k) →
      ∑ z ∈ enl 1 k x₀, partitionReach (openEdges b) z ^ (2 * d * (d + 2)) ≤
        ENNReal.ofReal CG * 3 ^ ((k + 1) * d) →
      RHCubeEnv (rhConstEnv lam d CS CG) b k x₀ := by
  have hd0 : 0 < d := by omega
  obtain ⟨CS, hCS, hbox⟩ := exists_box_rh_cube hd
  refine ⟨CS, hCS, fun {CG} hCG b hP k x₀ hres hreach => ?_⟩
  set ω := openEdges b with hω
  have hres' : ∀ z ∈ enl 1 k x₀, (partitionCube ω z).scale + 1 ≤ k := fun z hz => by
    have := hres z hz; omega
  obtain ⟨size, hsize, hU'E, hclosed, hSob, hmom⟩ := hbox hCG ω hP k x₀ hres' hreach
  set B := enlSquare k x₀ with hB
  set U' := partitionBoxCluster ω B with hU'
  have hBr := partitionBoxResolved_enlSquare hP hres'
  intro C hC hcl u hu
  -- vertices of `C ∩ □` outside `U'` carry no energy
  have hZ : ∀ z ∈ C, z ∈ cube k x₀ → z ∉ U' → clusterEnergy ω C u z = 0 := by
    intro z hzC hzc hzU
    set D := C.filter (fun a => (openIn ω ↑C).Reachable z a) with hD
    have hzD : z ∈ D := Finset.mem_filter.2 ⟨hzC, SimpleGraph.Reachable.refl _⟩
    have hDC : D ⊆ C := Finset.filter_subset _ _
    have hDcl : ∀ a ∈ D, ∀ w, (openGraph ω).Adj a w → w ∈ D := by
      intro a ha w hadj
      obtain ⟨haC, hza⟩ := Finset.mem_filter.1 ha
      by_cases hw : w ∈ enl 1 k x₀
      · have hwC := hcl a haC w hadj hw
        exact Finset.mem_filter.2 ⟨hwC, hza.trans (SimpleGraph.Adj.reachable
          (G := openIn ω ↑C) ⟨hadj, haC, hwC⟩)⟩
      · exfalso
        have hza' : (openIn ω ↑(enl 1 k x₀)).Reachable z a :=
          reachable_openIn_mono (fun b hb => hC hb) hza
        exact hzU (mem_partitionBoxCluster_of_exit hd0 hP hzc
          (hres z (cube_subset_enl 1 k x₀ hzc)) hza' hadj hw)
    have hharm : ∀ a ∈ D, envLaplacian b u a = 0 := fun a ha =>
      hu a (hDC ha) fun w hw => hDC (hDcl a ha w hw)
    have h0 := clusterGradSq_eq_zero_of_closed_env b hd0 D hDcl u hharm hzD
    unfold clusterEnergy
    rw [if_pos hzC, ← h0]
    unfold clusterGradSq
    congr 2
    refine Finset.filter_congr fun w hw => ?_
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
    exact ⟨fun _ => hDcl z hzD w hadj, fun hwD => hDC hwD⟩
  have hlam0 : (0 : ℝ) < lam := lam.2.1
  have hA0 : 0 ≤ rhConstEnv lam d CS CG := by unfold rhConstEnv; positivity
  have hRHS0 : 0 ≤ rhConstEnv lam d CS CG * avg (enl 1 k x₀) (fun z =>
      clusterEnergy ω C u z ^ ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d) :=
    mul_nonneg hA0 (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun z _ =>
      Real.rpow_nonneg (clusterEnergy_nonneg _ _ _ z) _) (Nat.cast_nonneg _)) _)
  by_cases hmeet : ∃ a ∈ C, a ∈ U'
  · obtain ⟨a, haC, haU⟩ := hmeet
    -- `U' ⊆ C`
    have hU'C : U' ⊆ C := by
      intro b hb
      have ha' := mem_partitionBoxCluster.1 haU
      have hb' := mem_partitionBoxCluster.1 hb
      have hab : (openIn ω ↑B.vertices).Reachable a b :=
        ha'.2.trans ((reachable_partitionAnchor_of_boxResolved hd0 hP hBr ha'.1 hb'.1).trans
          hb'.2.symm)
      exact mem_of_reachable_openIn_of_closed (S := ↑B.vertices) (fun z hz w hadj hw => hcl z hz w
        hadj (mem_enlSquare_vertices.1 hw)) hab haC
    have hrh := reverse_holder_clusterEnergy_env b hd0 U' u k x₀
      (fun z hz _ hall => hu z (hU'C hz) fun w hw => hU'C (hall w hw)) U' hU'E subset_rfl hclosed
      (fun z hz _ => hz) size hsize hCS hCG hSob hmom
    have hnum : avg (cube k x₀) (clusterEnergy ω C u) ≤ avg (cube k x₀) (clusterEnergy ω U' u) := by
      unfold avg
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz => ?_) (Nat.cast_nonneg _)
      by_cases hzU : z ∈ U'
      · apply le_of_eq
        unfold clusterEnergy
        rw [if_pos (hU'C hzU), if_pos hzU]
        unfold clusterGradSq
        congr 2
        refine Finset.filter_congr fun w hw => ?_
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hw
        have hwE : w ∈ enl 1 k x₀ := mem_enl_of_near_cube hz fun i => by
          rw [abs_sub_comm]; exact abs_sub_le_one_of_openGraph_adj hadj i
        exact ⟨fun _ => hclosed z hzU w hadj hwE, fun hwU => hU'C hwU⟩
      · by_cases hzC : z ∈ C
        · rw [hZ z hzC hz hzU]
          exact clusterEnergy_nonneg _ _ _ z
        · unfold clusterEnergy
          rw [if_neg hzC]
          exact clusterEnergy_nonneg _ _ _ z
    have hden : avg (enl 1 k x₀) (fun z => clusterEnergy ω U' u z ^ ((d : ℝ) / (d + 1))) ≤
        avg (enl 1 k x₀) (fun z => clusterEnergy ω C u z ^ ((d : ℝ) / (d + 1))) := by
      unfold avg
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => ?_) (Nat.cast_nonneg _)
      refine Real.rpow_le_rpow (clusterEnergy_nonneg _ _ _ z) ?_ (by positivity)
      unfold clusterEnergy
      by_cases hzU : z ∈ U'
      · rw [if_pos hzU, if_pos (hU'C hzU)]
        exact clusterGradSq_le_of_subset ω hU'C u z
      · rw [if_neg hzU]
        split_ifs
        · exact clusterGradSq_nonneg _ _ _ _
        · exact le_rfl
    refine hnum.trans (hrh.trans ?_)
    change rhConstEnv lam d CS CG * _ ≤ _
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg
      fun z _ => Real.rpow_nonneg (clusterEnergy_nonneg _ _ _ z) _) (Nat.cast_nonneg _)) hden
      (by positivity)) hA0
  · push Not at hmeet
    have h0 : avg (cube k x₀) (clusterEnergy ω C u) = 0 := by
      unfold avg
      rw [Finset.sum_eq_zero fun z hz => ?_, zero_div]
      by_cases hzC : z ∈ C
      · exact hZ z hzC hz (hmeet z hzC)
      · unfold clusterEnergy; rw [if_neg hzC]
    rw [h0]
    exact hRHS0

/-- **The reverse Hölder event holds on a cube with small partition cubes** (Lemma 3.6 of
Armstrong and Dario, deterministic part): `RHCubeLam` for the configuration, with the constant
`rhConst d CS CG / λ`. -/
theorem rhCubeLam_of_scales (hd : 2 ≤ d) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ {CG : ℝ}, 0 ≤ CG → ∀ (ω : Configuration d), PartitionEvent ω →
      ∀ (k : ℕ) (x₀ : Vertex d), (∀ z ∈ enl 1 k x₀, (partitionCube ω z).scale + 2 ≤ k) →
      ∑ z ∈ enl 1 k x₀, partitionReach ω z ^ (2 * d * (d + 2)) ≤
        ENNReal.ofReal CG * 3 ^ ((k + 1) * d) →
      RHCubeLam lam (rhConst d CS CG / lam) ω k x₀ := by
  obtain ⟨CS, hCS, h⟩ := rhCubeEnv_of_scales (lam := lam) hd
  refine ⟨CS, hCS, fun {CG} hCG ω hP k x₀ hres hreach b hb => ?_⟩
  subst hb
  rw [← rhConstEnv_eq]
  exact h hCG b hP k x₀ hres hreach

end Scales

end Rigidity.Conductance
