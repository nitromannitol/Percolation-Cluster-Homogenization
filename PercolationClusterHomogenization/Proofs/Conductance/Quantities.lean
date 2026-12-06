import PercolationClusterHomogenization.Proofs.Conductance.Form
import PercolationClusterHomogenization.Proofs.Cluster.GeneralMuClosureOptimizer

/-!
# The subadditive quantities `μ` and `ν` of Definition 4.1 with conductances

For an environment `a` with conductances in `{0} ∪ [λ, 1]` and a finite set `U` of vertices:
the closure `cl_𝒫(U)` (`envClosure`), the cluster `C_*(U)` (`envCluster`), the space
`A_*(U)` of functions on `C_*(U)` with `−∇·a∇u = 0` at the points of `C_*(U) \ ∂cl_𝒫(U)`
(`envHarmonic`), and the quantities `μ(U, q)` and `ν(U, p)` of Armstrong and Dario, Definition 4.1
(AD18.tex:1721–1752), with the partition `𝒫` of the occupied edges. These are the source's objects
on the partition event and for `U` whose clusters `C_*(𝒫(z))`, `z ∈ U`, are joined in `cl_𝒫(U)`
(in particular a lattice-connected `U`); there `envCluster` is the source's `C_*(U)`
(`envCluster_isSourceCluster`, `eq_envCluster_of_isSourceCluster`). On the partition event the
infimum defining `μ` is attained for every finite `U`, since the anchors at the two ends of a
lattice edge of `cl_𝒫(U)` are joined inside the union of their partition cubes (Corollary 2.10);
the supremum defining `ν` is attained for every environment and every finite `U` (`isLeast_envMu`,
`isGreatest_envNu`). Then `μ ≤ 0 ≤ ν` and `ν(U, p) ≤ d (Σ_i |p_i|)²`.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- AD18.tex:273: the lattice boundary `∂V = V \ int(V)`, `int(V) = {x ∈ V : y ∼ x ⇒ y ∈ V}`. -/
def latticeBoundary (V : Finset (Vertex d)) : Set (Vertex d) :=
  {x | x ∈ V ∧ ¬ ∀ y : Vertex d, (nearestNeighborGraph d).Adj x y → y ∈ V}

/-- AD18.tex:1136–1139: the closure `cl_𝒫(U) = ⋃_{z ∈ U} 𝒫(z)` (`partitionClosure`). It is the
source's closure on the partition event `PartitionEvent (openEdges a)`, where the partition `𝒫`
exists (AD18.tex:1075–1082); off that event the value is the library's convention
(`partitionCube ω x = ⟨0, x⟩`), without source meaning. It is a total extension; for a resolved
cube it is the cube (`partitionClosure_toIntegerCube_vertices_eq`). -/
noncomputable abbrev envClosure (a : Environment d lam) (U : Finset (Vertex d)) :
    Finset (Vertex d) :=
  partitionClosure (openEdges a) U

/-- AD18.tex:1140: the cluster `C_*(U)`, as the finite set of the points of `cl_𝒫(U)` joined
inside `cl_𝒫(U)` by occupied edges to the anchor of the partition cube of a point of `U`
(`partitionClosureClusterVertices`). Source domain: the partition event and `U` nonempty with the
clusters `C_*(𝒫(z))`, `z ∈ U`, joined in `cl_𝒫(U)`, in particular `U` lattice-connected; there it
is the source's `C_*(U)` (`envCluster_isSourceCluster`, `eq_envCluster_of_isSourceCluster`).
Elsewhere (several clusters, or no partition) the value is a library convention without source
meaning, so it is a total extension. For a resolved cube it is the crossing cluster of the cube
(`envCluster_eq_crossingClusterVertices`), nonempty and connected
(`envCluster_unique_of_resolved`). -/
noncomputable abbrev envCluster (a : Environment d lam) (U : Finset (Vertex d)) :
    Finset (Vertex d) :=
  partitionClosureClusterVertices (openEdges a) U

/-- AD18.tex:1140: the characterization of `C_*(U)`: a set of vertices of `cl_𝒫(U)` any two of
which are joined by occupied edges inside it, containing the crossing cluster of the partition cube
of each point of `U`, and maximal: an occupied edge of `cl_𝒫(U)` leaving it does not exist. -/
def IsSourceCluster (ω : Configuration d) (U : Finset (Vertex d)) (C : Set (Vertex d)) : Prop :=
  C ⊆ ↑(partitionClosure ω U) ∧
    (∀ x ∈ C, ∀ y ∈ C, (openIn ω C).Reachable x y) ∧
    (∀ z ∈ U, (partitionCube ω z).crossingCluster ω ⊆ C) ∧
    (∀ x ∈ C, ∀ y, (openIn ω ↑(partitionClosure ω U)).Adj x y → y ∈ C)

/-- An open path inside `S` is a path of the open graph inside `S`. -/
theorem reachable_openIn_of_joinedWithin {ω : Configuration d} {S : Set (Vertex d)}
    {x y : Vertex d} (h : JoinedWithin ω S x y) : (openIn ω S).Reachable x y := by
  obtain ⟨W, hW⟩ := h
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv W ih =>
    have hu : u ∈ S := hW u (SimpleGraph.Walk.start_mem_support _)
    have hv : v ∈ S := hW v (by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ W.start_mem_support)
    exact (SimpleGraph.Adj.reachable (G := openIn ω S) ⟨huv, hu, hv⟩).trans
      (ih fun z hz => hW z (List.mem_cons_of_mem _ hz))

/-- On the partition event the cluster of `U` is a source cluster. -/
theorem envCluster_isSourceCluster (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : Finset (Vertex d)}
    (hU : LatticeConnected (↑U : Set (Vertex d))) :
    IsSourceCluster (openEdges a) U ↑(envCluster a U) := by
  classical
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun z hz y hy => ?_, fun x hx y hxy => ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
  · exact reachable_openIn_of_joinedWithin
      (joinedWithin_partitionClosureClusterVertices hd hP hU (Finset.mem_coe.1 hx)
        (Finset.mem_coe.1 hy))
  · have hset := crossingCluster_partitionCube_subset_setCluster hd hP hz hy
    have hcl : y ∈ partitionClosure (openEdges a) U :=
      Finset.mem_coe.1 (partitionCube_subset_partitionClosure hz
        (TriadicCube.crossingCluster_subset _ _ hy))
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hcl, hset⟩)
  · have hx' := (mem_partitionClosureClusterVertices hP).1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 ((mem_partitionClosureClusterVertices hP).2
      (mem_setCluster_of_adj hx' hxy))

/-- On the partition event a source cluster of `U` is the cluster of `U`. -/
theorem eq_envCluster_of_isSourceCluster {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) {U : Finset (Vertex d)} {C : Set (Vertex d)}
    (hC : IsSourceCluster (openEdges a) U C) : C = ↑(envCluster a U) := by
  classical
  obtain ⟨hsub, hjoin, hcross, hclosed⟩ := hC
  have hreach : ∀ {x y : Vertex d},
      (openIn (openEdges a) ↑(partitionClosure (openEdges a) U)).Reachable x y → x ∈ C →
        y ∈ C := by
    intro x y hr hx
    obtain ⟨W⟩ := hr
    induction W with
    | nil => exact hx
    | @cons u v w huv W ih => exact ih (hclosed u hx v huv)
  ext x
  constructor
  · intro hx
    have hxcl := hsub hx
    obtain ⟨z, hz, -⟩ := mem_partitionClosure.1 (Finset.mem_coe.1 hxcl)
    have ha : partitionAnchor (openEdges a) z ∈ C :=
      hcross z hz (partitionAnchor_mem_crossingCluster hP z)
    have hr := reachable_openIn_mono hsub (hjoin _ ha x hx)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hxcl, ⟨z, hz, hr⟩⟩)
  · intro hx
    obtain ⟨-, z, hz, hr⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact hreach hr (hcross z hz (partitionAnchor_mem_crossingCluster hP z))

/-- AD18.tex:1721–1724: `A_*(U) = {u : C_*(U) → ℝ : −∇·a∇u(x) = 0 for x ∈ C_*(U) \ ∂cl_𝒫(U)}`,
on the source domain of `envCluster` (elsewhere a library convention without source meaning, so
a total extension, with the trivial function space on an empty carrier). For a resolved cube
its carrier is the crossing cluster of the cube (`envCluster_eq_crossingClusterVertices`,
`envCluster_unique_of_resolved`). -/
noncomputable def envHarmonic (a : Environment d lam) (U : Finset (Vertex d)) :
    Submodule ℝ (FiniteClusterFun (envCluster a U)) :=
  ⨅ (x : ↥(envCluster a U)) (_ : x.1 ∉ latticeBoundary (envClosure a U)),
    LinearMap.ker (envOperatorAt a (envCluster a U) x)

/-- The objective of `μ(U, q)` at `u ∈ A_*(U)`. -/
noncomputable def envMuObjective (a : Environment d lam) (U : Finset (Vertex d)) (q : Fin d → ℝ)
    (u : envHarmonic a U) : ℝ :=
  (envForm a (envCluster a U) u u / 2 - partitionClosureMuPairing (openEdges a) U q u) /
    ((envClosure a U).card : ℝ)

/-- The objective of `ν(U, p)` at `v ∈ A_*(U)`. -/
noncomputable def envNuObjective (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ)
    (v : envHarmonic a U) : ℝ :=
  (-(envForm a (envCluster a U) v v / 2) + envFlux a (envCluster a U) p v) /
    ((envClosure a U).card : ℝ)

/-- AD18.tex:1733–1742, Definition 4.1:
`μ(U, q) = inf_{u ∈ A_*(U)} |cl_𝒫(U)|⁻¹ (½ ⟨∇u, a∇u⟩_{C_*(U)} − ⟨q, ∇[u]_𝒫⟩_{cl_𝒫(U)})`.
The coarse pairing is the unweighted `partitionClosureMuPairing`:
`Σ_{x ∈ cl_𝒫(U)} Σ_i 1{x + e_i ∈ cl_𝒫(U)} q_i ([u]_𝒫(x + e_i) − [u]_𝒫(x))`, each lattice edge of
`cl_𝒫(U)` counted once, with `[u]_𝒫(x) = u(z̄(𝒫(x)))` and `z̄` the `ℓ∞` anchor of Definition 3.1
(AD18.tex:1143–1147). Source domain: that of `envCluster` (the partition event and `U` nonempty
with the clusters `C_*(𝒫(z))`, `z ∈ U`, joined in `cl_𝒫(U)`, in particular `U` lattice-connected);
elsewhere the value is a library convention without source meaning. On the partition event the
infimum is attained for every finite `U` (`isLeast_envMu`); `U = ∅` gives `0` (division by
`|cl_𝒫(U)| = 0`). -/
noncomputable def envMu (a : Environment d lam) (U : Finset (Vertex d)) (q : Fin d → ℝ) : ℝ :=
  ⨅ u : envHarmonic a U, envMuObjective a U q u

/-- AD18.tex:1743–1751, Definition 4.1:
`ν(U, p) = sup_{v ∈ A_*(U)} |cl_𝒫(U)|⁻¹ (−½ ⟨∇v, a∇v⟩_{C_*(U)} + ⟨p, a∇v⟩_{C_*(U)})`. Source
domain: that of `envCluster`; elsewhere the value is a library convention without source meaning,
so `envNu` is a total extension (it is `0` on an empty carrier). On the partition event and for
a resolved cube it is the cube formula (`envNu_eq_envCubeNu`), on the carriers of
`envCluster_unique_of_resolved`. The supremum is attained for every environment and every finite
`U` (`isGreatest_envNu`). -/
noncomputable def envNu (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) : ℝ :=
  ⨆ v : envHarmonic a U, envNuObjective a U p v

/-- A function of zero energy is constant across the occupied edges of `S`. -/
theorem eq_of_envForm_self_eq_zero {a : Environment d lam} {S : Finset (Vertex d)}
    {u : FiniteClusterFun S} (hu : envForm a S u u = 0) {x y : ↥S}
    (hxy : (openGraph (openEdges a)).Adj x.1 y.1) : u x = u y := by
  rw [envForm_apply] at hu
  have hform : ∀ x y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) =
      edgeConductance a x.1 y.1 * (u x - u y) ^ 2 := fun x y => by ring
  have hterm : ∀ x y : ↥S, 0 ≤ (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) :=
    fun x y => by
      rw [hform]
      exact mul_nonneg (edgeConductance_mem_Icc a x.1 y.1).1 (sq_nonneg _)
  have hsum : ∑ x : ↥S, ∑ y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) = 0 := by
    linarith
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => hterm x y).1 hsum x (Finset.mem_univ x)
  have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hterm x y).1 hx y (Finset.mem_univ y)
  have hc : 0 < edgeConductance a x.1 y.1 :=
    lt_of_lt_of_le lam.2.1 (lam_le_edgeConductance a hxy)
  rw [hform] at hxy0
  have hsq : (u x - u y) ^ 2 = 0 := (mul_eq_zero.1 hxy0).resolve_left hc.ne'
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
  linarith

/-- The flux pairing vanishes at zero energy. -/
theorem envFlux_eq_zero_of_envForm {a : Environment d lam} {S : Finset (Vertex d)}
    (p : Fin d → ℝ) {u : FiniteClusterFun S} (hu : envForm a S u u = 0) :
    envFlux a S p u = 0 := by
  rw [envForm_apply] at hu
  rw [envFlux_apply]
  have hform : ∀ x y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) =
      edgeConductance a x.1 y.1 * (u x - u y) ^ 2 := fun x y => by ring
  have hterm : ∀ x y : ↥S, 0 ≤ (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) :=
    fun x y => by
      rw [hform]
      exact mul_nonneg (edgeConductance_mem_Icc a x.1 y.1).1 (sq_nonneg _)
  have hsum : ∑ x : ↥S, ∑ y : ↥S, (u x - u y) * edgeConductance a x.1 y.1 * (u x - u y) = 0 := by
    linarith
  have hzero : ∀ x y : ↥S, edgeConductance a x.1 y.1 * (u x - u y) = 0 := by
    intro x y
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hterm x y).1 hsum x (Finset.mem_univ x)
    have hxy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hterm x y).1 hx y
      (Finset.mem_univ y)
    rw [hform] at hxy0
    rcases mul_eq_zero.1 hxy0 with h | h
    · rw [h, zero_mul]
    · rw [pow_eq_zero_iff (by norm_num) |>.1 h, mul_zero]
  have hs : ∑ x : ↥S, ∑ y : ↥S,
      (∑ i, p i * ((x.1 i : ℝ) - y.1 i)) * edgeConductance a x.1 y.1 * (u x - u y) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
      rw [mul_assoc, hzero x y, mul_zero]
  rw [hs, mul_zero]

/-- A linear functional vanishing at zero energy has a minimizer of `B u u / 2 − ℓ u` over any
subspace, solving the first-variation equation. -/
theorem exists_envForm_minimizer (a : Environment d lam) {S : Finset (Vertex d)}
    (A : Submodule ℝ (FiniteClusterFun S)) (ℓ : Module.Dual ℝ (FiniteClusterFun S))
    (hℓ : ∀ u, envForm a S u u = 0 → ℓ u = 0) :
    ∃ u ∈ A, ∀ w ∈ A, envForm a S w u = ℓ w ∧
      envForm a S u u / 2 - ℓ u ≤ envForm a S w w / 2 - ℓ w := by
  let B := (envForm a S).compl₁₂ A.subtype A.subtype
  obtain ⟨u, hu⟩ := LinearMap.BilinForm.exists_apply_eq_of_symm B
    (fun u w => envForm_symm a S (u : FiniteClusterFun S) w)
    (ℓ.comp A.subtype) (fun u huu => hℓ u (huu u))
  refine ⟨u, u.2, fun w hw => ⟨hu ⟨w, hw⟩, ?_⟩⟩
  exact LinearMap.BilinForm.quadratic_le_of_apply_eq B
    (fun u w => envForm_symm a S (u : FiniteClusterFun S) w)
    (fun v : A => envForm_self_nonneg a S (v : FiniteClusterFun S))
    (ℓ.comp A.subtype) hu ⟨w, hw⟩

/-- On the partition event, the partition cube of a point of the closure lies in the closure. -/
theorem partitionCube_subset_partitionClosure_of_mem {ω : Configuration d}
    (hP : PartitionEvent ω) {U : Finset (Vertex d)} {x : Vertex d}
    (hx : x ∈ partitionClosure ω U) :
    (partitionCube ω x).vertices ⊆ ↑(partitionClosure ω U) := by
  obtain ⟨z, hz, hxz⟩ := mem_partitionClosure.1 hx
  rw [partitionCube_eq_of_mem hP hxz]
  exact partitionCube_subset_partitionClosure hz

/-- On the partition event, a function of zero energy on `C_*(U)` has zero coarse pairing: the
anchors at the two ends of a lattice edge of `cl_𝒫(U)` are joined inside the union of their
partition cubes (Corollary 2.10), hence inside `C_*(U)`. -/
theorem partitionClosureMuPairing_eq_zero_of_envForm (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ)
    {u : FiniteClusterFun (envCluster a U)} (hu : envForm a (envCluster a U) u u = 0) :
    partitionClosureMuPairing (openEdges a) U q u = 0 := by
  classical
  have hconst : ∀ x ∈ partitionClosure (openEdges a) U, ∀ i : Fin d,
      x + unit i ∈ partitionClosure (openEdges a) U →
      partitionClosureCoarsen (openEdges a) U u (x + unit i) =
        partitionClosureCoarsen (openEdges a) U u x := by
    intro x hx i hxi
    have hadj : (nearestNeighborGraph d).Adj x (x + unit i) := ⟨i, Or.inl rfl⟩
    have hr := reachable_partitionAnchor_of_adj hd hP hadj
    have hsub : (partitionCube (openEdges a) x).vertices ∪
        (partitionCube (openEdges a) (x + unit i)).vertices ⊆
        ↑(partitionClosure (openEdges a) U) ∩ Set.univ := by
      rintro z (hz | hz)
      · exact ⟨partitionCube_subset_partitionClosure_of_mem hP hx hz, Set.mem_univ _⟩
      · exact ⟨partitionCube_subset_partitionClosure_of_mem hP hxi hz, Set.mem_univ _⟩
    have hax : partitionAnchor (openEdges a) x ∈ envCluster a U :=
      partitionAnchor_mem_partitionClosureClusterVertices hP hx
    have hr' := reachable_partitionClosureClusterVertices hP hax (reachable_openIn_mono hsub hr)
    rw [Set.inter_univ] at hr'
    have hj := joinedWithin_of_reachable_openIn hr' (Finset.mem_coe.2 hax)
    have h := eq_of_joinedWithin_of_adj_eq (f := fun z => finiteClusterEval (envCluster a U) z u)
      (fun b hb c hc hbc => by
        have hb' : b ∈ envCluster a U := Finset.mem_coe.1 hb
        have hc' : c ∈ envCluster a U := Finset.mem_coe.1 hc
        show finiteClusterEval (envCluster a U) b u = finiteClusterEval (envCluster a U) c u
        rw [finiteClusterEval_apply_of_mem u hb', finiteClusterEval_apply_of_mem u hc']
        exact eq_of_envForm_self_eq_zero hu (x := ⟨b, hb'⟩) (y := ⟨c, hc'⟩) hbc) hj
    exact h.symm
  rw [partitionClosureMuPairing_apply, latticeEdgePairing]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hxi
  · rw [hconst x hx i hxi, sub_self, mul_zero]
  · rfl

/-- The minimizer of `μ(U, q)` on the partition event, with its first variation. -/
theorem exists_envMu_min (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ) :
    ∃ u : envHarmonic a U,
      (∀ w : envHarmonic a U,
        envForm a (envCluster a U) w u = partitionClosureMuPairing (openEdges a) U q w) ∧
      ∀ w : envHarmonic a U, envMuObjective a U q u ≤ envMuObjective a U q w := by
  obtain ⟨u, hu, hmin⟩ := exists_envForm_minimizer a (envHarmonic a U)
    (partitionClosureMuPairing (openEdges a) U q)
    (fun v hv => partitionClosureMuPairing_eq_zero_of_envForm hd hP U q hv)
  exact ⟨⟨u, hu⟩, fun w => (hmin w.1 w.2).1,
    fun w => div_le_div_of_nonneg_right (hmin w.1 w.2).2 (Nat.cast_nonneg _)⟩

/-- The maximizer of `ν(U, p)`, with its first variation. -/
theorem exists_envNu_max (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    ∃ v : envHarmonic a U,
      (∀ w : envHarmonic a U, envForm a (envCluster a U) w v = envFlux a (envCluster a U) p w) ∧
      ∀ w : envHarmonic a U, envNuObjective a U p w ≤ envNuObjective a U p v := by
  obtain ⟨v, hv, hmin⟩ := exists_envForm_minimizer a (envHarmonic a U)
    (envFlux a (envCluster a U) p) (fun w hw => envFlux_eq_zero_of_envForm p hw)
  refine ⟨⟨v, hv⟩, fun w => (hmin w.1 w.2).1, fun w => ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [(hmin w.1 w.2).2]

/-- On the partition event `μ` is the least value of its objective. -/
theorem isLeast_envMu (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ) :
    IsLeast (Set.range (envMuObjective a U q)) (envMu a U q) := by
  obtain ⟨u, -, hle⟩ := exists_envMu_min hd hP U q
  have heq : envMu a U q = envMuObjective a U q u :=
    le_antisymm (ciInf_le ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩ u) (le_ciInf hle)
  rw [heq]
  exact ⟨⟨u, rfl⟩, by rintro _ ⟨w, rfl⟩; exact hle w⟩

/-- `ν` is the greatest value of its objective. -/
theorem isGreatest_envNu (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    IsGreatest (Set.range (envNuObjective a U p)) (envNu a U p) := by
  obtain ⟨v, -, hle⟩ := exists_envNu_max a U p
  have heq : envNu a U p = envNuObjective a U p v :=
    le_antisymm (ciSup_le hle) (le_ciSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩ v)
  rw [heq]
  exact ⟨⟨v, rfl⟩, by rintro _ ⟨w, rfl⟩; exact hle w⟩

/-- On the partition event the infimum defining `μ` is attained by a harmonic function. -/
theorem exists_envMu_minimizer (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ) :
    ∃ u : envHarmonic a U,
      (∀ w : envHarmonic a U,
        envForm a (envCluster a U) w u = partitionClosureMuPairing (openEdges a) U q w) ∧
      envMu a U q = envMuObjective a U q u := by
  obtain ⟨u, hvar, hle⟩ := exists_envMu_min hd hP U q
  exact ⟨u, hvar,
    le_antisymm (ciInf_le ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩ u) (le_ciInf hle)⟩

/-- The supremum defining `ν` is attained by a harmonic function. -/
theorem exists_envNu_maximizer (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    ∃ v : envHarmonic a U,
      (∀ w : envHarmonic a U, envForm a (envCluster a U) w v = envFlux a (envCluster a U) p w) ∧
      envNu a U p = envNuObjective a U p v := by
  obtain ⟨v, hvar, hle⟩ := exists_envNu_max a U p
  exact ⟨v, hvar,
    le_antisymm (ciSup_le hle) (le_ciSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩ v)⟩

/-- On the partition event `μ` is nonpositive. -/
theorem envMu_nonpos (hd : 0 < d) {a : Environment d lam}
    (hP : PartitionEvent (openEdges a)) (U : Finset (Vertex d)) (q : Fin d → ℝ) :
    envMu a U q ≤ 0 := by
  have h := (isLeast_envMu hd hP U q).2 ⟨0, rfl⟩
  simpa [envMuObjective] using h

/-- `ν` is nonnegative. -/
theorem envNu_nonneg (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    0 ≤ envNu a U p := by
  have h := (isGreatest_envNu a U p).2 ⟨0, rfl⟩
  simpa [envNuObjective] using h

open scoped Classical in
/-- A vertex has at most `2d` lattice neighbours in a finite set. -/
theorem card_filter_lattice_adj_le {S : Finset (Vertex d)} (x : Vertex d) :
    (Finset.univ.filter fun y : ↥S => (nearestNeighborGraph d).Adj x y.1).card ≤ 2 * d := by
  classical
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  refine (Finset.card_le_card (t := (nearestNeighborGraph d).neighborFinset x) ?_).trans
    (le_of_eq ?_)
  · intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.1 hy).2
  · rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact LatticeProb.Graph.Zd.degree_eq x

/-- Young's inequality on each edge: `−½ ⟨∇v, a∇v⟩_S + ⟨p, a∇v⟩_S ≤ |S| · 2d · (Σ_i |p_i|)² / 4`. -/
theorem neg_envForm_add_envFlux_le (a : Environment d lam) (S : Finset (Vertex d))
    (p : Fin d → ℝ) (v : FiniteClusterFun S) :
    -(envForm a S v v / 2) + envFlux a S p v ≤
      (S.card : ℝ) * (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := by
  classical
  set P := ∑ i, |p i| with hPdef
  have hpoint : ∀ x y : ↥S,
      -((v x - v y) * edgeConductance a x.1 y.1 * (v x - v y) / 4) +
        (∑ i, p i * ((x.1 i : ℝ) - y.1 i)) * edgeConductance a x.1 y.1 * (v x - v y) / 2 ≤
      if (nearestNeighborGraph d).Adj x.1 y.1 then P ^ 2 / 4 else 0 := by
    intro x y
    split_ifs with hxy
    · set k := ∑ i, p i * ((x.1 i : ℝ) - y.1 i) with hk
      have hc := edgeConductance_mem_Icc a x.1 y.1
      have hkP : |k| ≤ P := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h := abs_sub_le_one_of_adj_lattice hxy i
        have h' : |((x.1 i : ℝ) - y.1 i)| ≤ 1 := by exact_mod_cast h
        rw [abs_mul]
        calc |p i| * |((x.1 i : ℝ) - y.1 i)| ≤ |p i| * 1 := by gcongr
          _ = |p i| := mul_one _
      have hk2 : k ^ 2 ≤ P ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hkP 2
      nlinarith [mul_nonneg hc.1 (sq_nonneg (v x - v y - k)),
        mul_nonneg (sub_nonneg.2 hc.2) (sq_nonneg k)]
    · rw [edgeConductance_eq_zero_of_not_adj a hxy]
      simp
  have hsplit : ∑ x : ↥S, ∑ y : ↥S,
      (-((v x - v y) * edgeConductance a x.1 y.1 * (v x - v y) / 4) +
        (∑ i, p i * ((x.1 i : ℝ) - y.1 i)) * edgeConductance a x.1 y.1 * (v x - v y) / 2) =
      -((∑ x : ↥S, ∑ y : ↥S, (v x - v y) * edgeConductance a x.1 y.1 * (v x - v y)) / 4) +
        (∑ x : ↥S, ∑ y : ↥S,
          (∑ i, p i * ((x.1 i : ℝ) - y.1 i)) * edgeConductance a x.1 y.1 * (v x - v y)) / 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_div]
  have hrow : ∀ x : ↥S, ∑ y : ↥S,
      (if (nearestNeighborGraph d).Adj x.1 y.1 then P ^ 2 / 4 else 0) ≤ 2 * d * (P ^ 2 / 4) := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast card_filter_lattice_adj_le (S := S) x.1
  have hcount : ∑ x : ↥S, ∑ y : ↥S,
      (if (nearestNeighborGraph d).Adj x.1 y.1 then P ^ 2 / 4 else 0) ≤
      (S.card : ℝ) * (2 * d * (P ^ 2 / 4)) := by
    calc _ ≤ ∑ _x : ↥S, 2 * d * (P ^ 2 / 4) := Finset.sum_le_sum fun x _ => hrow x
      _ = (S.card : ℝ) * (2 * d * (P ^ 2 / 4)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [envForm_apply, envFlux_apply]
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpoint x y
  linarith

/-- `ν(U, p) ≤ d |p|₁²`. -/
theorem envNu_le (a : Environment d lam) (U : Finset (Vertex d)) (p : Fin d → ℝ) :
    envNu a U p ≤ d * (∑ i, |p i|) ^ 2 := by
  classical
  obtain ⟨⟨w, hw⟩, -, hν⟩ := exists_envNu_maximizer a U p
  rw [hν]
  have hnum := neg_envForm_add_envFlux_le a (envCluster a U) p w
  have hsub : envCluster a U ⊆ envClosure a U := fun x hx => (Finset.mem_filter.1 hx).1
  have hScl : ((envCluster a U).card : ℝ) ≤ ((envClosure a U).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hP : 0 ≤ (∑ i, |p i|) ^ 2 := sq_nonneg _
  show (-(envForm a (envCluster a U) w w / 2) + envFlux a (envCluster a U) p w) /
      ((envClosure a U).card : ℝ) ≤ d * (∑ i, |p i|) ^ 2
  rcases (Nat.cast_nonneg (α := ℝ) (envClosure a U).card).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    positivity
  · rw [div_le_iff₀ hpos]
    calc -(envForm a (envCluster a U) w w / 2) + envFlux a (envCluster a U) p w
        ≤ ((envCluster a U).card : ℝ) * (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := hnum
      _ ≤ ((envClosure a U).card : ℝ) * (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := by gcongr
      _ ≤ d * (∑ i, |p i|) ^ 2 * ((envClosure a U).card : ℝ) := by
        have : 0 ≤ (d : ℝ) * (∑ i, |p i|) ^ 2 * ((envClosure a U).card : ℝ) := by positivity
        nlinarith

end Rigidity.Conductance
