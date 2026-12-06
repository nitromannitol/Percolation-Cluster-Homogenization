import PercolationClusterHomogenization.Proofs.Cluster.GeneralSwitchLocLocal
import PercolationClusterHomogenization.Proofs.Conductance.CubeMuLoc
import PercolationClusterHomogenization.Proofs.Conductance.FieldPairingLocalEnv

/-!
# The localized pairing of display (5.31) with conductances

The weighted version of `Proofs/Cluster/GeneralSwitchLocLocal.lean` (the part used by Lemma 5.7).
The event `CubeCapGood k V`, the interior `switchInterior k V`, the locality of the partition
anchors on it (`partitionAnchor_eq_of_cubeCapGood`) and the restricted field `cubeRestrictField`
concern the occupied edges only and are reused for `openEdges a`.

* `μ_{g,p}(U)` with conductances is determined by the conductances of the bonds inside `U` and the
  anchors of the partition cubes of the vertices of a set `D` carrying the field
  (`envCubeMuGen_eq_of_bond_eq_of_anchor_eq_on`).
* The localized pairing `envSwitchLocValue` is the polarization combination of the unit file with
  `envCubeMuGen`; it is the same for two environments of the event `CubeCapGood k V` with the same
  conductances inside `V` (`envSwitchLocValue_eq_of_cubeCapGood`), and it is measurable.
* The local version `envSwitchLoc` evaluates the value at the extension of the environment by a
  fixed environment realising the open edges inside `V` (`envCapExtend`, as `envLocalExtend`), which
  has the event `CubeCapGood k V` whenever one environment with the same open edges does. It is
  measurable, clamped to `[-M, M]`, equal to the clamped value on the event
  (`envSwitchLoc_eq_of_cubeCapGood`), measurable for the conductances of the bonds inside `V`
  (`measurable_envSwitchLoc_envLocalBondSigma`), hence independent on disjoint cubes
  (`indepFun_envSwitchLoc`).

There are no constant changes in this file.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- Two environments with the same conductances on the bonds inside `V` have the same
adjacencies of the open graph between vertices of `V`. -/
theorem adj_iff_of_bond_eq_inside {a a' : Environment d lam} {V : TriadicCube d}
    (h : ∀ e ∈ localBonds V.vertices, a e = a' e) :
    ∀ x ∈ V.vertices, ∀ y ∈ V.vertices,
      ((openGraph (openEdges a')).Adj x y ↔ (openGraph (openEdges a)).Adj x y) :=
  openGraph_adj_iff_of_localBonds fun e he => by
    unfold openEdges
    rw [h e he]

/-- **Locality of `μ_{g,p}` for a field supported in `D`.** `μ_{g,p}(U)` is determined by the
conductances of the bonds inside `U` and the anchors of the partition cubes of the vertices of `D`,
when `g` vanishes off the edges inside `D`. -/
theorem envCubeMuGen_eq_of_bond_eq_of_anchor_eq_on {a a' : Environment d lam} {U : TriadicCube d}
    (h : ∀ e ∈ localBonds U.vertices, a e = a' e) {D : Finset (Vertex d)}
    (hanc : ∀ x ∈ D, partitionAnchor (openEdges a') x = partitionAnchor (openEdges a) x)
    (g : Vertex d → Fin d → ℝ) (hg : ∀ x i, ¬(x ∈ D ∧ x + unit i ∈ D) → g x i = 0)
    (p : Fin d → ℝ) :
    envCubeMuGen a' U g p = envCubeMuGen a U g p := by
  have hadj := adj_iff_of_bond_eq_inside h
  have hC : ∀ x, x ∈ crossingClusterVertices (openEdges a) U ↔
      x ∈ crossingClusterVertices (openEdges a') U := by
    intro x
    rw [mem_crossingClusterVertices, mem_crossingClusterVertices,
      TriadicCube.crossingCluster_eq_of_adj_iff fun x hx y hy => (hadj x hx y hy).symm]
  let e : ↥(crossingClusterVertices (openEdges a) U) ≃
      ↥(crossingClusterVertices (openEdges a') U) := Equiv.subtypeEquivRight hC
  have hext : ∀ (u : CubeFun (openEdges a) U) (y : Vertex d),
      cubeExtend (openEdges a') U (u ∘ e.symm) y = cubeExtend (openEdges a) U u y := by
    intro u y
    by_cases hy : y ∈ crossingClusterVertices (openEdges a) U
    · rw [cubeExtend_apply_of_mem _ ((hC y).1 hy), cubeExtend_apply_of_mem _ hy]
      rfl
    · have hy' : y ∉ crossingClusterVertices (openEdges a') U := fun h' => hy ((hC y).2 h')
      change (if h : y ∈ crossingClusterVertices (openEdges a') U then (u ∘ e.symm) ⟨y, h⟩
          else 0) = if h : y ∈ crossingClusterVertices (openEdges a) U then u ⟨y, h⟩ else 0
      rw [dif_neg hy', dif_neg hy]
  have hcond : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices,
      edgeConductance a x y = edgeConductance a' x y := by
    intro x hx y hy
    unfold edgeConductance
    by_cases hxy : (nearestNeighborGraph d).Adj x y
    · rw [dif_pos hxy, dif_pos hxy, h (bondOfAdjacent hxy)]
      intro z hz
      change z ∈ s(x, y) at hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact hx
      · exact hy
    · rw [dif_neg hxy, dif_neg hxy]
  refine envCubeMuGen_eq_of_equiv g p e (fun x y => ?_) (fun x y i => rfl) (fun x => Iff.rfl) rfl
    fun u => ?_
  · exact (hcond x.1 (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 x.2)) y.1
      (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 y.2))).symm
  · rw [cubeFieldPairing_apply, cubeFieldPairing_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · by_cases hD : x ∈ D ∧ x + unit i ∈ D
      · rw [hanc _ hD.2, hanc _ hD.1, hext, hext]
      · rw [hg x i hD, zero_mul, zero_mul]
    · rfl

/-- **The localized pairing** `|V|⁻¹ ℓ_{g|D}(u_loc)` with conductances, written through
polarization: minus the combination `μ_{g|D + q|D, 0} - μ_{g|D, 0} - μ_{q|D, 0}`. -/
noncomputable def envSwitchLocValue (k : ℕ) (V : TriadicCube d) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) (a : Environment d lam) : ℝ :=
  if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
    -(envCubeMuGen a V (cubeRestrictField (switchInterior k V) g +
          cubeRestrictField (switchInterior k V) (fun _ => q)) 0 -
        envCubeMuGen a V (cubeRestrictField (switchInterior k V) g) 0 -
        envCubeMuGen a V (cubeRestrictField (switchInterior k V) (fun _ => q)) 0)
  else 0

/-- **Locality of the localized pairing.** -/
theorem envSwitchLocValue_eq_of_cubeCapGood {k : ℕ} {V : TriadicCube d}
    {a a' : Environment d lam} (hω : CubeCapGood k V (openEdges a))
    (hω' : CubeCapGood k V (openEdges a')) (hk : k + 2 < V.scale)
    (h : ∀ e ∈ localBonds V.vertices, a e = a' e)
    (g : Vertex d → Fin d → ℝ) (q : Fin d → ℝ) :
    envSwitchLocValue k V g q a' = envSwitchLocValue k V g q a := by
  have hanc : ∀ x ∈ switchInterior k V,
      partitionAnchor (openEdges a') x = partitionAnchor (openEdges a) x :=
    fun x hx => partitionAnchor_eq_of_cubeCapGood hω hω' (adj_iff_of_bond_eq_inside h) hk hx
  have hsupp : ∀ f : Vertex d → Fin d → ℝ, ∀ x i,
      ¬(x ∈ switchInterior k V ∧ x + unit i ∈ switchInterior k V) →
        cubeRestrictField (switchInterior k V) f x i = 0 :=
    fun f x i h => cubeRestrictField_eq_zero f h
  have e := fun f hf => envCubeMuGen_eq_of_bond_eq_of_anchor_eq_on (U := V) h hanc f hf 0
  unfold envSwitchLocValue
  rw [if_pos ⟨hω'.1, hω'.resolved (by omega)⟩, if_pos ⟨hω.1, hω.resolved (by omega)⟩,
    e _ (hsupp _), e _ (hsupp _),
    e _ fun x i h => by rw [Pi.add_apply, Pi.add_apply, hsupp _ x i h, hsupp _ x i h, add_zero]]

/-- The localized pairing is a measurable function of the environment. -/
theorem measurable_envSwitchLocValue (k : ℕ) (V : TriadicCube d) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) : Measurable (envSwitchLocValue (lam := lam) k V g q) := by
  have hfun : envSwitchLocValue (lam := lam) k V g q = fun a =>
      -((if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          envCubeMuGen a V (cubeRestrictField (switchInterior k V) g +
            cubeRestrictField (switchInterior k V) (fun _ => q)) 0 else 0) -
        (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          envCubeMuGen a V (cubeRestrictField (switchInterior k V) g) 0 else 0) -
        (if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
          envCubeMuGen a V (cubeRestrictField (switchInterior k V) (fun _ => q)) 0 else 0)) := by
    funext a
    unfold envSwitchLocValue
    by_cases hω : PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V
    · simp only [if_pos hω]
    · simp only [if_neg hω]
      ring
  rw [hfun]
  exact (((measurable_envCubeMuGen_indicator V _ 0).sub
    (measurable_envCubeMuGen_indicator V _ 0)).sub (measurable_envCubeMuGen_indicator V _ 0)).neg

section Local

variable (lam) (k : ℕ) (V : TriadicCube d) (t : Finset (Vertex d × Vertex d))

/-- The open edges `t` inside `V` are realised by an environment of the event `CubeCapGood k V`. -/
def EnvCapRealised : Prop :=
  ∃ a : Environment d lam, CubeCapGood k V (openEdges a) ∧ cubeAdjData V (openEdges a) = t

/-- A fixed environment of the event `CubeCapGood k V` with the open edges `t` inside `V`, if
there is one. -/
noncomputable def envCapWitness : Environment d lam :=
  if h : EnvCapRealised lam k V t then h.choose else fun _ => ⟨0, Or.inl rfl⟩

variable {lam k V t}

/-- The environment which agrees with `a` on the bonds inside `V` and with the witness of `t`
elsewhere. -/
noncomputable def envCapExtend (k : ℕ) (V : TriadicCube d) (t : Finset (Vertex d × Vertex d))
    (a : Environment d lam) : Environment d lam :=
  fun e => if ∀ z ∈ e.val, z ∈ V.vertices then a e else envCapWitness lam k V t e

/-- The witness of a realised cap datum is cap-good and has that datum. -/
theorem envCapWitness_spec (h : EnvCapRealised lam k V t) :
    CubeCapGood k V (openEdges (envCapWitness lam k V t)) ∧
      cubeAdjData V (openEdges (envCapWitness lam k V t)) = t := by
  unfold envCapWitness
  rw [dif_pos h]
  exact h.choose_spec

/-- The extension of a cap datum agrees with the environment on the bonds inside the cube. -/
theorem envCapExtend_of_inside (a : Environment d lam) {e : Bond d}
    (he : ∀ z ∈ e.val, z ∈ V.vertices) : envCapExtend k V t a e = a e := by
  unfold envCapExtend
  rw [if_pos he]

/-- The open edges of the extension of a realised cap datum are those of the witness. -/
theorem openEdges_envCapExtend (h : EnvCapRealised lam k V t) {a : Environment d lam}
    (ha : cubeAdjData V (openEdges a) = t) :
    openEdges (envCapExtend k V t a) = openEdges (envCapWitness lam k V t) := by
  funext e
  by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
  · have hadj := adj_iff_of_cubeAdjData_eq (ha.trans (envCapWitness_spec h).2.symm)
    have := eq_of_adj_iff_of_bond_inside (fun x hx y hy => (hadj x hx y hy).symm) e he
    unfold openEdges at this ⊢
    rw [envCapExtend_of_inside a he]
    exact this
  · unfold openEdges envCapExtend
    rw [if_neg he]

/-- The extension of a cap datum is measurable in the environment. -/
theorem measurable_envCapExtend (k : ℕ) (V : TriadicCube d) (t : Finset (Vertex d × Vertex d)) :
    Measurable (envCapExtend (lam := lam) k V t) :=
  measurable_pi_lambda _ fun e => by
    by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
    · have : (fun a : Environment d lam => envCapExtend k V t a e) = fun a => a e :=
        funext fun a => envCapExtend_of_inside a he
      rw [this]
      exact measurable_pi_apply e
    · have : (fun a : Environment d lam => envCapExtend k V t a e) =
          fun _ => envCapWitness lam k V t e := funext fun a => by
        unfold envCapExtend
        rw [if_neg he]
      rw [this]
      exact measurable_const

/-- The value of the localized pairing at the extension of `a` by the witness of `t`. -/
noncomputable def envSwitchLocOf (k : ℕ) (V : TriadicCube d) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) (t : Finset (Vertex d × Vertex d)) (a : Environment d lam) : ℝ :=
  if EnvCapRealised lam k V t then envSwitchLocValue k V g q (envCapExtend k V t a) else 0

/-- **The local version of the pairing with conductances**, clamped to `[-M, M]`. -/
noncomputable def envSwitchLoc (k : ℕ) (V : TriadicCube d) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) (M : ℝ) (a : Environment d lam) : ℝ :=
  max (-M) (min M (envSwitchLocOf k V g q (cubeAdjData V (openEdges a)) a))

/-- The localized switch is bounded by its cap `M`. -/
theorem abs_envSwitchLoc_le {k : ℕ} {V : TriadicCube d} (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (a : Environment d lam) :
    |envSwitchLoc k V g q M a| ≤ M := by
  unfold envSwitchLoc
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- On a cap-good environment the localized switch is the truncation of its value. -/
theorem envSwitchLoc_eq_of_cubeCapGood {k : ℕ} {V : TriadicCube d} {a : Environment d lam}
    (hω : CubeCapGood k V (openEdges a)) (hk : k + 2 < V.scale) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) (M : ℝ) :
    envSwitchLoc k V g q M a = max (-M) (min M (envSwitchLocValue k V g q a)) := by
  have hr : EnvCapRealised lam k V (cubeAdjData V (openEdges a)) := ⟨a, hω, rfl⟩
  obtain ⟨hb, hbt⟩ : CubeCapGood k V (openEdges (envCapExtend k V _ a)) ∧ _ := by
    rw [openEdges_envCapExtend hr rfl]
    exact ⟨(envCapWitness_spec hr).1, (envCapWitness_spec hr).2⟩
  unfold envSwitchLoc envSwitchLocOf
  rw [if_pos hr, envSwitchLocValue_eq_of_cubeCapGood hω hb hk
    (fun e he => (envCapExtend_of_inside a he).symm)]

/-- The localized switch is measurable in the environment. -/
theorem measurable_envSwitchLoc (k : ℕ) (V : TriadicCube d) (g : Vertex d → Fin d → ℝ)
    (q : Fin d → ℝ) (M : ℝ) : Measurable (envSwitchLoc (lam := lam) k V g q M) := by
  have hin : Measurable fun a : Environment d lam =>
      envSwitchLocOf k V g q (cubeAdjData V (openEdges a)) a := by
    refine measurable_of_measurable_on_countable_fibres
      (fun a : Environment d lam => cubeAdjData V (openEdges a))
      (fun t => measurable_openEdges (measurableSet_cubeAdjData_eq V t))
      (fun t => envSwitchLocOf k V g q t) (fun t => ?_) fun a => rfl
    unfold envSwitchLocOf
    by_cases h : EnvCapRealised lam k V t
    · simp only [if_pos h]
      exact (measurable_envSwitchLocValue k V g q).comp (measurable_envCapExtend k V t)
    · simp only [if_neg h]
      exact measurable_const
  exact measurable_const.max (measurable_const.min hin)

/-- The local version depends only on the conductances of the bonds inside `V`. -/
theorem envSwitchLoc_eq_of_bond_eq {k : ℕ} {V : TriadicCube d} {a a' : Environment d lam}
    (g : Vertex d → Fin d → ℝ) (q : Fin d → ℝ) (M : ℝ)
    (h : ∀ e ∈ localBonds V.vertices, a e = a' e) :
    envSwitchLoc k V g q M a = envSwitchLoc k V g q M a' := by
  have hO : ∀ e ∈ localBonds V.vertices, openEdges a e = openEdges a' e := fun e he => by
    unfold openEdges
    rw [h e he]
  have hD : cubeAdjData V (openEdges a') = cubeAdjData V (openEdges a) := by
    refine Finset.filter_congr fun e he => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 he
    exact openGraph_adj_iff_of_localBonds hO e.1 ((V.mem_toIntegerCube_vertices _).1 h1) e.2
      ((V.mem_toIntegerCube_vertices _).1 h2)
  have hext : envCapExtend k V (cubeAdjData V (openEdges a)) a =
      envCapExtend k V (cubeAdjData V (openEdges a)) a' := by
    funext e
    by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
    · rw [envCapExtend_of_inside a he, envCapExtend_of_inside a' he]
      exact h e he
    · unfold envCapExtend
      rw [if_neg he, if_neg he]
  unfold envSwitchLoc envSwitchLocOf
  rw [hD, hext]

/-- **Locality of the local version**: it is measurable for the conductances of the bonds inside
`V`. -/
theorem measurable_envSwitchLoc_envLocalBondSigma (k : ℕ) (V : TriadicCube d)
    (g : Vertex d → Fin d → ℝ) (q : Fin d → ℝ) (M : ℝ) :
    Measurable[envLocalBondSigma lam V.vertices] (envSwitchLoc k V g q M) :=
  measurable_envBondSigma_of_eq _ (measurable_envSwitchLoc k V g q M) fun _ _ h =>
    envSwitchLoc_eq_of_bond_eq g q M h

/-- **Independence of the local versions** on disjoint cubes. -/
theorem indepFun_envSwitchLoc {P₀ : ProbabilityMeasure ℝ}
    (hc : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {k : ℕ} {V W : TriadicCube d}
    (hVW : Disjoint V.vertices W.vertices) (g g' : Vertex d → Fin d → ℝ) (q : Fin d → ℝ)
    (M : ℝ) :
    IndepFun (envSwitchLoc k V g q M) (envSwitchLoc k W g' q M) (environmentLaw d lam P₀ hc) :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_envLocalBondSigma hc hVW)
      (measurable_envSwitchLoc_envLocalBondSigma k V g q M).comap_le)
    (measurable_envSwitchLoc_envLocalBondSigma k W g' q M).comap_le)

end Local

end Rigidity.Conductance
