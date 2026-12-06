import PercolationClusterHomogenization.Proofs.Conductance.CubeMuStationary
import PercolationClusterHomogenization.Proofs.Conductance.Independence

/-!
# The local version of the weighted cube `μ`

The weighted analogue of the local version `μ_loc` of `Proofs/Cluster/GeneralMuLocal.lean`
(Armstrong and Dario, (4.39)). The unit local datum `cubeLocalData (openEdges a) V` (the cubes of
the capped partition at the vertices of `V`, their anchors, and the open edges inside `V`) is
conductance-free and reused; it is a function of the occupied edges of the bonds in the local
region of `V` (`cubeLocalData_eq_of_localBonds`) and takes countably many values. The weighted
`μ` also reads the conductances of the bonds inside `V`.

Given a datum `t` realised by an environment with a good partition, let `w_t` be a fixed such
environment (`envLocalWitness`), and let `a ∘_V w_t` be the environment which agrees with `a` on
the bonds inside `V` and with `w_t` elsewhere (`envLocalExtend`). If `a` has datum `t`, the occupied
edges of `a ∘_V w_t` are those of `w_t`, so `a ∘_V w_t` has a good partition and the datum `t`,
and the same conductances inside `V` as `a`. The local version `envCubeMuLoc V q a` is the indicator
`1{P, V res} (-μ(V, q))` at `a ∘_V w_t`, `t` the datum of `a` (`0` if `t` is not realised). It
equals `1{P, V res} (-μ(V, q))` on the good event (`envCubeMuLoc_eq_of_good`, by the locality
`envCubeMu_eq_of_bond_eq_of_anchor_eq`), is bounded like the indicator (`envCubeMuLoc_le`), is
measurable (`measurable_envCubeMuLoc`), depends only on the conductances of the bonds in the local
region (`measurable_envCubeMuLoc_envLocalBondSigma`), and so local versions on cubes with disjoint
local regions are independent under the environment law (`indepFun_envCubeMuLoc`). The constants
carry the factor `λ⁻¹` of `neg_envCubeMu_le`, as in `envCubeMu_indicator_le`.
-/

open MeasureTheory ProbabilityTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External
open scoped ENNReal Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The partition cubes, anchors and open edges inside a cube read from the open edges only: two
configurations with the same local data have the same adjacencies between the vertices of `V`. -/
theorem adj_iff_of_cubeLocalData_eq {V : TriadicCube d} {ω ω' : Configuration d}
    (h : cubeLocalData ω V = cubeLocalData ω' V) :
    ∀ x ∈ V.vertices, ∀ y ∈ V.vertices,
      ((openGraph ω).Adj x y ↔ (openGraph ω').Adj x y) := by
  intro x hx y hy
  have hxS : x ∈ V.toIntegerCube.vertices := (V.mem_toIntegerCube_vertices x).2 hx
  have hyS : y ∈ V.toIntegerCube.vertices := (V.mem_toIntegerCube_vertices y).2 hy
  have h2 := Finset.ext_iff.1 (congrArg Prod.snd h) (x, y)
  simp only [cubeLocalData, Finset.mem_filter, Finset.mem_product, hxS, hyS, true_and] at h2
  exact h2

/-- Two configurations which have the same adjacencies between the vertices of `V` agree on the
bonds inside `V`. -/
theorem eq_of_adj_iff_of_bond_inside {V : TriadicCube d} {ω ω' : Configuration d}
    (h : ∀ x ∈ V.vertices, ∀ y ∈ V.vertices, ((openGraph ω).Adj x y ↔ (openGraph ω').Adj x y))
    (e : Bond d) (he : ∀ z ∈ e.val, z ∈ V.vertices) : ω e = ω' e := by
  obtain ⟨x, y, hE, hs⟩ := e.2
  have hxy : (nearestNeighborGraph d).Adj x y := lattice_adj_iff_l1Dist.mpr hs
  have hbe : e = bondOfAdjacent hxy := Subtype.ext hE
  have hx : x ∈ V.vertices := he x (by rw [hE]; exact Sym2.mem_mk_left x y)
  have hy : y ∈ V.vertices := he y (by rw [hE]; exact Sym2.mem_mk_right x y)
  have h1 := h x hx y hy
  rw [openGraph_adj_iff, openGraph_adj_iff] at h1
  rw [hbe]
  refine Bool.eq_iff_iff.2 ⟨fun h2 => ?_, fun h2 => ?_⟩
  · obtain ⟨h3, h4⟩ := h1.1 ⟨hxy, h2⟩
    exact h4
  · obtain ⟨h3, h4⟩ := h1.2 ⟨hxy, h2⟩
    exact h4

/-- A generalization of `measurable_of_measurable_on_fibres` to any target. -/
theorem measurable_of_measurable_on_countable_fibres {Ω T β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable T] (φ : Ω → T) (hφ : ∀ t, MeasurableSet (φ ⁻¹' {t}))
    {g : Ω → β} (F : T → Ω → β) (hF : ∀ t, Measurable (F t))
    (hgF : ∀ ω, g ω = F (φ ω) ω) : Measurable g := by
  intro s hs
  have heq : g ⁻¹' s = ⋃ t, φ ⁻¹' {t} ∩ F t ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨φ ω, rfl, by rw [← hgF]; exact h⟩
    · rintro ⟨t, rfl, h⟩
      rw [hgF]
      exact h
  rw [heq]
  exact MeasurableSet.iUnion fun t => (hφ t).inter (hF t hs)

section Local

variable (lam) (V : TriadicCube d) (t : CubeLocalDatum V)

/-- The local datum `t` is realised by an environment with a good partition. -/
def EnvLocalRealised : Prop :=
  ∃ a : Environment d lam, CubeLocalGood (openEdges a) V ∧ cubeLocalData (openEdges a) V = t

/-- A fixed environment with a good partition and the local datum `t`, if there is one. -/
noncomputable def envLocalWitness : Environment d lam :=
  if h : EnvLocalRealised lam V t then h.choose else fun _ => ⟨0, Or.inl rfl⟩

variable {lam V t}

/-- The environment which agrees with `a` on the bonds inside `V` and with the witness of `t`
elsewhere. -/
noncomputable def envLocalExtend (V : TriadicCube d) (t : CubeLocalDatum V)
    (a : Environment d lam) : Environment d lam :=
  fun e => if ∀ z ∈ e.val, z ∈ V.vertices then a e else envLocalWitness lam V t e

/-- The witness of a realised local datum is locally good and has that datum. -/
theorem envLocalWitness_spec (h : EnvLocalRealised lam V t) :
    CubeLocalGood (openEdges (envLocalWitness lam V t)) V ∧
      cubeLocalData (openEdges (envLocalWitness lam V t)) V = t := by
  unfold envLocalWitness
  rw [dif_pos h]
  exact h.choose_spec

/-- The extension of a local datum agrees with the environment on the bonds inside the cube. -/
theorem envLocalExtend_of_inside (a : Environment d lam) {e : Bond d}
    (he : ∀ z ∈ e.val, z ∈ V.vertices) : envLocalExtend V t a e = a e := by
  unfold envLocalExtend
  rw [if_pos he]

/-- The open edges of the extension of a realised local datum are those of the witness. -/
theorem openEdges_envLocalExtend (h : EnvLocalRealised lam V t) {a : Environment d lam}
    (ha : cubeLocalData (openEdges a) V = t) :
    openEdges (envLocalExtend V t a) = openEdges (envLocalWitness lam V t) := by
  funext e
  by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
  · have hadj := adj_iff_of_cubeLocalData_eq (ha.trans (envLocalWitness_spec h).2.symm)
    have := eq_of_adj_iff_of_bond_inside hadj e he
    unfold openEdges at this ⊢
    rw [envLocalExtend_of_inside a he]
    exact this
  · unfold openEdges envLocalExtend
    rw [if_neg he]

/-- The extension of a realised local datum is locally good and has that datum. -/
theorem cubeLocalGood_envLocalExtend (h : EnvLocalRealised lam V t) {a : Environment d lam}
    (ha : cubeLocalData (openEdges a) V = t) :
    CubeLocalGood (openEdges (envLocalExtend V t a)) V ∧
      cubeLocalData (openEdges (envLocalExtend V t a)) V = t := by
  rw [openEdges_envLocalExtend h ha]
  exact envLocalWitness_spec h

/-- The extension of a local datum is measurable in the environment. -/
theorem measurable_envLocalExtend (V : TriadicCube d) (t : CubeLocalDatum V) :
    Measurable (envLocalExtend (lam := lam) V t) :=
  measurable_pi_lambda _ fun e => by
    by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
    · have : (fun a : Environment d lam => envLocalExtend V t a e) = fun a => a e :=
        funext fun a => envLocalExtend_of_inside a he
      rw [this]
      exact measurable_pi_apply e
    · have : (fun a : Environment d lam => envLocalExtend V t a e) =
          fun _ => envLocalWitness lam V t e := funext fun a => by
        unfold envLocalExtend
        rw [if_neg he]
      rw [this]
      exact measurable_const

/-- The value of `1{P, V res} (-μ(V, q))` at the extension of `a` by the witness of `t`. -/
noncomputable def envCubeMuLocOf (V : TriadicCube d) (q : Fin d → ℝ) (t : CubeLocalDatum V)
    (a : Environment d lam) : ℝ≥0∞ :=
  if EnvLocalRealised lam V t then
    (if PartitionEvent (openEdges (envLocalExtend V t a)) ∧
        PartitionResolved (openEdges (envLocalExtend V t a)) V then
      ENNReal.ofReal (-envCubeMu (envLocalExtend V t a) V q) else 0)
  else 0

/-- **The local version of `-μ` with conductances** (Armstrong and Dario, (4.39)). -/
noncomputable def envCubeMuLoc (V : TriadicCube d) (q : Fin d → ℝ) (a : Environment d lam) :
    ℝ≥0∞ :=
  envCubeMuLocOf V q (cubeLocalData (openEdges a) V) a

/-- **Agreement with `μ`.** On the good event, the local version equals
`1{P, V res} (-μ(V, q))`. -/
theorem envCubeMuLoc_eq_of_good {a : Environment d lam} (ha : CubeLocalGood (openEdges a) V)
    (q : Fin d → ℝ) :
    envCubeMuLoc V q a = if PartitionEvent (openEdges a) ∧ PartitionResolved (openEdges a) V then
      ENNReal.ofReal (-envCubeMu a V q) else 0 := by
  have hr : EnvLocalRealised lam V (cubeLocalData (openEdges a) V) := ⟨a, ha, rfl⟩
  obtain ⟨hb, hbt⟩ := cubeLocalGood_envLocalExtend hr (a := a) rfl
  set b := envLocalExtend V (cubeLocalData (openEdges a) V) a with hbdef
  obtain ⟨hres, -, hanc⟩ := cubeLocalData_eq_imp ha hb hbt.symm
  unfold envCubeMuLoc envCubeMuLocOf
  rw [if_pos hr]
  by_cases hrs : PartitionResolved (openEdges a) V
  · rw [if_pos ⟨hb.1, hres.1 hrs⟩, if_pos ⟨ha.1, hrs⟩,
      envCubeMu_eq_of_bond_eq_of_anchor_eq (a := a) (a' := b)
        (fun e he => (envLocalExtend_of_inside a he).symm) hanc q]
  · rw [if_neg fun h' => hrs (hres.2 h'.2), if_neg fun h' => hrs h'.2]

/-- **The bound (4.41) for the local version**, `μ_loc(V, q) ≤ d C₃² λ⁻¹ |q|₁² |V|²`. -/
theorem envCubeMuLoc_le (hd : 0 < d) (V : TriadicCube d) (q : Fin d → ℝ)
    (a : Environment d lam) :
    envCubeMuLoc V q a ≤
      ENNReal.ofReal (d * coarseGradConstant d ^ 2 * (lam : ℝ)⁻¹ * (∑ i, |q i|) ^ 2 *
        V.latticeVolume ^ 2) := by
  unfold envCubeMuLoc envCubeMuLocOf
  by_cases h1 : EnvLocalRealised lam V (cubeLocalData (openEdges a) V)
  · rw [if_pos h1]
    exact envCubeMu_indicator_le hd V q _
  · rw [if_neg h1]
    exact zero_le

/-- The local version of `-μ` is measurable. -/
theorem measurable_envCubeMuLoc [NeZero d] (V : TriadicCube d) (q : Fin d → ℝ) :
    Measurable (envCubeMuLoc (lam := lam) V q) := by
  refine measurable_of_measurable_on_countable_fibres
    (fun a : Environment d lam => cubeLocalData (openEdges a) V)
    (fun t => measurable_openEdges (measurableSet_cubeLocalData_eq V t))
    (fun t => envCubeMuLocOf V q t) (fun t => ?_) fun a => rfl
  unfold envCubeMuLocOf
  by_cases h : EnvLocalRealised lam V t
  · simp only [if_pos h]
    exact (measurable_envCubeMu_indicator (lam := lam) V q).comp (measurable_envLocalExtend V t)
  · simp only [if_neg h]
    exact measurable_const

/-- The local version depends only on the conductances of the bonds in the local region. -/
theorem envCubeMuLoc_eq_of_bond_eq {a a' : Environment d lam} (q : Fin d → ℝ)
    (h : ∀ e ∈ localBonds V.localRegion, a e = a' e) :
    envCubeMuLoc V q a = envCubeMuLoc V q a' := by
  have hO : ∀ e ∈ localBonds V.localRegion, openEdges a e = openEdges a' e := fun e he => by
    unfold openEdges
    rw [h e he]
  have hdata := cubeLocalData_eq_of_localBonds (V := V) hO
  have hext : envLocalExtend V (cubeLocalData (openEdges a) V) a =
      envLocalExtend V (cubeLocalData (openEdges a) V) a' := by
    funext e
    by_cases he : ∀ z ∈ e.val, z ∈ V.vertices
    · rw [envLocalExtend_of_inside a he, envLocalExtend_of_inside a' he]
      exact h e fun z hz => V.vertices_subset_localRegion (he z hz)
    · unfold envLocalExtend
      rw [if_neg he, if_neg he]
  unfold envCubeMuLoc envCubeMuLocOf
  rw [hdata]
  simp only [hext]

/-- **Locality of `μ_loc`** (Armstrong and Dario, (4.39)). The local version of `-μ` is measurable
for the σ-algebra of the conductances of the bonds inside the local region of `V`. -/
theorem measurable_envCubeMuLoc_envLocalBondSigma [NeZero d] (V : TriadicCube d)
    (q : Fin d → ℝ) :
    Measurable[envLocalBondSigma lam V.localRegion] (envCubeMuLoc V q) :=
  measurable_envBondSigma_of_eq _ (measurable_envCubeMuLoc V q) fun _ _ h =>
    envCubeMuLoc_eq_of_bond_eq q h

/-- **Independence of the local versions of `μ`** on cubes with disjoint local regions. -/
theorem indepFun_envCubeMuLoc [NeZero d] {P₀ : ProbabilityMeasure ℝ}
    (hc : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {V W : TriadicCube d}
    (hVW : Disjoint V.localRegion W.localRegion) (q r : Fin d → ℝ) :
    IndepFun (envCubeMuLoc V q) (envCubeMuLoc W r) (environmentLaw d lam P₀ hc) :=
  (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (indep_envLocalBondSigma hc hVW)
      (measurable_envCubeMuLoc_envLocalBondSigma V q).comap_le)
    (measurable_envCubeMuLoc_envLocalBondSigma W r).comap_le)

end Local

end Rigidity.Conductance
