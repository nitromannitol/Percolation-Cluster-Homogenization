import PercolationClusterHomogenization.Proofs.Conductance.MeyersUniformEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHLocal

/-!
# The reverse Hölder event with conductances

The weighted version of the local family of cubes on which the reverse Hölder inequality holds
(`GeneralRHLocal.lean`) and of `rhCube_of_scales` (`GeneralRHEvent.lean`), Lemma 3.6 and
Definition 3.7 of Armstrong and Dario.

`RHCubeEnv A₀ a k x` is the reverse Hölder inequality on `cube k x` for the environment `a`: for
every set `C` of the triple closed under the open edges of `a` inside the triple and every `u`
harmonic for `envLaplacian a` at the points of `C` whose open edges stay in `C`,
`avg_□ E ≤ A₀ (avg_{3□} E^{d/(d+1)})^{(d+1)/d}`, `E = |∇u 1_{𝐚≠0}|²_C`. The conductances are
not part of the data of the probabilistic argument: the event
`RHCubeLam lam A₀ ω k x` (`rhGoodLam` for triadic cubes) asks `RHCubeEnv A₀ a k x` for every
environment `a` of conductances in `{0} ∪ [λ, 1]` with the open edges `ω`. It is thus a set of
configurations, a function of the open edges only, and the consumer's form is recovered by
`RHCubeLam.env`: `RHCubeLam lam A₀ (openEdges a) k x` gives `RHCubeEnv A₀ a k x` for `a` itself
(`rhGoodLam_env` for triadic cubes). The event is local (`mem_rhGoodLam_iff_of_adj_iff`: an
environment is changed outside the bonds at the triple by `exists_env_glue`), so
`measurableSet_not_mem_rhGoodLam_local` is the hypothesis (2.1) of Proposition 2.1, as for
`rhGood`.

The deterministic bound `rhCubeLam_of_scales` is in `RHScalesEnv.lean`.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Section5
open scoped BigOperators Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The reverse Hölder inequality on `cube k x` for an environment**: the inequality of `RHCube`
for the functions harmonic for `envLaplacian a`. -/
def RHCubeEnv (A₀ : ℝ) (a : Environment d lam) (k : ℕ) (x : Vertex d) : Prop :=
  ∀ C : Finset (Vertex d), C ⊆ enl 1 k x →
    (∀ z ∈ C, ∀ w, (openGraph (openEdges a)).Adj z w → w ∈ enl 1 k x → w ∈ C) →
    ∀ u : Vertex d → ℝ, (∀ z ∈ C, (∀ w, (openGraph (openEdges a)).Adj z w → w ∈ C) →
        envLaplacian a u z = 0) →
      avg (cube k x) (clusterEnergy (openEdges a) C u) ≤
        A₀ * avg (enl 1 k x) (fun z => clusterEnergy (openEdges a) C u z ^
          ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d)

/-- **The reverse Hölder inequality on `cube k x` for every environment with the open edges
`ω`.** -/
def RHCubeLam (lam : Set.Ioc (0 : ℝ) 1) (A₀ : ℝ) (ω : Configuration d) (k : ℕ)
    (x : Vertex d) : Prop :=
  ∀ a : Environment d lam, openEdges a = ω → RHCubeEnv A₀ a k x

/-- **The local family of good cubes for the reverse Hölder inequality with conductances**: the
cubes of scale zero and the cubes of positive scale on each of whose children `RHCubeLam` holds. -/
def rhGoodLam (lam : Set.Ioc (0 : ℝ) 1) (A₀ : ℝ) (ω : Configuration d) :
    Set (TriadicCube d) :=
  {T | ∀ k : ℕ, T.scale = k + 1 → ∀ x ∈ T.vertices, RHCubeLam lam A₀ ω k x}

/-- The event at the open edges of `a` gives the reverse Hölder inequality for `a` itself. -/
theorem RHCubeLam.env {A₀ : ℝ} {a : Environment d lam} {k : ℕ} {x : Vertex d}
    (h : RHCubeLam lam A₀ (openEdges a) k x) : RHCubeEnv A₀ a k x :=
  h a rfl

/-- If a triadic cube is good at the open edges of `a`, the reverse Hölder inequality holds for `a`
on each of its children. -/
theorem rhGoodLam_env {A₀ : ℝ} {a : Environment d lam} {T : TriadicCube d}
    (h : T ∈ rhGoodLam lam A₀ (openEdges a)) :
    ∀ k : ℕ, T.scale = k + 1 → ∀ x ∈ T.vertices, RHCubeEnv A₀ a k x :=
  fun k hk x hx => (h k hk x hx).env

section Glue

/-- The conductance `1` on an open bond and `0` on a closed one. -/
def canonConductance (lam : Set.Ioc (0 : ℝ) 1) (b : Bool) : ↥(conductanceValues lam) :=
  ⟨if b then 1 else 0, by
    by_cases hb : b
    · rw [if_pos hb]
      exact Or.inr ⟨lam.2.2, le_rfl⟩
    · rw [if_neg hb]
      exact Or.inl rfl⟩

/-- **Gluing of environments.** If the open edges `ω'` agree with those of `a` at the points of
`S`, there is an environment with the open edges `ω'` which agrees with `a` on every bond with an
endpoint in `S`. -/
theorem exists_env_glue (a : Environment d lam) (S : Set (Vertex d)) (ω' : Configuration d)
    (h : ∀ z ∈ S, ∀ w, (openGraph ω').Adj z w ↔ (openGraph (openEdges a)).Adj z w) :
    ∃ a' : Environment d lam, openEdges a' = ω' ∧
      ∀ e : Bond d, (∃ z ∈ e.val, z ∈ S) → a' e = a e := by
  have hval : ∀ e : Bond d, ((if ∃ z ∈ e.val, z ∈ S then a e
      else canonConductance lam (ω' e) : ↥(conductanceValues lam)) : ℝ) =
      if ∃ z ∈ e.val, z ∈ S then (a e : ℝ) else (if ω' e then 1 else 0) := by
    intro e
    by_cases hz : ∃ z ∈ e.val, z ∈ S <;> simp [hz, canonConductance]
  refine ⟨fun e => if ∃ z ∈ e.val, z ∈ S then a e else canonConductance lam (ω' e), ?_, ?_⟩
  · funext e
    by_cases he : ∃ z ∈ e.val, z ∈ S
    · obtain ⟨e, x, y, rfl, hsum⟩ := e
      have hadj : (nearestNeighborGraph d).Adj x y := lattice_adj_iff_l1Dist.mpr hsum
      have hb : (⟨s(x, y), x, y, rfl, hsum⟩ : Bond d) = bondOfAdjacent hadj := rfl
      obtain ⟨z, hz, hzS⟩ := he
      have hiff : ω' (bondOfAdjacent hadj) = true ↔ openEdges a (bondOfAdjacent hadj) = true := by
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · have := h z hzS y
          exact ⟨fun ho => (this.1 ⟨hadj, ho⟩).2, fun ho => (this.2 ⟨hadj, ho⟩).2⟩
        · have := h z hzS x
          rw [← bondOfAdjacent_symm hadj]
          exact ⟨fun ho => (this.1 ⟨hadj.symm, ho⟩).2, fun ho => (this.2 ⟨hadj.symm, ho⟩).2⟩
      rw [hb]
      simp only [openEdges, decide_eq_true_eq] at hiff
      refine Bool.eq_iff_iff.2 ?_
      simp only [openEdges, decide_eq_true_eq]
      rw [hval, if_pos ⟨z, hz, hzS⟩]
      exact hiff.symm
    · refine Bool.eq_iff_iff.2 ?_
      simp only [openEdges, decide_eq_true_eq]
      rw [hval, if_neg he]
      cases hω : ω' e <;> simp
  · intro e he
    simp only [he, if_true]

end Glue

/-- The operator `envLaplacian` at a point of `S` is unchanged by an environment agreeing with the
original on the bonds with an endpoint in `S` and having the same open edges at that point. -/
theorem envLaplacian_eq_of_agree {a a' : Environment d lam} {S : Set (Vertex d)}
    (hag : ∀ e : Bond d, (∃ z ∈ e.val, z ∈ S) → a' e = a e)
    (hop : ∀ z ∈ S, ∀ w, (openGraph (openEdges a')).Adj z w ↔ (openGraph (openEdges a)).Adj z w)
    {z : Vertex d} (hz : z ∈ S) (u : Vertex d → ℝ) : envLaplacian a' u z = envLaplacian a u z := by
  unfold envLaplacian
  have hn : (openGraph (openEdges a')).neighborFinset z =
      (openGraph (openEdges a)).neighborFinset z :=
    neighborFinset_eq_of_adj_iff (hop z hz)
  rw [hn]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hadj := (openGraph_le _ ((SimpleGraph.mem_neighborFinset _ _ _).1 hw))
  unfold edgeConductance
  rw [dif_pos hadj, dif_pos hadj, hag (bondOfAdjacent hadj) ⟨z, by simp [bondOfAdjacent], hz⟩]

section Local

/-- One direction of the locality of `RHCubeEnv`. -/
theorem rhCubeEnv_of_agree {A₀ : ℝ} {k : ℕ} {x : Vertex d} {a a' : Environment d lam}
    (h : ∀ z ∈ enl 1 k x, ∀ w, (openGraph (openEdges a)).Adj z w ↔
      (openGraph (openEdges a')).Adj z w)
    (hlap : ∀ z ∈ enl 1 k x, ∀ u : Vertex d → ℝ, envLaplacian a u z = envLaplacian a' u z)
    (hRH : RHCubeEnv A₀ a' k x) : RHCubeEnv A₀ a k x := by
  intro C hC hcl u hu
  have hcl' : ∀ z ∈ C, ∀ w, (openGraph (openEdges a')).Adj z w → w ∈ enl 1 k x → w ∈ C :=
    fun z hz w hadj hw => hcl z hz w ((h z (hC hz) w).2 hadj) hw
  have hu' : ∀ z ∈ C, (∀ w, (openGraph (openEdges a')).Adj z w → w ∈ C) →
      envLaplacian a' u z = 0 := by
    intro z hz hall
    rw [← hlap z (hC hz)]
    exact hu z hz fun w hw => hall w ((h z (hC hz) w).1 hw)
  have hE : ∀ z ∈ enl 1 k x, clusterEnergy (openEdges a) C u z =
      clusterEnergy (openEdges a') C u z :=
    fun z hz => clusterEnergy_eq_of_adj_iff (fun w => h z hz w) C u
  have h1 := hRH C hC hcl' u hu'
  have e1 : avg (cube k x) (clusterEnergy (openEdges a) C u) =
      avg (cube k x) (clusterEnergy (openEdges a') C u) := by
    unfold avg
    rw [Finset.sum_congr rfl fun z hz => hE z (cube_subset_enl 1 k x hz)]
  have e2 : avg (enl 1 k x) (fun z => clusterEnergy (openEdges a) C u z ^ ((d : ℝ) / (d + 1))) =
      avg (enl 1 k x) (fun z => clusterEnergy (openEdges a') C u z ^ ((d : ℝ) / (d + 1))) := by
    unfold avg
    congr 1
    exact Finset.sum_congr rfl fun z hz => by simp only [hE z hz]
  rw [e1, e2]
  exact h1

/-- One direction of the locality of `RHCubeLam`. -/
theorem rhCubeLam_of_adj_iff {A₀ : ℝ} {k : ℕ} {x : Vertex d} {ω ω' : Configuration d}
    (h : ∀ z ∈ enl 1 k x, ∀ w, ((openGraph ω').Adj z w ↔ (openGraph ω).Adj z w))
    (hω : RHCubeLam lam A₀ ω k x) : RHCubeLam lam A₀ ω' k x := by
  intro a' ha'
  subst ha'
  obtain ⟨a, hao, hag⟩ := exists_env_glue a' (↑(enl 1 k x) : Set (Vertex d)) ω
    (fun z hz w => (h z hz w).symm)
  have hop : ∀ z ∈ (↑(enl 1 k x) : Set (Vertex d)), ∀ w,
      (openGraph (openEdges a)).Adj z w ↔ (openGraph (openEdges a')).Adj z w := by
    intro z hz w
    rw [hao]
    exact (h z hz w).symm
  refine rhCubeEnv_of_agree (fun z hz w => (hop z hz w).symm) (fun z hz u => ?_) (hω a hao)
  exact (envLaplacian_eq_of_agree hag hop hz u).symm

/-- **Locality of `RHCubeLam`.** -/
theorem rhCubeLam_iff_of_adj_iff {A₀ : ℝ} {k : ℕ} {x : Vertex d} {ω ω' : Configuration d}
    (h : ∀ z ∈ enl 1 k x, ∀ w, ((openGraph ω').Adj z w ↔ (openGraph ω).Adj z w)) :
    RHCubeLam lam A₀ ω' k x ↔ RHCubeLam lam A₀ ω k x :=
  ⟨rhCubeLam_of_adj_iff fun z hz w => (h z hz w).symm, rhCubeLam_of_adj_iff h⟩

/-- **Locality of the good cubes**: membership of `T` depends only on the open edges between
vertices of its threefold enlargement. -/
theorem mem_rhGoodLam_iff_of_adj_iff {A₀ : ℝ} {T : TriadicCube d} {ω ω' : Configuration d}
    (hagree : ∀ a ∈ T.centeredTriple, ∀ b ∈ T.centeredTriple,
      ((openGraph ω').Adj a b ↔ (openGraph ω).Adj a b)) :
    T ∈ rhGoodLam lam A₀ ω' ↔ T ∈ rhGoodLam lam A₀ ω := by
  simp only [rhGoodLam, Set.mem_setOf_eq]
  refine forall_congr' fun k => forall_congr' fun hk => forall₂_congr fun x hx => ?_
  exact rhCubeLam_iff_of_adj_iff fun z hz w =>
    adj_iff_of_near hagree (fun w' hw' => mem_centeredTriple_of_near_enl hk hx hz hw') w

/-- **The hypothesis (2.1) of Proposition 2.1** for the good cubes of the reverse Hölder
inequality with conductances: the failure event of `T` belongs to the σ-algebra of the open edges
inside `3T`. -/
theorem measurableSet_not_mem_rhGoodLam_local (A₀ : ℝ) (T : TriadicCube d) :
    MeasurableSet[localEdgeSigma T.centeredTriple] {ω | T ∉ rhGoodLam lam A₀ ω} := by
  refine localGraphSigma_le_localEdgeSigma _ T.finite_centeredTriple _ ?_
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨{g | ∃ ω' : Configuration d, (openGraph ω').induce T.centeredTriple = g ∧
    T ∉ rhGoodLam lam A₀ ω'}, MeasurableSpace.measurableSet_top, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ω', hind, hω'⟩
    intro hω
    apply hω'
    refine (mem_rhGoodLam_iff_of_adj_iff fun a ha b hb => ?_).2 hω
    have := congrArg (fun g : SimpleGraph T.centeredTriple => g.Adj ⟨a, ha⟩ ⟨b, hb⟩) hind
    simpa using this
  · intro hω
    exact ⟨ω, rfl, hω⟩

/-- The event that a triadic cube is good for the reverse Hölder inequality, uniformly over the
environments with the given open edges, is measurable. -/
theorem measurableSet_mem_rhGoodLam (A₀ : ℝ) (T : TriadicCube d) :
    MeasurableSet {ω : Configuration d | T ∈ rhGoodLam lam A₀ ω} := by
  have h := localEdgeSigma_le _ _ (measurableSet_not_mem_rhGoodLam_local (lam := lam) A₀ T)
  have : {ω : Configuration d | T ∈ rhGoodLam lam A₀ ω} = {ω | T ∉ rhGoodLam lam A₀ ω}ᶜ := by
    ext ω; simp
  rw [this]
  exact h.compl

end Local

end Rigidity.Conductance
