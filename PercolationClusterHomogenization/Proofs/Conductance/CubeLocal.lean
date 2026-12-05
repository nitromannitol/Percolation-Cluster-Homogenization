import PercolationClusterHomogenization.Proofs.Conductance.CubeTools
import PercolationClusterHomogenization.Proofs.Conductance.Measurability
import PercolationClusterHomogenization.Proofs.Percolation.GeneralDim.CubeNuLocal

/-!
# Bounds, locality, measurability and translation of the weighted cube formula `ν`

The weighted analogue of `Proofs/Percolation/GeneralDim/CubeNuLocal.lean` and of the `ν` bounds of
`CubeEnergyBounds.lean`, for `envCubeNu a U p` (AD18.tex:1743–1751 on resolved cubes, where it is
`ν(U, p)`, `envNu_eq_envCubeNu`) under the law `environmentLaw d lam P₀ hP₀`:

* `0 ≤ envCubeNu a U p ≤ d (Σ_i |p_i|)²` (`envCubeNu_nonneg`, `envCubeNu_le`), the supremum being
  bounded above by Young's inequality on each edge (`neg_envForm_add_envFlux_le`);
* transport along a bijection of clusters that preserves conductances, lattice interiors and
  increments of affine functions (`envCubeNu_eq_of_equiv`), which gives the locality of `ν`: it
  depends only on the conductances with both endpoints in `U` (`envCubeNu_eq_of_edgeConductance_eq`,
  `envCubeNu_eq_of_bond_eq`);
* measurability of `a ↦ ν(U, p)` (`measurable_envCubeNu`): the dual formula
  `exists_isGreatest_eq_iInf_iSup` writes `ν` as a countable infimum of countable suprema of
  polynomials in the conductances once the crossing cluster of `U`, which takes countably many
  values on measurable sets, is fixed;
* the translation `envTranslation c` of environments, which preserves `environmentLaw`
  (`environmentLaw_map_envTranslation`), covariance `envCubeNu (envTranslation c a) (U + c) p =
  envCubeNu a U p` for `c ∈ size(U) ℤ^d`, and the stationarity of the expectation of `ν`
  (`integral_envCubeNu_shift`, `integral_envCubeNu_eq_of_scale_eq`);
* integrability of `ν(U, p)` (`integrable_envCubeNu`).
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The objective of `ν` in the cube formula, at a function harmonic at the interior vertices of
the crossing cluster of the cube. -/
noncomputable def envCubeNuObjective (a : Environment d lam) (U : TriadicCube d)
    (p : Fin d → ℝ) (v : envCubeHarmonic a U) : ℝ :=
  (-(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
    envFlux a (crossingClusterVertices (openEdges a) U) p v) / U.latticeVolume

/-- The cube formula for `ν` is the supremum of its objective over `A_*(U)`. -/
theorem envCubeNu_eq_iSup (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) :
    envCubeNu a U p = ⨆ v : envCubeHarmonic a U, envCubeNuObjective a U p v := rfl

/-- The objective of `ν` in the cube formula is at most `d (Σ_i |p_i|)² / 2`. -/
theorem envCubeNuObjective_le (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ)
    (v : envCubeHarmonic a U) :
    envCubeNuObjective a U p v ≤ 2 * d * ((∑ i, |p i|) ^ 2 / 4) := by
  have hvol := U.latticeVolume_pos
  have hK : 0 ≤ 2 * (d : ℝ) * ((∑ i, |p i|) ^ 2 / 4) := by positivity
  unfold envCubeNuObjective
  rw [div_le_iff₀ hvol]
  have h := neg_envForm_add_envFlux_le a (crossingClusterVertices (openEdges a) U) p v.1
  have hc := card_crossingClusterVertices_le (ω := openEdges a) U
  calc _ ≤ ((crossingClusterVertices (openEdges a) U).card : ℝ) *
        (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := h
    _ ≤ U.latticeVolume * (2 * d * ((∑ i, |p i|) ^ 2 / 4)) := by gcongr
    _ = _ := mul_comm _ _

/-- The objective of `ν` in the cube formula is bounded above, so its supremum is a genuine
least upper bound. -/
theorem bddAbove_envCubeNuObjective (a : Environment d lam) (U : TriadicCube d)
    (p : Fin d → ℝ) : BddAbove (Set.range (envCubeNuObjective a U p)) :=
  ⟨_, by rintro _ ⟨v, rfl⟩; exact envCubeNuObjective_le a U p v⟩

/-- `ν(U, p)` is at least the value of any competitor. -/
theorem envCubeNuObjective_le_envCubeNu (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ)
    (v : envCubeHarmonic a U) : envCubeNuObjective a U p v ≤ envCubeNu a U p :=
  le_ciSup (bddAbove_envCubeNuObjective a U p) v

/-- `0 ≤ ν(U, p)`, by comparison with the zero function. -/
theorem envCubeNu_nonneg (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) :
    0 ≤ envCubeNu a U p := by
  have h := envCubeNuObjective_le_envCubeNu a U p 0
  simpa [envCubeNuObjective] using h

/-- The bound of `envNu_le` for the cube formula: `ν(U, p) ≤ d (Σ_i |p_i|)²`. -/
theorem envCubeNu_le (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) :
    envCubeNu a U p ≤ d * (∑ i, |p i|) ^ 2 := by
  have hP : 0 ≤ (d : ℝ) * (∑ i, |p i|) ^ 2 := by positivity
  refine ciSup_le fun v => (envCubeNuObjective_le a U p v).trans ?_
  linarith

/-- Transport of `ν` along a bijection of clusters (one inequality): the bijection preserves
the conductances, the lattice interiors and the increments of affine functions, and the cubes have
the same volume. -/
theorem envCubeNu_le_of_equiv {a a' : Environment d lam} {U U' : TriadicCube d} (p : Fin d → ℝ)
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (hflux : ∀ x y, ∑ i, p i * (((e x).1 i : ℝ) - (e y).1 i) =
      ∑ i, p i * ((x.1 i : ℝ) - y.1 i))
    (hvol : U'.latticeVolume = U.latticeVolume) :
    envCubeNu a U p ≤ envCubeNu a' U' p := by
  refine ciSup_le fun v => ?_
  have hv := v.2
  unfold envCubeHarmonic at hv
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv
  obtain ⟨g, hg⟩ : ∃ g : FiniteClusterFun (crossingClusterVertices (openEdges a') U'),
      g = fun y => v.1 (e.symm y) := ⟨_, rfl⟩
  have hge : ∀ x, g (e x) = v.1 x := fun x => by simp [hg]
  have hB : envForm a' (crossingClusterVertices (openEdges a') U') g g =
      envForm a (crossingClusterVertices (openEdges a) U) v.1 v.1 := by
    rw [envForm_apply, envForm_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hge, hge, hcond]
  have hF : envFlux a' (crossingClusterVertices (openEdges a') U') p g =
      envFlux a (crossingClusterVertices (openEdges a) U) p v.1 := by
    rw [envFlux_apply, envFlux_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hge, hge, hcond, hflux]
  have hgA : g ∈ envCubeHarmonic a' U' := by
    unfold envCubeHarmonic
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro y' hy'
    obtain ⟨x, rfl⟩ := e.surjective y'
    have h0 := hv x ((hint x).1 hy')
    rw [envOperatorAt_apply] at h0 ⊢
    rw [← e.sum_comp]
    simp only [hge, hcond]
    exact h0
  have h := envCubeNuObjective_le_envCubeNu a' U' p ⟨g, hgA⟩
  have hobj : envCubeNuObjective a U p v = envCubeNuObjective a' U' p ⟨g, hgA⟩ := by
    unfold envCubeNuObjective
    show _ = (-(envForm a' (crossingClusterVertices (openEdges a') U') g g / 2) +
      envFlux a' (crossingClusterVertices (openEdges a') U') p g) / U'.latticeVolume
    rw [hB, hF, hvol]
  exact hobj.le.trans h

/-- **Transport of `ν` along a bijection of clusters.** -/
theorem envCubeNu_eq_of_equiv {a a' : Environment d lam} {U U' : TriadicCube d} (p : Fin d → ℝ)
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (hflux : ∀ x y, ∑ i, p i * (((e x).1 i : ℝ) - (e y).1 i) =
      ∑ i, p i * ((x.1 i : ℝ) - y.1 i))
    (hvol : U'.latticeVolume = U.latticeVolume) :
    envCubeNu a U p = envCubeNu a' U' p := by
  refine le_antisymm (envCubeNu_le_of_equiv p e hcond hint hflux hvol)
    (envCubeNu_le_of_equiv p e.symm (fun x' y' => ?_) (fun x' => ?_) (fun x' y' => ?_) hvol.symm)
  · rw [← hcond, e.apply_symm_apply, e.apply_symm_apply]
  · rw [← hint, e.apply_symm_apply]
  · rw [← hflux, e.apply_symm_apply, e.apply_symm_apply]

/-- A pair of lattice vertices is joined by an open edge exactly when its conductance is
positive. -/
theorem openGraph_openEdges_adj_iff_pos (a : Environment d lam) (x y : Vertex d) :
    (openGraph (openEdges a)).Adj x y ↔ 0 < edgeConductance a x y := by
  constructor
  · intro h
    exact lt_of_lt_of_le lam.2.1 (lam_le_edgeConductance a h)
  · intro h
    by_contra ho
    have h0 := edgeConductance_eq_ite_openGraph a x y
    rw [if_neg ho] at h0
    rw [h0] at h
    exact lt_irrefl _ h

/-- **Locality of `ν`.** `ν(U, p)` depends only on the conductances `edgeConductance a x y` of the
pairs `x, y` of vertices of `U`. -/
theorem envCubeNu_eq_of_edgeConductance_eq {a a' : Environment d lam} {U : TriadicCube d}
    (p : Fin d → ℝ)
    (h : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices, edgeConductance a x y = edgeConductance a' x y) :
    envCubeNu a U p = envCubeNu a' U p := by
  have hadj : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices,
      (openGraph (openEdges a)).Adj x y ↔ (openGraph (openEdges a')).Adj x y := by
    intro x hx y hy
    rw [openGraph_openEdges_adj_iff_pos, openGraph_openEdges_adj_iff_pos, h x hx y hy]
  have hC : ∀ x, x ∈ crossingClusterVertices (openEdges a) U ↔
      x ∈ crossingClusterVertices (openEdges a') U := by
    intro x
    rw [mem_crossingClusterVertices, mem_crossingClusterVertices,
      TriadicCube.crossingCluster_eq_of_adj_iff hadj]
  refine envCubeNu_eq_of_equiv p (Equiv.subtypeEquivRight hC) (fun x y => ?_) (fun x => Iff.rfl)
    (fun x y => rfl) rfl
  exact (h x.1 (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 x.2)) y.1
    (U.crossingCluster_subset _ (mem_crossingClusterVertices.1 y.2))).symm

/-- **Locality of `ν`.** `ν(U, p)` depends only on the conductances of the bonds with both
endpoints in `U`. -/
theorem envCubeNu_eq_of_bond_eq {a a' : Environment d lam} {U : TriadicCube d} (p : Fin d → ℝ)
    (h : ∀ e : Bond d, (∀ z ∈ e.val, z ∈ U.vertices) → a e = a' e) :
    envCubeNu a U p = envCubeNu a' U p := by
  classical
  refine envCubeNu_eq_of_edgeConductance_eq p fun x hx y hy => ?_
  unfold edgeConductance
  by_cases hxy : (nearestNeighborGraph d).Adj x y
  · rw [dif_pos hxy, dif_pos hxy, h (bondOfAdjacent hxy)]
    intro z hz
    change z ∈ s(x, y) at hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact hy
  · rw [dif_neg hxy, dif_neg hxy]

/-! ### Measurability -/

/-- A set that is a union of fibres of a map to a countable type with measurable fibres is
measurable. -/
theorem measurableSet_of_constant_on_fibres {Ω T : Type*} [MeasurableSpace Ω] [Countable T]
    (φ : Ω → T) (hφ : ∀ t, MeasurableSet (φ ⁻¹' {t})) {A : Set Ω}
    (hA : ∀ ω ω', φ ω = φ ω' → ω ∈ A → ω' ∈ A) : MeasurableSet A := by
  have heq : A = ⋃ t ∈ φ '' A, φ ⁻¹' {t} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro h
      exact ⟨φ ω, ⟨ω, h, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨ω', h', rfl⟩, h⟩
      exact hA ω' ω h.symm h'
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun t _ => hφ t

/-- The crossing cluster of a cube takes countably many values, each on a measurable set of
environments. -/
theorem measurableSet_crossingClusterVertices_eq (U : TriadicCube d) (S₀ : Finset (Vertex d)) :
    MeasurableSet {a : Environment d lam | crossingClusterVertices (openEdges a) U = S₀} := by
  classical
  set S := U.toIntegerCube.vertices ×ˢ U.toIntegerCube.vertices
  refine measurableSet_of_constant_on_fibres
    (fun a : Environment d lam => S.filter fun e => (openGraph (openEdges a)).Adj e.1 e.2)
    (fun C => ?_) (fun a a' hφ ha => ?_)
  · have heq : (fun a : Environment d lam =>
        S.filter fun e => (openGraph (openEdges a)).Adj e.1 e.2) ⁻¹' {C} =
        {a | ∀ e : Vertex d × Vertex d,
          (e ∈ S ∧ (openGraph (openEdges a)).Adj e.1 e.2) ↔ e ∈ C} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, Finset.ext_iff,
        Finset.mem_filter]
    rw [heq]
    refine measurableSet_setOf.2 (Measurable.forall fun e => ?_)
    have hm : MeasurableSet {a : Environment d lam | (openGraph (openEdges a)).Adj e.1 e.2} :=
      (measurableSet_openGraph_adj e.1 e.2).preimage measurable_openEdges
    exact (measurable_const.and (measurableSet_setOf.1 hm)).iff measurable_const
  · have hadj : ∀ x ∈ U.vertices, ∀ y ∈ U.vertices,
        (openGraph (openEdges a)).Adj x y ↔ (openGraph (openEdges a')).Adj x y := by
      intro x hx y hy
      have hxy : (x, y) ∈ S := Finset.mem_product.2
        ⟨(U.mem_toIntegerCube_vertices x).2 hx, (U.mem_toIntegerCube_vertices y).2 hy⟩
      have h := congrArg (fun F : Finset (Vertex d × Vertex d) => (x, y) ∈ F) hφ
      simp only [Finset.mem_filter, hxy, true_and, eq_iff_iff] at h
      exact h
    have hC : crossingClusterVertices (openEdges a) U = crossingClusterVertices (openEdges a') U :=
      Finset.ext fun x => by
        rw [mem_crossingClusterVertices, mem_crossingClusterVertices,
          TriadicCube.crossingCluster_eq_of_adj_iff hadj]
    exact hC.symm.trans ha

/-- `ν(U, p)` by the dual formula, with the crossing cluster of `U` as the carrier. -/
theorem envCubeNu_eq_iInf_iSup (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) :
    envCubeNu a U p = (⨅ l : ↥(crossingClusterVertices (openEdges a) U) → ℚ,
      ⨆ r : ↥(crossingClusterVertices (openEdges a) U) → ℚ,
        dualObjective a (crossingClusterVertices (openEdges a) U)
          {x | U.IsLatticeInterior x} (envFlux a (crossingClusterVertices (openEdges a) U) p) l r) /
      U.latticeVolume := by
  obtain ⟨v, hv, hmax, heq⟩ := exists_isGreatest_eq_iInf_iSup a
    (crossingClusterVertices (openEdges a) U) {x | U.IsLatticeInterior x}
    (envFlux a (crossingClusterVertices (openEdges a) U) p)
    (fun u hu => envFlux_eq_zero_of_envForm p hu)
  rw [← heq]
  have hgr : IsGreatest (Set.range (envCubeNuObjective a U p))
      ((-(envForm a (crossingClusterVertices (openEdges a) U) v v / 2) +
        envFlux a (crossingClusterVertices (openEdges a) U) p v) / U.latticeVolume) :=
    ⟨⟨⟨v, hv⟩, rfl⟩, by
      rintro _ ⟨u, rfl⟩
      exact div_le_div_of_nonneg_right (hmax u.1 u.2) U.latticeVolume_pos.le⟩
  exact hgr.csSup_eq

/-- **Measurability of `ν`.** -/
theorem measurable_envCubeNu (U : TriadicCube d) (p : Fin d → ℝ) :
    Measurable fun a : Environment d lam => envCubeNu a U p := by
  refine measurable_of_measurable_on_fibres
    (fun a : Environment d lam => crossingClusterVertices (openEdges a) U)
    (fun S₀ => measurableSet_crossingClusterVertices_eq U S₀)
    (fun (S₀ : Finset (Vertex d)) (a : Environment d lam) =>
      (⨅ l : ↥S₀ → ℚ, ⨆ r : ↥S₀ → ℚ,
        dualObjective a S₀ {x | U.IsLatticeInterior x} (envFlux a S₀ p) l r) / U.latticeVolume)
    (fun S₀ => ?_) (fun a => envCubeNu_eq_iInf_iSup a U p)
  exact (Measurable.iInf fun l => Measurable.iSup fun r =>
    measurable_dualObjective S₀ {x | U.IsLatticeInterior x}
      (G := fun a => envFlux a S₀ p) (fun v => measurable_envFlux_apply S₀ p v) l r).div_const _

/-! ### Translation -/

/-- The translation of environments by `c`: `(envTranslation c a)(e + c) = a(e)`. -/
def envTranslation (c : Vertex d) : Environment d lam ≃ Environment d lam where
  toFun a e := a (bondTranslation (-c) e)
  invFun a e := a (bondTranslation c e)
  left_inv a := by
    funext e
    change a (bondTranslation (-c)
      (bondTranslation c e)) = a e
    rw [bondTranslation_add, neg_add_cancel,
      bondTranslation_zero]
  right_inv a := by
    funext e
    change a (bondTranslation c
      (bondTranslation (-c) e)) = a e
    rw [bondTranslation_add, add_neg_cancel,
      bondTranslation_zero]

/-- The translated environment at a translated bond has the value of the original one. -/
theorem envTranslation_apply_translated (c : Vertex d) (a : Environment d lam) (e : Bond d) :
    envTranslation c a (bondTranslation c e) = a e := by
  change a (bondTranslation (-c)
    (bondTranslation c e)) = a e
  rw [bondTranslation_add, neg_add_cancel,
    bondTranslation_zero]

/-- The occupied edges of a translated environment are the translated occupied edges. -/
theorem openEdges_envTranslation (c : Vertex d) (a : Environment d lam) :
    openEdges (envTranslation c a) =
      configurationTranslation c (openEdges a) := rfl

/-- The conductance of a translated pair in the translated environment. -/
theorem edgeConductance_envTranslation_add (c : Vertex d) (a : Environment d lam)
    (x y : Vertex d) :
    edgeConductance (envTranslation c a) (x + c) (y + c) = edgeConductance a x y := by
  classical
  unfold edgeConductance
  by_cases h : (nearestNeighborGraph d).Adj x y
  · have h' : (nearestNeighborGraph d).Adj (x + c) (y + c) :=
      (LatticeProb.Percolation.nearestNeighborGraph_adj_add_iff x y c).2 h
    rw [dif_pos h', dif_pos h,
      ← bondTranslation_bondOfAdjacent c h,
      envTranslation_apply_translated]
  · have h' : ¬ (nearestNeighborGraph d).Adj (x + c) (y + c) := fun h'' =>
      h ((LatticeProb.Percolation.nearestNeighborGraph_adj_add_iff x y c).1 h'')
    rw [dif_neg h', dif_neg h]

/-- The translation of environments as a measurable equivalence. -/
def envTranslationMeasurableEquiv (c : Vertex d) : Environment d lam ≃ᵐ Environment d lam where
  toEquiv := envTranslation c
  measurable_toFun := measurable_pi_lambda _ fun e =>
    measurable_pi_apply (bondTranslation (-c) e)
  measurable_invFun := measurable_pi_lambda _ fun e =>
    measurable_pi_apply (bondTranslation c e)

/-- The measurable equivalence `envTranslationMeasurableEquiv c` is the reindexing of the product
of conductances by the bond translation `c`. -/
theorem envTranslationMeasurableEquiv_eq_piCongrLeft (c : Vertex d) :
    envTranslationMeasurableEquiv (d := d) (lam := lam) c =
      MeasurableEquiv.piCongrLeft (fun _ : Bond d => ↥(conductanceValues lam))
        (bondTranslation c) := by
  refine DFunLike.ext _ _ fun a => funext fun e => ?_
  obtain ⟨b, rfl⟩ := (bondTranslation c).surjective e
  change envTranslation c a (bondTranslation c b) = _
  rw [envTranslation_apply_translated]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Bond d => ↥(conductanceValues lam)) (bondTranslation c) a b).symm

/-- **Translation invariance of the law of the environment**: the product of identical one-bond
laws is invariant under the permutation of the bonds given by a translation. -/
theorem environmentLaw_map_envTranslation {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (c : Vertex d) :
    (environmentLaw d lam P₀ hP₀).map (envTranslation c) = environmentLaw d lam P₀ hP₀ := by
  change (environmentLaw d lam P₀ hP₀).map (envTranslationMeasurableEquiv c) = _
  rw [envTranslationMeasurableEquiv_eq_piCongrLeft]
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : Bond d => ((conductanceLaw lam P₀ hP₀ : ProbabilityMeasure ↥(conductanceValues lam)) :
      Measure ↥(conductanceValues lam))) (bondTranslation c)

/-- The translation of environments preserves the law of the environment. -/
theorem measurePreserving_envTranslation {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (c : Vertex d) :
    MeasurePreserving (envTranslation c) (environmentLaw d lam P₀ hP₀)
      (environmentLaw d lam P₀ hP₀) where
  measurable := (envTranslationMeasurableEquiv (lam := lam) c).measurable
  map_eq := environmentLaw_map_envTranslation hP₀ c

/-- **Translation covariance of `ν`.** For `c ∈ size(U) ℤ^d`, `ν(U + c, p)` at the environment
translated by `c` equals `ν(U, p)`. -/
theorem envCubeNu_envTranslation (a : Environment d lam) {U : TriadicCube d} {c : Vertex d}
    (hc : ∀ i, U.side ∣ c i) (p : Fin d → ℝ) :
    envCubeNu (envTranslation c a) (U.shift c) p = envCubeNu a U p := by
  have hO := openEdges_envTranslation c a
  let e : ↥(crossingClusterVertices (openEdges a) U) ≃
      ↥(crossingClusterVertices (openEdges (envTranslation c a)) (U.shift c)) :=
    (crossingClusterVerticesShiftEquiv (openEdges a) hc).trans
      (Equiv.subtypeEquivRight fun y => by rw [hO])
  have he : ∀ x, (e x).1 = x.1 + c := fun x => rfl
  refine (envCubeNu_eq_of_equiv p e (fun x y => ?_) (fun x => ?_) (fun x y => ?_) ?_).symm
  · rw [he, he]
    exact edgeConductance_envTranslation_add c a x.1 y.1
  · rw [he]
    exact TriadicCube.isLatticeInterior_shift_iff hc x.1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [he, he]
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · rfl

/-- **Stationarity of the expectation of `ν`.** -/
theorem integral_envCubeNu_shift {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {U : TriadicCube d} {c : Vertex d}
    (hc : ∀ i, U.side ∣ c i) (p : Fin d → ℝ) :
    ∫ a, envCubeNu a (U.shift c) p ∂(environmentLaw d lam P₀ hP₀) =
      ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ hP₀) := by
  have hmp := measurePreserving_envTranslation hP₀ c
  have hemb : MeasurableEmbedding (envTranslation c : Environment d lam → Environment d lam) :=
    (envTranslationMeasurableEquiv (lam := lam) c).measurableEmbedding
  rw [← hmp.integral_comp hemb (fun a => envCubeNu a (U.shift c) p)]
  exact integral_congr_ae (ae_of_all _ fun a => envCubeNu_envTranslation a hc p)

/-- **The expectation of `ν` is the same on all triadic cubes of a given scale.** -/
theorem integral_envCubeNu_eq_of_scale_eq {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) {U U' : TriadicCube d}
    (h : U.scale = U'.scale) (p : Fin d → ℝ) :
    ∫ a, envCubeNu a U' p ∂(environmentLaw d lam P₀ hP₀) =
      ∫ a, envCubeNu a U p ∂(environmentLaw d lam P₀ hP₀) := by
  rw [← TriadicCube.shift_index_sub_eq h]
  exact integral_envCubeNu_shift hP₀ (fun i => dvd_mul_right _ _) p

/-- `ν(U, p)` is integrable under the law of the environment. -/
theorem integrable_envCubeNu {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (U : TriadicCube d)
    (p : Fin d → ℝ) :
    Integrable (fun a : Environment d lam => envCubeNu a U p) (environmentLaw d lam P₀ hP₀) := by
  haveI := isProbabilityMeasure_environmentLaw (d := d) hP₀
  refine (integrable_const (d * (∑ i, |p i|) ^ 2)).mono'
    (measurable_envCubeNu U p).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (envCubeNu_nonneg a U p)]
  exact envCubeNu_le a U p

end Rigidity.Conductance
