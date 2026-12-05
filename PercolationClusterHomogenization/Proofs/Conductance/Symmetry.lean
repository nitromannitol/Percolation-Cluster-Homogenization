import PercolationClusterHomogenization.Proofs.Conductance.CubeLocal
import PercolationClusterHomogenization.Proofs.Cluster.GeneralAhomIsotropic

/-!
# Lattice symmetries of the environment

The weighted analogue of the action of the lattice automorphisms on configurations
(`Proofs/Lattice/Reflection.lean`) and of the invariance of `ν` under the signed permutations of
the coordinates (`Proofs/Cluster/GeneralAhomIsotropic.lean`, remark after (5.22) of Armstrong and
Dario).

An automorphism `φ` of the nearest-neighbour graph of `ℤ^d` permutes the bonds (`bondMap φ`) and
acts on the environments by `(φ · a)(φ e) = a(e)` (`envMap φ`), as `envTranslation` does for the
translations. It carries the conductance of a pair `{x, y}` to that of `{φ x, φ y}`
(`edgeConductance_envMap`), the occupied edges to the occupied edges (`openEdges_envMap`), and the
law of the environment, a product of identical laws over the bonds, to itself
(`measurePreserving_envMap`).

For a signed permutation `φ(x)ᵢ = sᵢ x_{π i}`, the unit bijection of the crossing clusters
(`crossingClusterVerticesSignedPermEquiv`, which only reads the open edges) transports the weighted
form, the weighted operator and the weighted flux, so that `ν(φ · a, φ(U), φ_* p) = ν(a, U, p)`
(`envCubeNu_signedPerm`). The transport of `ν` along a bijection of clusters with a transformed
slope (`envCubeNu_eq_of_equiv_slope`) is the weighted version of `cubeNu_eq_of_equiv_slope`; the
conductances enter only through `edgeConductance`, so nothing else changes.
-/

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.Proofs.S3
  Rigidity.External

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

section Action

variable (φ : nearestNeighborGraph d ≃g nearestNeighborGraph d)

/-- The action of a lattice automorphism on the environments: the conductance of the image of a
bond is the conductance of the bond. -/
def envMap : Environment d lam ≃ᵐ Environment d lam :=
  MeasurableEquiv.piCongrLeft (fun _ : Bond d => ↥(conductanceValues lam)) (bondMap φ)

/-- The transported environment evaluated at the image of a bond. -/
theorem envMap_apply_bondMap (a : Environment d lam) (e : Bond d) :
    envMap φ a (bondMap φ e) = a e :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Bond d => ↥(conductanceValues lam)) (bondMap φ) a e

/-- The occupied edges of a transported environment are the transported occupied edges. -/
theorem openEdges_envMap (a : Environment d lam) :
    openEdges (envMap φ a) = configurationMap φ (openEdges a) := by
  funext e
  obtain ⟨b, rfl⟩ := (bondMap φ).surjective e
  rw [configurationMap_apply_bondMap]
  unfold openEdges
  rw [envMap_apply_bondMap]

/-- The conductance of the image of a pair in the transported environment. -/
theorem edgeConductance_envMap (a : Environment d lam) (x y : Vertex d) :
    edgeConductance (envMap φ a) (φ x) (φ y) = edgeConductance a x y := by
  classical
  unfold edgeConductance
  by_cases h : (nearestNeighborGraph d).Adj x y
  · have h' : (nearestNeighborGraph d).Adj (φ x) (φ y) := φ.map_adj_iff.mpr h
    rw [dif_pos h', dif_pos h, ← bondMap_bondOfAdjacent φ h, envMap_apply_bondMap]
  · have h' : ¬ (nearestNeighborGraph d).Adj (φ x) (φ y) := fun h'' => h (φ.map_adj_iff.mp h'')
    rw [dif_neg h', dif_neg h]

/-- **Invariance of the law of the environment** under the lattice automorphisms: the product of
identical one-bond laws is invariant under the permutation of the bonds. -/
theorem environmentLaw_map_envMap {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    (environmentLaw d lam P₀ hP₀).map (envMap φ) = environmentLaw d lam P₀ hP₀ :=
  Measure.infinitePi_map_piCongrLeft
    (fun _ : Bond d => ((conductanceLaw lam P₀ hP₀ : ProbabilityMeasure ↥(conductanceValues lam)) :
      Measure ↥(conductanceValues lam))) (bondMap φ)

/-- The action of a lattice automorphism preserves the law of the environment. -/
theorem measurePreserving_envMap {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) :
    MeasurePreserving (envMap (lam := lam) φ) (environmentLaw d lam P₀ hP₀)
      (environmentLaw d lam P₀ hP₀) where
  measurable := (envMap (lam := lam) φ).measurable
  map_eq := environmentLaw_map_envMap φ hP₀

end Action

section Transport

/-- Transport of `ν` along a bijection of clusters with a transformed slope (one inequality): the
bijection preserves the conductances and the lattice interiors, carries the increments of the
affine function of slope `p'` to those of slope `p`, and the cubes have the same volume. -/
theorem envCubeNu_le_of_equiv_slope {a a' : Environment d lam} {U U' : TriadicCube d}
    (p p' : Fin d → ℝ)
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (hflux : ∀ x y, ∑ i, p' i * (((e x).1 i : ℝ) - (e y).1 i) =
      ∑ i, p i * ((x.1 i : ℝ) - y.1 i))
    (hvol : U'.latticeVolume = U.latticeVolume) :
    envCubeNu a U p ≤ envCubeNu a' U' p' := by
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
  have hF : envFlux a' (crossingClusterVertices (openEdges a') U') p' g =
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
  have h := envCubeNuObjective_le_envCubeNu a' U' p' ⟨g, hgA⟩
  have hobj : envCubeNuObjective a U p v = envCubeNuObjective a' U' p' ⟨g, hgA⟩ := by
    unfold envCubeNuObjective
    show _ = (-(envForm a' (crossingClusterVertices (openEdges a') U') g g / 2) +
      envFlux a' (crossingClusterVertices (openEdges a') U') p' g) / U'.latticeVolume
    rw [hB, hF, hvol]
  exact hobj.le.trans h

/-- **Transport of `ν` along a bijection of clusters, with a transformed slope.** -/
theorem envCubeNu_eq_of_equiv_slope {a a' : Environment d lam} {U U' : TriadicCube d}
    (p p' : Fin d → ℝ)
    (e : ↥(crossingClusterVertices (openEdges a) U) ≃ ↥(crossingClusterVertices (openEdges a') U'))
    (hcond : ∀ x y, edgeConductance a' (e x).1 (e y).1 = edgeConductance a x.1 y.1)
    (hint : ∀ x, U'.IsLatticeInterior (e x).1 ↔ U.IsLatticeInterior x.1)
    (hflux : ∀ x y, ∑ i, p' i * (((e x).1 i : ℝ) - (e y).1 i) =
      ∑ i, p i * ((x.1 i : ℝ) - y.1 i))
    (hvol : U'.latticeVolume = U.latticeVolume) :
    envCubeNu a U p = envCubeNu a' U' p' := by
  refine le_antisymm (envCubeNu_le_of_equiv_slope p p' e hcond hint hflux hvol)
    (envCubeNu_le_of_equiv_slope p' p e.symm (fun x' y' => ?_) (fun x' => ?_) (fun x' y' => ?_)
      hvol.symm)
  · rw [← hcond, e.apply_symm_apply, e.apply_symm_apply]
  · rw [← hint, e.apply_symm_apply]
  · rw [← hflux, e.apply_symm_apply, e.apply_symm_apply]

end Transport

section SignedPerm

variable (π : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)

/-- **Covariance of `ν` under the signed permutations of the coordinates** (the weighted version
of `cubeNu_signedPerm`): `ν(φ · a, φ(U), φ_* p) = ν(a, U, p)`. -/
theorem envCubeNu_signedPerm (a : Environment d lam) (U : TriadicCube d) (p : Fin d → ℝ) :
    envCubeNu (envMap (signedPermIso π s) a) (U.signedPerm π s) (signedPermSlope π s p) =
      envCubeNu a U p := by
  have hB : ∀ v, signedPermIso π s v ∈ (U.signedPerm π s).vertices ↔ v ∈ U.vertices :=
    fun v => U.signedPermVertex_mem_vertices_iff π s v
  have hO := openEdges_envMap (signedPermIso π s) a
  let e : ↥(crossingClusterVertices (openEdges a) U) ≃
      ↥(crossingClusterVertices (openEdges (envMap (signedPermIso π s) a))
        (U.signedPerm π s)) :=
    (crossingClusterVerticesSignedPermEquiv π s (openEdges a) U).trans
      (Equiv.subtypeEquivRight fun y => by rw [hO])
  refine (envCubeNu_eq_of_equiv_slope p (signedPermSlope π s p) e (fun x y => ?_) (fun x => ?_)
    (fun x y => ?_) rfl).symm
  · exact edgeConductance_envMap (signedPermIso π s) a x.1 y.1
  · change (U.signedPerm π s).IsLatticeInterior (signedPermIso π s x.1) ↔
      U.IsLatticeInterior x.1
    constructor
    · intro h y' hadj
      exact (hB y').1 (h (signedPermIso π s y') ((signedPermIso π s).map_adj_iff.2 hadj))
    · intro h y hadj
      obtain ⟨y', rfl⟩ := (signedPermIso π s).surjective y
      exact (hB y').2 (h y' ((signedPermIso π s).map_adj_iff.1 hadj))
  · change ∑ i, signedPermSlope π s p i * ((signedPermIso π s x.1 i : ℝ) -
      (signedPermIso π s y.1 i : ℝ)) = _
    simp only [mul_sub, Finset.sum_sub_distrib, sum_signedPermSlope_mul]

/-- The expectation of `ν` on a cube at the origin is invariant under the signed permutations of the
coordinates (the cube is fixed, the law is invariant). -/
theorem integral_envCubeNu_signedPermSlope {P₀ : ProbabilityMeasure ℝ}
    (hP₀ : (P₀ : Measure ℝ) (conductanceValues lam)ᶜ = 0) (m : ℕ) (p : Fin d → ℝ) :
    ∫ a, envCubeNu a (⟨m, 0⟩ : TriadicCube d) (signedPermSlope π s p)
        ∂(environmentLaw d lam P₀ hP₀) =
      ∫ a, envCubeNu a (⟨m, 0⟩ : TriadicCube d) p ∂(environmentLaw d lam P₀ hP₀) := by
  have hmp := measurePreserving_envMap (lam := lam) (signedPermIso π s) hP₀
  rw [← hmp.integral_comp (envMap (signedPermIso π s)).measurableEmbedding
    (fun a => envCubeNu a (⟨m, 0⟩ : TriadicCube d) (signedPermSlope π s p))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have h := envCubeNu_signedPerm π s a (⟨m, 0⟩ : TriadicCube d) p
  rw [signedPerm_origin] at h
  exact h

end SignedPerm

end Rigidity.Conductance
