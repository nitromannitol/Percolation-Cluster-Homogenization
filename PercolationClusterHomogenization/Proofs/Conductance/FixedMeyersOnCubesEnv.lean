import PercolationClusterHomogenization.Proofs.Conductance.CoarseComparisonASEnv
import PercolationClusterHomogenization.Proofs.Conductance.RHMeyersEnv
import PercolationClusterHomogenization.Proofs.Conductance.RegularityScalesLamEnv
import PercolationClusterHomogenization.Proofs.Cluster.MeyersFixedCellMoment
import PercolationClusterHomogenization.Proofs.Regularity.FixedMeyersOnCubes

/-!
# Fixed-moment Meyers estimates on cubes, with conductances

The weighted version of `Proofs/Regularity/FixedMeyersOnCubes.lean` and of
`meyers_rh_fixed_cell_moment` (`Proofs/Cluster/MeyersFixedCellMoment.lean`), used by the harmonic
approximation (7.7) of `HarmonicDistASEnv.lean`. The fixed cell-moment Meyers estimate for
`envLaplacian a` follows from the reverse Hölder inequality on the predecessors in
`rhGoodLam lam A₀` (`avg_clusterEnergy_le_of_rhGoodLam`) and the unit `meyers_triadic_fixed_cell_moment`
(`meyers_rh_fixed_cell_moment_env`); it transfers to a harmonic function on a component
(`meyers_on_cube_fixed_cell_moment_env`) and holds above a random scale, a function of the open
edges, with `A₀, ε, K, CM, θ` chosen before the law `P₀` (`exists_fixed_meyers_cube_scale_env`).
-/

namespace Rigidity.Conductance

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External
open Rigidity.Percolation Rigidity.Proofs.S2 Rigidity.Proofs.Cluster
open Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Regularity
open scoped Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The Meyers estimate with a cell moment of order `2d`, with conductances (the weighted version
of `meyers_rh_fixed_cell_moment`): the reverse Hölder partition into cells with predecessors in
`rhGoodLam lam A₀` gives the cluster Meyers estimate for `envLaplacian a`. -/
theorem meyers_rh_fixed_cell_moment_env (hd : 1 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) (A₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ)
        (x₀ : Vertex d) (s : Vertex d → ℕ),
        (∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 n x₀ → b ∈ U₀) →
        (∀ p ∈ U₀, p ∈ enl 1 n x₀ → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
          envLaplacian a u p = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ z ∈ cube n x₀, cube (s z) z ⊆ cube n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2) := by
  have hA : (1 : ℝ) ≤ 3 ^ (d + 1) * max 1 A₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  obtain ⟨ε, hε, η, _, C, hC, hM⟩ := meyers_triadic_fixed_cell_moment hd hA
  refine ⟨ε, hε, fun K hK => ⟨C * K ^ η, mul_nonneg hC (Real.rpow_nonneg hK _), ?_⟩⟩
  intro a U₀ u n x₀ s hcl hu hcell hnb hΩ hinner hcubes hmom
  refine hM K hK n x₀ _ s (fun x => clusterEnergy_nonneg _ _ _ x) hcell hnb hΩ hinner ?_ hmom
  intro k y hk hsub
  exact avg_clusterEnergy_le_of_rhGoodLam hd (fun p ha b hadj hb => hcl p ha b hadj (hsub hb))
    (fun p ha haE hall => hu p ha (hsub haE) hall) (hcubes k y hk hsub)

/-- The fixed-moment Meyers estimate on a cube for a function `a`-harmonic on an open component
(the weighted version of `meyers_on_cube_fixed_cell_moment`, with the harmonicity in the form
`envLaplacian a (extend C u) x = 0`). -/
theorem meyers_on_cube_fixed_cell_moment_env {A₀ ε K CM : ℝ}
    (hMey : ∀ (a : Environment d lam) (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ)
        (x₀ : Vertex d) (s : Vertex d → ℕ),
        (∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 n x₀ → b ∈ U₀) →
        (∀ p ∈ U₀, p ∈ enl 1 n x₀ → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
          envLaplacian a u p = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ z ∈ cube n x₀, cube (s z) z ⊆ cube n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
          CM * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2))
    (a : Environment d lam) (C : OpenComponent (openEdges a)) (u : C → ℝ) {j : ℕ}
    (h2C : ∀ x ∈ crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩, x ∈ C.supp)
    (hharm : ∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      envLaplacian a (Rigidity.Section3.extend C u) x = 0)
    (s : Vertex d → ℕ) (hcell : ∀ x, ∀ z ∈ cube (s x) x, s z = s x)
    (hnb : ∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 → s y ≤ s x + 1)
    (hrh : ∀ (k : ℕ) (y : Vertex d), s y ≤ k →
      (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a))
    (hsize : ∀ z ∈ cube (j + 1) (0 : Vertex d), s z ≤ j + 1)
    (hinner : ∃ z ∈ cube j (0 : Vertex d), s z ≤ j)
    (hmom : ∑ x ∈ cube j (0 : Vertex d), ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤
      K * (cube j (0 : Vertex d)).card) :
    avg (cube j (0 : Vertex d)) (fun x => clusterEnergy (openEdges a)
        (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u) x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 j (0 : Vertex d)) (clusterEnergy (openEdges a)
        (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u)) ^ (1 + ε / 2) := by
  have hmemenl : ∀ b ∈ enl 1 j (0 : Vertex d), b ∈ triadicCubeFinset d (j + 1) 0 := by
    intro b hb
    rw [enl_one_zero_eq_cube_succ] at hb
    exact mem_cubeFinset_of_mem_cube_zero hb
  refine hMey a (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩) (Rigidity.Section3.extend C u)
    j 0 s (fun p0 ha b hab hb => ?_) (fun p0 ha hae _ => ?_) hcell hnb (fun z hz => ?_)
    (fun z hz => ?_) (fun k y hk _ => hrh k y hk) hmom
  · have hbV : b ∈ (⟨j + 2, 0⟩ : TriadicCube d).vertices :=
      mem_cubeFinset_iff_vertices.1 (mem_cubeFinset_mono (by omega) (hmemenl b hb))
    exact mem_crossingClusterVertices.2
      (mem_crossingCluster_of_adj (mem_crossingClusterVertices.1 ha) hbV hab)
  · have haC := h2C p0 ha
    exact hharm p0 haC (mem_cubeFinset_mono (by omega) (hmemenl p0 hae))
  · rw [enl_one_zero_eq_cube_succ] at hz ⊢
    intro w hw
    have h1 : w ∈ cube (j + 1) z := cube_mono (hsize z hz) z hw
    rwa [cube_eq_of_mem hz] at h1
  · intro w hw
    obtain ⟨p0, ha, hsa⟩ := hinner
    have hsj : s z ≤ j := by
      by_contra hnot
      have haz : p0 ∈ cube j z := by rw [cube_eq_of_mem hz]; exact ha
      have ha' : p0 ∈ cube (s z) z := cube_mono (by omega) z haz
      have heq := hcell z p0 ha'
      omega
    have h1 : w ∈ cube j z := cube_mono hsj z hw
    rwa [cube_eq_of_mem hz] at h1

/-- A stochastic scale for the fixed cell-moment Meyers estimate on origin cubes, with
conductances (the weighted version of `exists_fixed_meyers_cube_scale`). The numbers
`A₀, ε, K, CM, θ`, the cell sizes `s` and the scale `N` (a function of the open edges) are chosen
before the law `P₀`; the almost sure statement is for the law of the environment. -/
theorem exists_fixed_meyers_cube_scale_env [NeZero d] (hd : 2 ≤ d) (lam : Set.Ioc (0 : ℝ) 1)
    {prob : unitInterval} (hpc : criticalProbability d < (prob : ℝ)) :
    ∃ A₀ ε K CM θ : ℝ, 0 < ε ∧ 0 ≤ K ∧ 0 ≤ CM ∧ 0 < θ ∧
      ∃ (s : Configuration d → Vertex d → ℕ) (N : Configuration d → ℝ),
        Measurable N ∧ (∀ ω, 0 ≤ N ω) ∧
        IsOsBond d prob N (cubeRegularityExponent d (2 * d) (1 / 2)) θ ∧
        ∀ (P₀ : ProbabilityMeasure ℝ) (h : SourceAssumptions d lam P₀),
          openProbability P₀ = prob →
        ∀ᵐ a ∂environmentLaw d lam P₀ h.carried,
          (∀ x, ∀ z ∈ cube (s (openEdges a) x) x, s (openEdges a) z = s (openEdges a) x) ∧
          (∀ x y, Rigidity.Proofs.Cluster.supDist x y ≤ 1 →
            s (openEdges a) y ≤ s (openEdges a) x + 1) ∧
          (∀ (k : ℕ) (y : Vertex d), s (openEdges a) y ≤ k →
            (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) ∧
          ∀ j : ℕ, N (openEdges a) ≤ 3 ^ j →
            (∑ x ∈ cube j (0 : Vertex d), ((3 : ℝ) ^ s (openEdges a) x) ^ (2 * d) ≤
              K * (cube j (0 : Vertex d)).card) ∧
            (∀ z ∈ cube (j + 1) (0 : Vertex d), (3 : ℝ) ^ s (openEdges a) z ≤
              ((3 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) ∧
          ∀ (C : OpenComponent (openEdges a)) (u : C → ℝ),
            (∀ x ∈ crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩, x ∈ C.supp) →
            (∀ (x : Vertex d) (_ : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
              envLaplacian a (Rigidity.Section3.extend C u) x = 0) →
            avg (cube j (0 : Vertex d))
                (fun x => clusterEnergy (openEdges a)
                  (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩)
                  (Rigidity.Section3.extend C u) x ^ (1 + ε / 2)) ≤
              CM * avg (enl 1 j (0 : Vertex d))
                (clusterEnergy (openEdges a)
                  (crossingClusterVertices (openEdges a) ⟨j + 2, 0⟩)
                  (Rigidity.Section3.extend C u)) ^ (1 + ε / 2) := by
  obtain ⟨A₀, s, hcell, K, θ, hK, hr, hθ, M, hMm, hM0, hMos, hM⟩ :=
    cubeRegularityScalesLam_fixed_holds hd lam hpc
  obtain ⟨ε, hε, hMey⟩ := meyers_rh_fixed_cell_moment_env (d := d) (by omega) lam A₀
  obtain ⟨CM, hCM, hMey⟩ := hMey K hK
  let θ' : ℝ := 9 * (3 : ℝ) ^ (1 / cubeRegularityExponent d (2 * d) (1 / 2))
  have hθ' : 0 < θ' := by dsimp [θ']; positivity
  have hc : IsOsBond d prob (fun _ => 9) (cubeRegularityExponent d (2 * d) (1 / 2)) θ' :=
    isOsBond_const (by norm_num) hr
  have hN := IsOsBond.max hr hθ hθ' hMm measurable_const hMos hc
  refine ⟨A₀, ε, K, CM, max θ θ' * (4 : ℝ) ^
      (1 / cubeRegularityExponent d (2 * d) (1 / 2)), hε, hK, hCM, by positivity, s,
    fun ω => max (M ω) 9, hMm.max measurable_const,
    fun ω => (hM0 ω).trans (le_max_left _ _), hN, fun P₀ h hp => ?_⟩
  subst hp
  filter_upwards [ae_openEdges h.carried hcell, ae_openEdges h.carried hM] with a hcells hM'
  obtain ⟨hcell', hnb, hrh⟩ := hcells
  refine ⟨hcell', hnb, hrh, fun j hj => ?_⟩
  have hjM : M (openEdges a) ≤ (3 : ℝ) ^ j := (le_max_left _ _).trans hj
  have hj2 : 2 ≤ j := by
    have h9 : (3 : ℝ) ^ 2 ≤ 3 ^ j := by
      have h9' : (9 : ℝ) ≤ 3 ^ j := (le_max_right (M (openEdges a)) 9).trans hj
      norm_num at h9' ⊢
      exact h9'
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h9
  have hMnext : M (openEdges a) ≤ (3 : ℝ) ^ (j + 1) :=
    hjM.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmoment := (hM' j hjM).1
  have hcap := (hM' (j + 1) hMnext).2.1
  refine ⟨hmoment, hcap, fun C u h2C hharm => ?_⟩
  have hsmall : ∀ z ∈ cube (j + 1) (0 : Vertex d), s (openEdges a) z * 2 ≤ j + 1 :=
    fun z hz => two_mul_le_of_three_pow_le_rpow_half' (hcap z hz)
  have hsize : ∀ z ∈ cube (j + 1) (0 : Vertex d), s (openEdges a) z ≤ j + 1 := by
    intro z hz
    have := hsmall z hz
    omega
  have hinner : ∀ z ∈ cube j (0 : Vertex d), s (openEdges a) z ≤ j := by
    intro z hz
    have hz' : z ∈ cube (j + 1) (0 : Vertex d) := cube_mono (by omega) 0 hz
    have := hsmall z hz'
    omega
  exact meyers_on_cube_fixed_cell_moment_env hMey a C u h2C hharm (s (openEdges a)) hcell' hnb hrh
    hsize ⟨0, mem_cube_self _ _, hinner 0 (mem_cube_self _ _)⟩ hmoment

end Rigidity.Conductance
