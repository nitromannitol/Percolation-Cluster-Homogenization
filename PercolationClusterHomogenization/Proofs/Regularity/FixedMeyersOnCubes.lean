import PercolationClusterHomogenization.Proofs.Cluster.MeyersFixedCellMoment
import PercolationClusterHomogenization.Proofs.Regularity.GeneralCoarseComparison

/-!
# Fixed-moment Meyers estimates on cubes

The fixed cell-moment Meyers estimate transfers from a crossing cluster to a
harmonic function on a component. Its hypotheses hold above a random scale
with an explicit exponent depending only on the dimension.
-/

namespace Rigidity.Proofs.Regularity

open Finset MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.External Rigidity.Percolation
open Rigidity.Proofs.S2 Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical ENNReal

variable {d : ℕ} {ω : Configuration d}

/-- The fixed-moment Meyers estimate on a cube for a harmonic function on an open component. -/
theorem meyers_on_cube_fixed_cell_moment {A₀ ε K CM : ℝ}
    (hMey : ∀ (ω : Configuration d) (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ)
        (x₀ : Vertex d) (s : Vertex d → ℕ),
        (∀ a ∈ U₀, ∀ b, (openGraph ω).Adj a b → b ∈ enl 1 n x₀ → b ∈ U₀) →
        (∀ a ∈ U₀, a ∈ enl 1 n x₀ → (∀ b, (openGraph ω).Adj a b → b ∈ U₀) →
          openLaplacian ω u a = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ z ∈ cube n x₀, cube (s z) z ⊆ cube n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy ω U₀ u x ^ (1 + ε / 2)) ≤
          CM * avg (enl 1 n x₀) (clusterEnergy ω U₀ u) ^ (1 + ε / 2))
    (C : OpenComponent ω) (u : C → ℝ) {j : ℕ}
    (h2C : ∀ x ∈ crossingClusterVertices ω ⟨j + 2, 0⟩, x ∈ C.supp)
    (hharm : ∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
      componentLaplacian C u ⟨x, hx⟩ = 0)
    (s : Vertex d → ℕ) (hcell : ∀ x, ∀ z ∈ cube (s x) x, s z = s x)
    (hnb : ∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1)
    (hrh : ∀ (k : ℕ) (y : Vertex d), s y ≤ k → (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω)
    (hsize : ∀ z ∈ cube (j + 1) (0 : Vertex d), s z ≤ j + 1)
    (hinner : ∃ z ∈ cube j (0 : Vertex d), s z ≤ j)
    (hmom : ∑ x ∈ cube j (0 : Vertex d), ((3 : ℝ) ^ s x) ^ (2 * d : ℕ) ≤
      K * (cube j (0 : Vertex d)).card) :
    avg (cube j (0 : Vertex d)) (fun x => clusterEnergy ω (crossingClusterVertices ω ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u) x ^ (1 + ε / 2)) ≤
      CM * avg (enl 1 j (0 : Vertex d)) (clusterEnergy ω (crossingClusterVertices ω ⟨j + 2, 0⟩)
        (Rigidity.Section3.extend C u)) ^ (1 + ε / 2) := by
  have hmemenl : ∀ b ∈ enl 1 j (0 : Vertex d), b ∈ triadicCubeFinset d (j + 1) 0 := by
    intro b hb
    rw [enl_one_zero_eq_cube_succ] at hb
    exact mem_cubeFinset_of_mem_cube_zero hb
  refine hMey ω (crossingClusterVertices ω ⟨j + 2, 0⟩) (Rigidity.Section3.extend C u) j 0 s
    (fun a ha b hab hb => ?_) (fun a ha hae _ => ?_) hcell hnb (fun z hz => ?_)
    (fun z hz => ?_) (fun k y hk _ => hrh k y hk) hmom
  · have hbV : b ∈ (⟨j + 2, 0⟩ : TriadicCube d).vertices :=
      mem_cubeFinset_iff_vertices.1 (mem_cubeFinset_mono (by omega) (hmemenl b hb))
    exact mem_crossingClusterVertices.2
      (mem_crossingCluster_of_adj (mem_crossingClusterVertices.1 ha) hbV hab)
  · have haC := h2C a ha
    rw [openLaplacian_extend_eq_componentLaplacian C u haC]
    exact hharm a haC (mem_cubeFinset_mono (by omega) (hmemenl a hae))
  · rw [enl_one_zero_eq_cube_succ] at hz ⊢
    intro w hw
    have h1 : w ∈ cube (j + 1) z := cube_mono (hsize z hz) z hw
    rwa [cube_eq_of_mem hz] at h1
  · intro w hw
    obtain ⟨a, ha, hsa⟩ := hinner
    have hsj : s z ≤ j := by
      by_contra hnot
      have haz : a ∈ cube j z := by rw [cube_eq_of_mem hz]; exact ha
      have ha' : a ∈ cube (s z) z := cube_mono (by omega) z haz
      have heq := hcell z a ha'
      omega
    have h1 : w ∈ cube j z := cube_mono hsj z hw
    rwa [cube_eq_of_mem hz] at h1

/-- A dimension-only stochastic scale for the fixed cell-moment Meyers estimate on origin cubes. -/
theorem exists_fixed_meyers_cube_scale [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ A₀ ε K CM θ : ℝ, 0 < ε ∧ 0 ≤ K ∧ 0 ≤ CM ∧ 0 < θ ∧
      ∃ (s : Configuration d → Vertex d → ℕ) (N : Configuration d → ℝ),
        Measurable N ∧ (∀ ω, 0 ≤ N ω) ∧
        IsOsBond d p N (cubeRegularityExponent d (2 * d) (1 / 2)) θ ∧
        ∀ᵐ ω ∂(latticeBondLaw d p),
          (∀ x, ∀ z ∈ cube (s ω x) x, s ω z = s ω x) ∧
          (∀ x y, supDist x y ≤ 1 → s ω y ≤ s ω x + 1) ∧
          (∀ (k : ℕ) (y : Vertex d), s ω y ≤ k →
            (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood A₀ ω) ∧
          ∀ j : ℕ, N ω ≤ 3 ^ j →
            (∑ x ∈ cube j (0 : Vertex d), ((3 : ℝ) ^ s ω x) ^ (2 * d) ≤
              K * (cube j (0 : Vertex d)).card) ∧
            (∀ z ∈ cube (j + 1) (0 : Vertex d), (3 : ℝ) ^ s ω z ≤
              ((3 : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)) ∧
          ∀ (C : OpenComponent ω) (u : C → ℝ),
            (∀ x ∈ crossingClusterVertices ω ⟨j + 2, 0⟩, x ∈ C.supp) →
            (∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
              componentLaplacian C u ⟨x, hx⟩ = 0) →
            avg (cube j (0 : Vertex d))
                (fun x => clusterEnergy ω (crossingClusterVertices ω ⟨j + 2, 0⟩)
                  (Rigidity.Section3.extend C u) x ^ (1 + ε / 2)) ≤
              CM * avg (enl 1 j (0 : Vertex d))
                (clusterEnergy ω (crossingClusterVertices ω ⟨j + 2, 0⟩)
                  (Rigidity.Section3.extend C u)) ^ (1 + ε / 2) := by
  obtain ⟨A₀, s, hcell, K, θ, hK, hr, hθ, M, hMm, hM0, hMos, hM⟩ :=
    cubeRegularityScales_fixed_holds hd hpc
  obtain ⟨ε, hε, hMey⟩ := meyers_rh_fixed_cell_moment (d := d) (by omega) A₀
  obtain ⟨CM, hCM, hMey⟩ := hMey K hK
  let θ' : ℝ := 9 * (3 : ℝ) ^ (1 / cubeRegularityExponent d (2 * d) (1 / 2))
  have hθ' : 0 < θ' := by dsimp [θ']; positivity
  have hc : IsOsBond d p (fun _ => 9) (cubeRegularityExponent d (2 * d) (1 / 2)) θ' :=
    isOsBond_const (by norm_num) hr
  have hN := IsOsBond.max hr hθ hθ' hMm measurable_const hMos hc
  refine ⟨A₀, ε, K, CM, max θ θ' * (4 : ℝ) ^
      (1 / cubeRegularityExponent d (2 * d) (1 / 2)), hε, hK, hCM, by positivity, s,
    fun ω => max (M ω) 9, hMm.max measurable_const,
    fun ω => (hM0 ω).trans (le_max_left _ _), hN, ?_⟩
  filter_upwards [hcell, hM] with ω hcells hM'
  obtain ⟨hcell', hnb, hrh⟩ := hcells
  refine ⟨hcell', hnb, hrh, fun j hj => ?_⟩
  have hjM : M ω ≤ (3 : ℝ) ^ j := (le_max_left _ _).trans hj
  have hj2 : 2 ≤ j := by
    have h9 : (3 : ℝ) ^ 2 ≤ 3 ^ j := by
      have h9' : (9 : ℝ) ≤ 3 ^ j := (le_max_right (M ω) 9).trans hj
      norm_num at h9' ⊢
      exact h9'
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h9
  have hMnext : M ω ≤ (3 : ℝ) ^ (j + 1) :=
    hjM.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmoment := (hM' j hjM).1
  have hcap := (hM' (j + 1) hMnext).2.1
  refine ⟨hmoment, hcap, fun C u h2C hharm => ?_⟩
  have hsmall : ∀ z ∈ cube (j + 1) (0 : Vertex d), s ω z * 2 ≤ j + 1 :=
    fun z hz => two_mul_le_of_three_pow_le_rpow_half' (hcap z hz)
  have hsize : ∀ z ∈ cube (j + 1) (0 : Vertex d), s ω z ≤ j + 1 := by
    intro z hz
    have := hsmall z hz
    omega
  have hinner : ∀ z ∈ cube j (0 : Vertex d), s ω z ≤ j := by
    intro z hz
    have hz' : z ∈ cube (j + 1) (0 : Vertex d) := cube_mono (by omega) 0 hz
    have := hsmall z hz'
    omega
  exact meyers_on_cube_fixed_cell_moment hMey C u h2C hharm (s ω) hcell' hnb hrh hsize
    ⟨0, mem_cube_self _ _, hinner 0 (mem_cube_self _ _)⟩ hmoment

end Rigidity.Proofs.Regularity
