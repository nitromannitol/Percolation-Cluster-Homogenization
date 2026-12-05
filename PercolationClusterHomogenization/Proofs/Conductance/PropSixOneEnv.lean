import PercolationClusterHomogenization.Proofs.Conductance.LemmaSixTwoEnv
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPropSixOne

/-!
# Proposition 6.1 of Armstrong and Dario in every dimension, with conductances

Let `a` be an environment with conductances in `{0} ∪ [λ, 1]`, `u` harmonic for `−∇·a∇` on
`C_*(□_m)` at the vertices whose lattice neighbours lie in `□_m` (`envCubeHarmonic`), `u_h` the
solution of the discrete homogenized problem with the datum `w̃ = cubeDatum` (equal to `u` on
`C_*(□_m) ∩ ∂□_m`), and `v` a function equal to `u_h` off the interior of `□_m`. Modify `u` off the
cluster to `u' = u` on `C_*(□_m)` and `u' = v` elsewhere. Then `u'` is harmonic for the weighted
cluster conductance `envCubeCond a ⟨m, 0⟩` on the interior of `□_m`, and `v − u'` vanishes off the
vertices of `C_*(□_m)` whose lattice neighbours lie in `□_m`, so the Poincaré inequality on the
cluster applies to `v − u'`. With the energy comparisons `E_ā(u_h) ≤ E(u) + δ₁` (Lemma 6.2),
`E(v) ≤ E_ā(u_h) + δ₂` and `Σ_{C_*} (v − u_h)² ≤ δ₃` (Lemma 6.3), the lattice error chain
`sum_sq_sub_le_of_inner_energy_chain` gives
`Σ_{C_*(□_m)} (u − u_h)² ≤ 2 P (δ₁ + δ₂) / λ + 2 δ₃`
(`envCube_sum_sq_sub_uhom_le_of_poincare`), with `P` the Poincaré constant of the unweighted
open-edge form of the cluster. The only change with respect to the unit statement
`cube_sum_sq_sub_uhom_le_of_poincare` is the division by `λ`, the lower bound of the nonzero
conductances: the lattice chain is stated for conductances in `{0} ∪ [λ, ∞)`.
-/

open MeasureTheory LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
  Rigidity.External Rigidity.Dirichlet
open scoped Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- The energy comparison for a lattice function and a cluster competitor with matching
cluster boundary traces. -/
theorem envCube_sum_sq_sub_comparison_le_of_poincare {a : Environment d lam} {P : ℝ}
    (hP0 : 0 ≤ P) {m : ℕ}
    (hpoincare : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩ ∧
        (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, f x ^ 2 ≤
        P * ∑ z ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩ ∧
            (openGraph (openEdges a)).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0))
    {σ : ℝ} {u v w : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈
      envCubeHarmonic a ⟨m, 0⟩)
    (hv : ∀ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
      x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube → v x = u x)
    {δ₁ δ₂ δ₃ : ℝ}
    (h₁ : innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube w ≤
      innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube u + δ₁)
    (h₂ : innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube v ≤
      innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube w + δ₂)
    (h₃ : ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, (v x - w x) ^ 2 ≤ δ₃) :
    ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, (u x - w x) ^ 2 ≤
      2 * (P * ((δ₁ + δ₂) / (lam : ℝ))) + 2 * δ₃ := by
  set U : TriadicCube d := ⟨m, 0⟩
  set Q := U.toIntegerCube
  set C := crossingClusterVertices (openEdges a) U
  set uh := w
  set c := envCubeCond a U
  set u' : Vertex d → ℝ := fun x => if x ∈ C then u x else v x with hu'
  have hu'C : ∀ x ∈ C, u' x = u x := fun x hx => by simp only [hu', if_pos hx]
  have hE : innerEdgeEnergy c Q u' = innerEdgeEnergy c Q u := by
    unfold innerEdgeEnergy
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hc : c (x, j) = 0
    · rw [hc, zero_mul, zero_mul]
    · have hcl : x ∈ C ∧ x + unit j ∈ C := by
        by_contra h
        apply hc
        by_cases hxC : x ∈ C
        · exact envCubeCond_eq_zero_of_not_mem_right a (fun h' => h ⟨hxC, h'⟩)
        · exact envCubeCond_eq_zero_of_not_mem_left a hxC
      rw [hu'C _ hcl.1, hu'C _ hcl.2]
  have hharm : (fun x : ↥C => u' x) ∈ envCubeHarmonic a U := by
    have e : (fun x : ↥C => u' x) = fun x : ↥C => u x := funext fun x => hu'C x.1 x.2
    rw [e]
    exact hu
  have hlap : ∀ x ∈ cubeInterior Q, condLaplacian c u' x = 0 := fun x hx =>
    condLaplacian_envCubeCond_eq_zero hharm
      (Rigidity.Dirichlet.TriadicCube.isLatticeInterior_of_mem_cubeInterior hx)
  have hvu : ∀ x, x ∉ cubeInterior Q → v x = u' x := by
    intro x hx
    by_cases hxC : x ∈ C
    · rw [hu'C x hxC]
      exact hv x hxC hx
    · simp only [hu', if_neg hxC]
  set f : Vertex d → ℝ := fun x => v x - u' x with hf
  have hf0 : ∀ x, ¬(x ∈ C ∧ U.IsLatticeInterior x) → f x = 0 := by
    intro x hx
    simp only [hf]
    by_cases hxC : x ∈ C
    · have hxi : x ∉ cubeInterior Q := fun h =>
        hx ⟨hxC, Rigidity.Dirichlet.TriadicCube.isLatticeInterior_of_mem_cubeInterior h⟩
      rw [hvu x hxi, sub_self]
    · simp only [hu', if_neg hxC, sub_self]
  have hpoinc := hpoincare f hf0
  have hCQ : C ⊆ Q.vertices := Finset.filter_subset _ _
  have hedges : ∑ z ∈ C, ∑ j : Fin d,
      (if z + unit j ∈ C ∧ (openGraph (openEdges a)).Adj z (z + unit j) then
        (f (z + unit j) - f z) ^ 2
        else 0) =
      ∑ x ∈ Q.vertices, ∑ j : Fin d,
        (if innerCond c Q (x, j) = 0 then 0 else ((v - u') (x + unit j) - (v - u') x) ^ 2) := by
    rw [← Finset.sum_subset hCQ]
    · refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun j _ => ?_
      unfold innerCond
      by_cases h : z + unit j ∈ C ∧ (openGraph (openEdges a)).Adj z (z + unit j)
      · have hcz : c (z, j) ≠ 0 := by
          have hl : (lam : ℝ) ≤ c (z, j) := by
            show (lam : ℝ) ≤ envCubeCond a U (z, j)
            rw [envCubeCond_of_mem a hz h.1]
            exact lam_le_edgeConductance a h.2
          exact (lt_of_lt_of_le lam.2.1 hl).ne'
        rw [if_pos h, if_pos (hCQ h.1), if_neg hcz]
        rfl
      · rw [if_neg h]
        have hcz : c (z, j) = 0 := by
          by_cases h1 : z + unit j ∈ C
          · show envCubeCond a U (z, j) = 0
            rw [envCubeCond_of_mem a hz h1]
            exact edgeConductance_eq_zero_of_not_openAdj a (fun ho => h ⟨h1, ho⟩)
          · exact envCubeCond_eq_zero_of_not_mem_right a h1
        rw [hcz, ite_self, if_pos rfl]
    · intro x _ hxC
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcx : innerCond c Q (x, j) = 0 := by
        unfold innerCond
        split_ifs
        · exact envCubeCond_eq_zero_of_not_mem_left a hxC
        · rfl
      rw [if_pos hcx]
  rw [hedges] at hpoinc
  have hfin := sum_sq_sub_le_of_inner_energy_chain c (lam := (lam : ℝ)) lam.2.1
    (fun e => envCubeCond_eq_zero_or a U e) Q hlap hvu hP0
    (h₁.trans_eq (by rw [hE])) h₂ C hpoinc h₃
  calc ∑ x ∈ C, (u x - uh x) ^ 2 = ∑ x ∈ C, (u' x - uh x) ^ 2 :=
        Finset.sum_congr rfl fun x hx => by rw [hu'C x hx]
    _ ≤ _ := hfin
/-- **Armstrong and Dario, Proposition 6.1**, in every dimension, from the energy comparisons of
Lemmas 6.2 and 6.3 and the Poincaré inequality on the cluster. -/
theorem envCube_sum_sq_sub_uhom_le_of_poincare (hd : 0 < d) {a : Environment d lam} {P : ℝ}
    (hP0 : 0 ≤ P)
    (hP : PartitionEvent (openEdges a)) {m : ℕ}
    (hpoincare : ∀ f : Vertex d → ℝ,
      (∀ x, ¬(x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩ ∧
        (⟨m, 0⟩ : TriadicCube d).IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, f x ^ 2 ≤
        P * ∑ z ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩, ∑ j : Fin d,
          (if z + unit j ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩ ∧
            (openGraph (openEdges a)).Adj z (z + unit j) then
            (f (z + unit j) - f z) ^ 2 else 0))
    (hU : PartitionResolved (openEdges a) ⟨m, 0⟩) {σ : ℝ} {u : Vertex d → ℝ}
    (hu : (fun x : ↥(crossingClusterVertices (openEdges a) ⟨m, 0⟩) => u x) ∈
      envCubeHarmonic a ⟨m, 0⟩)
    {v : Vertex d → ℝ}
    (hv : ∀ x, x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube →
      v x = dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u) x)
    {δ₁ δ₂ δ₃ : ℝ}
    (h₁ : innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u)) ≤
      innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube u + δ₁)
    (h₂ : innerEdgeEnergy (envCubeCond a ⟨m, 0⟩) (⟨m, 0⟩ : TriadicCube d).toIntegerCube v ≤
      innerEdgeEnergy (constCond fun _ => σ) (⟨m, 0⟩ : TriadicCube d).toIntegerCube
        (dirichletSolution (constCond fun _ => σ)
          (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u)) + δ₂)
    (h₃ : ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
      (v x - dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u) x) ^ 2 ≤
      δ₃) :
    ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m, 0⟩,
      (u x - dirichletSolution (constCond fun _ => σ)
        (cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) (cubeDatum hd hP m hU u) x) ^ 2 ≤
      2 * (P * ((δ₁ + δ₂) / (lam : ℝ))) + 2 * δ₃ := by
  apply envCube_sum_sq_sub_comparison_le_of_poincare hP0 hpoincare hu ?_ h₁ h₂ h₃
  intro x hxC hx
  rw [hv x hx, dirichletSolution_eq_of_not_mem _ _ _ hx]
  unfold cubeDatum
  exact boundaryInterpolation_of_mem _ _ (Finset.mem_filter.2 ⟨hxC, hx⟩)

end Rigidity.Conductance
