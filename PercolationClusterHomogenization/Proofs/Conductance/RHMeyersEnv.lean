import PercolationClusterHomogenization.Proofs.Conductance.RHEventEnv
import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHMeyers

/-!
# The Meyers estimate above a partition of local reverse Hölder cubes, with conductances

The weighted version of `Proofs/Cluster/GeneralRHMeyers.lean`, Step 1 of the proof of
Proposition 3.8 of Armstrong and Dario. For an environment `a`, a finite set `U₀` of `ℤ^d` closed
under the open edges of `a` inside `3□` and a function `u` harmonic for `envLaplacian a` at the
points of `U₀ ∩ 3□` all of whose open edges stay in `U₀`, the reverse Hölder inequality of
`RHCubeEnv` on the children of a predecessor gives the reverse Hölder inequality on the predecessor
with constant `3^{d+1} max(1, A₀)` (`avg_clusterEnergy_le_of_rhCubeEnv`,
`avg_clusterEnergy_le_of_rhGoodLam`), and `meyers_triadic_uniform` gives the Meyers estimate with
`ε` and `t` depending only on `d` and `A₀` (`meyers_rh_uniform_env`).

The statements are the unit ones with the Laplacian `openLaplacian ω` replaced by
`envLaplacian a`, the configuration `ω` by `openEdges a`, and `rhGood A₀ ω` by
`rhGoodLam lam A₀ (openEdges a)`; the proofs are those of the unit file. The conductances enter
only through `A₀` (the constant of `RHCubeEnv`, `rhConst d CS CG / λ` by `rhCubeLam_of_scales`),
which is quantified before `ε`, `t`, `K` and `C` as in the unit statement. The lemmas
`mem_enl_of_near_cube`, `three_pow_rpow_succ_div` and `rpow_div_three_pow` of the unit file are
reused.
-/

namespace Rigidity.Conductance

open MeasureTheory LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.Section5
open scoped BigOperators Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The reverse Hölder inequality on a cube for the energy of a set closed under its open
edges**, with conductances: if `RHCubeEnv A₀ a k z` holds, a finite set `U₀` is closed under the
open edges inside the triple and `u` is `envLaplacian a`-harmonic at the points of `U₀` in the
triple whose open edges stay in `U₀`, then
`avg_□ E ≤ A₀ (avg_{3□} E^{d/(d+1)})^{(d+1)/d}`, `E = |∇u 1_{𝐚≠0}|²` on `U₀`. -/
theorem avg_clusterEnergy_le_of_rhCubeEnv {a : Environment d lam} {U₀ : Finset (Vertex d)}
    {u : Vertex d → ℝ} {A₀ : ℝ}
    (hA₀ : 0 ≤ A₀) {k : ℕ} {z : Vertex d}
    (hcl : ∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 k z → b ∈ U₀)
    (hu : ∀ p ∈ U₀, p ∈ enl 1 k z → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
      envLaplacian a u p = 0)
    (hRH : RHCubeEnv A₀ a k z) :
    avg (cube k z) (clusterEnergy (openEdges a) U₀ u) ≤
      A₀ * avg (enl 1 k z) (fun x => clusterEnergy (openEdges a) U₀ u x ^
        ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d) := by
  set C := U₀.filter (· ∈ enl 1 k z) with hC
  have hCsub : C ⊆ enl 1 k z := fun p ha => (Finset.mem_filter.1 ha).2
  have hCU : C ⊆ U₀ := Finset.filter_subset _ _
  have hclC : ∀ p ∈ C, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 k z → b ∈ C :=
    fun p ha b hadj hb => Finset.mem_filter.2 ⟨hcl p (hCU ha) b hadj hb, hb⟩
  have huC : ∀ p ∈ C, (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ C) → envLaplacian a u p = 0 :=
    fun p ha hall => hu p (hCU ha) (hCsub ha) fun b hb => hCU (hall b hb)
  have h1 := hRH C hCsub hclC u huC
  have heq : ∀ p ∈ cube k z,
      clusterEnergy (openEdges a) U₀ u p = clusterEnergy (openEdges a) C u p := by
    intro p ha
    have haE := cube_subset_enl 1 k z ha
    unfold clusterEnergy
    by_cases haU : p ∈ U₀
    · have haC : p ∈ C := Finset.mem_filter.2 ⟨haU, haE⟩
      rw [if_pos haU, if_pos haC]
      unfold clusterGradSq
      congr 2
      refine Finset.filter_congr fun b hb => ?_
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hb
      have hbE : b ∈ enl 1 k z := mem_enl_of_near_cube ha fun i => by
        rw [abs_sub_comm]; exact abs_sub_le_one_of_openGraph_adj hadj i
      constructor
      · intro hbU; exact Finset.mem_filter.2 ⟨hbU, hbE⟩
      · intro hbC; exact hCU hbC
    · have haC : p ∉ C := fun h => haU (hCU h)
      rw [if_neg haU, if_neg haC]
  have hle : ∀ p, clusterEnergy (openEdges a) C u p ≤ clusterEnergy (openEdges a) U₀ u p := by
    intro p
    unfold clusterEnergy
    by_cases haC : p ∈ C
    · rw [if_pos haC, if_pos (hCU haC)]
      exact clusterGradSq_le_of_subset (openEdges a) hCU u p
    · rw [if_neg haC]
      split_ifs
      · exact clusterGradSq_nonneg (openEdges a) U₀ u p
      · exact le_rfl
  have e1 : avg (cube k z) (clusterEnergy (openEdges a) U₀ u) =
      avg (cube k z) (clusterEnergy (openEdges a) C u) := by
    unfold avg
    rw [Finset.sum_congr rfl heq]
  rw [e1]
  refine h1.trans ?_
  have hθ : (0 : ℝ) ≤ (d : ℝ) / (d + 1) := by positivity
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by positivity)) hA₀
  · exact div_nonneg (Finset.sum_nonneg fun p _ =>
      Real.rpow_nonneg (clusterEnergy_nonneg (openEdges a) C u p) _) (Nat.cast_nonneg _)
  · unfold avg
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow (clusterEnergy_nonneg (openEdges a) C u p) (hle p) hθ

/-- **The reverse Hölder inequality on a predecessor** from the local family `rhGoodLam`, with
constant `3^{d+1} max(1, A₀)` (with conductances). -/
theorem avg_clusterEnergy_le_of_rhGoodLam (hd : 1 ≤ d) {a : Environment d lam}
    {U₀ : Finset (Vertex d)} {u : Vertex d → ℝ}
    {A₀ : ℝ} {k : ℕ} {y : Vertex d}
    (hcl : ∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 k y → b ∈ U₀)
    (hu : ∀ p ∈ U₀, p ∈ enl 1 k y → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
      envLaplacian a u p = 0)
    (hgood : (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) :
    avg (cube k y) (clusterEnergy (openEdges a) U₀ u) ≤
      3 ^ (d + 1) * max 1 A₀ * avg (enl 1 k y) (fun x => clusterEnergy (openEdges a) U₀ u x ^
        ((d : ℝ) / (d + 1))) ^ (((d : ℝ) + 1) / d) := by
  set G := clusterEnergy (openEdges a) U₀ u with hGdef
  have hG0 : ∀ x, 0 ≤ G x := fun x => clusterEnergy_nonneg _ _ _ x
  set θ : ℝ := (d : ℝ) / (d + 1) with hθ
  set ι : ℝ := ((d : ℝ) + 1) / d with hι
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hι0 : 0 ≤ ι := by rw [hι]; positivity
  have hM1 : (1 : ℝ) ≤ max 1 A₀ := le_max_left _ _
  have hD : (1 : ℝ) ≤ 3 ^ (d + 1) := one_le_pow₀ (by norm_num)
  have havg0 : 0 ≤ avg (enl 1 k y) (fun x => G x ^ θ) :=
    div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hG0 x) _) (Nat.cast_nonneg _)
  cases k with
  | zero =>
    rw [avg, cube_zero, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
    have hyE : y ∈ enl 1 0 y := cube_subset_enl 1 0 y (mem_cube_self 0 y)
    have hcard : ((enl 1 0 y).card : ℝ) = 3 ^ d := by rw [card_enl]; norm_num
    have hlow : G y ^ θ / 3 ^ d ≤ avg (enl 1 0 y) (fun x => G x ^ θ) := by
      rw [avg, hcard]
      exact div_le_div_of_nonneg_right (Finset.single_le_sum
        (f := fun x => G x ^ θ) (fun x _ => Real.rpow_nonneg (hG0 x) _) hyE) (by positivity)
    have h1 : G y / 3 ^ (d + 1) ≤ avg (enl 1 0 y) (fun x => G x ^ θ) ^ ι := by
      rw [← rpow_div_three_pow hd (G y) (hG0 y)]
      exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg (hG0 y) _) (by positivity)) hlow hι0
    have h2 : (0 : ℝ) ≤ avg (enl 1 0 y) (fun x => G x ^ θ) ^ ι := Real.rpow_nonneg havg0 _
    have h3 := mul_le_mul_of_nonneg_right hM1 h2
    rw [one_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 ^ (d + 1) by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 3 ^ (d + 1) by positivity)
    have h6 : (3 : ℝ) ^ (d + 1) * (G y / 3 ^ (d + 1)) = G y := by field_simp
    calc G y = 3 ^ (d + 1) * (G y / 3 ^ (d + 1)) := h6.symm
      _ ≤ _ := h4
      _ ≤ _ := h5
      _ = _ := by ring
  | succ k' =>
    have hsub : ∀ z ∈ cube (k' + 1) y, cube k' z ⊆ cube (k' + 1) y := fun z hz =>
      (cube_subset_succ k' z).trans (cube_eq_of_mem hz).le
    have henl : ∀ z ∈ cube (k' + 1) y, enl 1 k' z ⊆ enl 1 (k' + 1) y := fun z hz =>
      (enl_subset_enl (Nat.le_succ k') 1 z).trans (enl_eq_of_mem hz).le
    have hchild : ∀ z ∈ cube (k' + 1) y, avg (cube k' z) G ≤
        3 ^ (d + 1) * max 1 A₀ * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ) ^ ι := by
      intro z hz
      have hRH : RHCubeEnv (max 1 A₀) a k' z := by
        have h := rhGoodLam_env hgood k' rfl z (mem_triadicCube_idx_iff.2 hz)
        intro C hC hclC v hv
        refine (h C hC hclC v hv).trans ?_
        refine mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ?_ _)
        exact div_nonneg (Finset.sum_nonneg fun x _ =>
          Real.rpow_nonneg (clusterEnergy_nonneg _ _ _ x) _) (Nat.cast_nonneg _)
      have h1 := avg_clusterEnergy_le_of_rhCubeEnv (by positivity)
        (fun p ha b hadj hb => hcl p ha b hadj (henl z hz hb))
        (fun p ha haE hall => hu p ha (henl z hz haE) hall) hRH
      refine h1.trans ?_
      have hcard : ((enl 1 (k' + 1) y).card : ℝ) = 3 ^ d * (enl 1 k' z).card := by
        rw [card_enl, card_enl, ← mul_pow]
        ring
      have hpos : (0 : ℝ) < (enl 1 k' z).card := by rw [card_enl]; positivity
      have hav : avg (enl 1 k' z) (fun x => G x ^ θ) ≤
          3 ^ d * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ) := by
        rw [avg, avg, hcard, div_le_iff₀ hpos]
        have : ∑ x ∈ enl 1 k' z, G x ^ θ ≤ ∑ x ∈ enl 1 (k' + 1) y, G x ^ θ :=
          Finset.sum_le_sum_of_subset_of_nonneg (henl z hz)
            fun x _ _ => Real.rpow_nonneg (hG0 x) _
        have e : 3 ^ d * ((∑ x ∈ enl 1 (k' + 1) y, G x ^ θ) / (3 ^ d * (enl 1 k' z).card)) *
            (enl 1 k' z).card = ∑ x ∈ enl 1 (k' + 1) y, G x ^ θ := by
          field_simp
        rw [e]
        exact this
      have h9 : ((3 : ℝ) ^ d * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ)) ^ ι =
          3 ^ (d + 1) * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ) ^ ι := by
        rw [Real.mul_rpow (by positivity) havg0, hι, three_pow_rpow_succ_div hd]
      calc max 1 A₀ * avg (enl 1 k' z) (fun x => G x ^ θ) ^ ι
          ≤ max 1 A₀ * (3 ^ d * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ)) ^ ι :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg
              fun x _ => Real.rpow_nonneg (hG0 x) _) (Nat.cast_nonneg _)) hav hι0) (by positivity)
        _ = 3 ^ (d + 1) * max 1 A₀ * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ) ^ ι := by
            rw [h9]; ring
    have hpos : (0 : ℝ) < (cube (k' + 1) y).card := card_cube_pos _ _
    rw [avg, sum_eq_sum_cube_avg hsub G, div_le_iff₀ hpos]
    calc ∑ z ∈ cube (k' + 1) y, (∑ x ∈ cube k' z, G x) / (cube k' z).card
        ≤ ∑ _z ∈ cube (k' + 1) y,
            3 ^ (d + 1) * max 1 A₀ * avg (enl 1 (k' + 1) y) (fun x => G x ^ θ) ^ ι :=
          Finset.sum_le_sum fun z hz => hchild z hz
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **The Meyers estimate above a partition of local reverse Hölder cubes, with `ε` and `t` chosen
before the moment bound** (Armstrong and Dario, Proposition 3.8, deterministic part, with
conductances): for an environment `a`, a finite set `U₀` closed under the open edges of `a` inside
`3□ = enl 1 n x₀` and `u` harmonic for `envLaplacian a` at the points of `U₀ ∩ 3□` all of whose
open edges stay in `U₀`, if the cells `cube (s x) x` have comparable neighbours, tile `3□`, their
predecessors inside `3□` are in `rhGoodLam lam A₀ (openEdges a)` and
`∑_{x ∈ □} (3^{s(x)})^t ≤ K |□|`, then `avg_□ E^{1+ε/2} ≤ C (avg_{3□} E)^{1+ε/2}`,
`E = |∇u 1_{𝐚≠0}|²` on `U₀`. The numbers `ε`, `t` depend only on `d` and `A₀`. -/
theorem meyers_rh_uniform_env (hd : 1 ≤ d) (lam : Set.Ioc (0 : ℝ) 1) (A₀ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℝ, 0 < t ∧ ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (n : ℕ)
        (x₀ : Vertex d) (s : Vertex d → ℕ),
        (∀ p ∈ U₀, ∀ b, (openGraph (openEdges a)).Adj p b → b ∈ enl 1 n x₀ → b ∈ U₀) →
        (∀ p ∈ U₀, p ∈ enl 1 n x₀ → (∀ b, (openGraph (openEdges a)).Adj p b → b ∈ U₀) →
          envLaplacian a u p = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGoodLam lam A₀ (openEdges a)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ t ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2) := by
  have hA : (1 : ℝ) ≤ 3 ^ (d + 1) * max 1 A₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
  obtain ⟨ε, hε, t, ht, hM⟩ := meyers_triadic_uniform hd hA
  refine ⟨ε, hε, t, ht, fun K hK => ?_⟩
  obtain ⟨C, hC, hMK⟩ := hM K hK
  refine ⟨C, hC, ?_⟩
  intro a U₀ u n x₀ s hcl hu hcell hnb hΩ hcubes hmom
  refine hMK n x₀ _ s (fun x => clusterEnergy_nonneg _ _ _ x) hcell hnb hΩ
    (fun k y hk hsub => ?_) hmom
  exact avg_clusterEnergy_le_of_rhGoodLam hd (fun p ha b hadj hb => hcl p ha b hadj (hsub hb))
    (fun p ha haE hall => hu p ha (hsub haE) hall) (hcubes k y hk hsub)

end Rigidity.Conductance
