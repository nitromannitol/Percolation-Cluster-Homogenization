import PercolationClusterHomogenization.Proofs.Conductance.ReverseHolderEnv
import PercolationClusterHomogenization.Proofs.Cluster.MeyersPartitionBox

/-!
# The Meyers estimate on clusters and on the partition into good cubes with conductances

The weighted versions of the deterministic Meyers estimate of Armstrong and Dario,
Proposition 3.8: `reverse_holder_clusterEnergy_local` and `meyers_cluster_of_local`
(`Proofs/Cluster/MeyersPlanarBox.lean`) and `partition_meyers`
(`Proofs/Cluster/MeyersPartitionBox.lean`). The open edges are those of an environment `a` with
conductances in `{0} ∪ [λ, 1]`, `u` is harmonic for `envLaplacian a`, and the energy density
`clusterEnergy` of the open graph, the partition event, the cells, the Sobolev inequality on the
clusters `partitionBoxCluster` and the reach moments do not involve the conductances and are used
as they are.

The reverse Hölder inequality of `reverse_holder_env_triadic` carries the factor `λ⁻¹`, so the
constant `A₀ = max 1 (8d C_S C_G^{2/((d+2) 2_*)} 3^{d+2})` of the unit statements, which the
Gehring theorem `meyers_triadic` turns into `ε`, `t` and `C`, becomes
`A₀ = max 1 (8d C_S C_G^{2/((d+2) 2_*)} 3^{d+2} / λ)`. Hence the exponent `ε`, the moment exponent
`t` and the constant `C` depend on `(d, λ, C_S, C_G, K)` instead of `(d, C_S, C_G, K)`; as in the
unit statements they are chosen before the environment, the cube and the function. The non-local
statements `reverse_holder_clusterEnergy` and `meyers_cluster` are not repeated (they follow from
the local ones).
-/

namespace Rigidity.Conductance

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical ENNReal

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **The reverse Hölder inequality for the energy density, for functions harmonic near the
cube** (Armstrong–Dario, Lemma 3.6 with `s = d + 2`, in the form used by Proposition 3.8). As
`reverse_holder_clusterEnergy`, with `u` harmonic only at the vertices of `U₀ ∩ 3□'`: let
`U' ⊆ U₀ ∩ 3□'`, `□' = cube k y`, be closed under open edges inside `3□'` and contain `U₀ ∩ □'`,
with the Sobolev inequality and the moment bound `∑_{U'} size^{2d(d+2)} ≤ C_G |3□'|`. Then
`avg_{□'} E ≤ 8d C_S C_G^{2/((d+2) 2_*)} 3^{d+2} (avg_{3□'} E^{d/(d+1)})^{(d+1)/d}`. -/
theorem reverse_holder_clusterEnergy_env (a : Environment d lam) (hd : 0 < d)
    (U₀ : Finset (Vertex d)) (u : Vertex d → ℝ) (k : ℕ) (y : Vertex d)
    (hu : ∀ x ∈ U₀, x ∈ enl 1 k y → (∀ w, (openGraph (openEdges a)).Adj x w → w ∈ U₀) →
      envLaplacian a u x = 0) (U' : Finset (Vertex d)) (hU'enl : U' ⊆ enl 1 k y) (hU'U₀ : U' ⊆ U₀)
    (hclosed : ∀ z ∈ U', ∀ w, (openGraph (openEdges a)).Adj z w → w ∈ enl 1 k y → w ∈ U')
    (hcap : ∀ x ∈ U₀, x ∈ cube k y → x ∈ U') (size : Vertex d → ℝ) (hsize : ∀ x, 0 ≤ size x)
    {CS CG : ℝ} (hCS : 0 ≤ CS) (hCG : 0 ≤ CG) (hSob : ClusterSobolevTwo (openEdges a) U' size CS)
    (hgood : ∑ x ∈ U', size x ^ (2 * (d : ℝ) * (d + 2)) ≤ CG * (3 : ℝ) ^ ((k + 1) * d)) :
    avg (cube k y) (clusterEnergy (openEdges a) U₀ u) ≤
      8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) / (lam : ℝ) * (3 : ℝ) ^ (d + 2) *
        avg (enl 1 k y) (fun x => clusterEnergy (openEdges a) U₀ u x ^ ((d : ℝ) / (d + 1))) ^
          (((d : ℝ) + 1) / d) := by
  obtain ⟨hst, he1, he2⟩ := reverse_holder_exponents (d := d) hd
  set V := (cube k y).filter (· ∈ U₀) with hV
  have hVU' : V ⊆ U' := fun x hx => hcap x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx).1
  have hVcube : V ⊆ cube k y := Finset.filter_subset _ _
  have hu' : ∀ x ∈ U', (∀ w, (openGraph (openEdges a)).Adj x w → w ∈ U') → envLaplacian a u x = 0 :=
    fun x hx hall => hu x (hU'U₀ hx) (hU'enl hx) fun w hw => hU'U₀ (hall w hw)
  have hrh := reverse_holder_env_triadic a hd k y U' V hVU' hVcube hclosed size hsize hCS hCG hst
    hSob hgood u hu'
  rw [he1, he2] at hrh
  have hnbr : ∀ x ∈ V, ∀ w, (openGraph (openEdges a)).Adj x w → w ∈ U₀ → w ∈ U' := by
    intro x hx w hadj _
    refine hclosed x (hVU' hx) w hadj ?_
    have hxc := hVcube hx
    rw [cube, mem_box] at hxc
    rw [enl, mem_box]
    intro i
    have h1 := abs_sub_le_one_of_openGraph_adj hadj i
    have h2 : halfSide (k + 1) = 3 * halfSide k + 1 := rfl
    have h3 := halfSide_nonneg k
    have h4 := abs_sub_le (w i) (x i) (center k y i)
    rw [abs_sub_comm (w i) (x i)] at h4
    linarith [hxc i]
  have hL : ∑ x ∈ cube k y, clusterEnergy (openEdges a) U₀ u x =
      ∑ x ∈ V, clusterGradSq (openEdges a) U' u x := by
    rw [hV, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold clusterEnergy
    split_ifs with h
    · exact (clusterGradSq_eq_of_subset (openEdges a) hU'U₀ u
        (hnbr x (Finset.mem_filter.mpr ⟨hx, h⟩))).symm
    · rfl
  set θ : ℝ := (d : ℝ) / (d + 1) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hR : ∑ x ∈ U', clusterGradSq (openEdges a) U' u x ^ θ ≤
      ∑ x ∈ enl 1 k y, clusterEnergy (openEdges a) U₀ u x ^ θ := by
    calc ∑ x ∈ U', clusterGradSq (openEdges a) U' u x ^ θ
        ≤ ∑ x ∈ U', clusterEnergy (openEdges a) U₀ u x ^ θ := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h1 : clusterEnergy (openEdges a) U₀ u x = clusterGradSq (openEdges a) U₀ u x := by
            unfold clusterEnergy
            rw [if_pos (hU'U₀ hx)]
          rw [h1]
          exact Real.rpow_le_rpow (clusterGradSq_nonneg (openEdges a) U' u x)
            (clusterGradSq_le_of_subset (openEdges a) hU'U₀ u x) hθ0
      _ ≤ ∑ x ∈ enl 1 k y, clusterEnergy (openEdges a) U₀ u x ^ θ :=
          Finset.sum_le_sum_of_subset_of_nonneg hU'enl fun x _ _ =>
            Real.rpow_nonneg (clusterEnergy_nonneg (openEdges a) U₀ u x) _
  have hcube : ((cube k y).card : ℝ) = (3 : ℝ) ^ (k * d) := by rw [card_cube, pow_mul]
  have henl : ((enl 1 k y).card : ℝ) = (3 : ℝ) ^ ((k + 1) * d) := by rw [card_enl, pow_mul]
  have hexp : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
  have hC : 0 ≤ 8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) / (lam : ℝ) *
      (3 : ℝ) ^ (d + 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hCS)
      (Real.rpow_nonneg hCG _)) lam.2.1.le) (by positivity)
  calc avg (cube k y) (clusterEnergy (openEdges a) U₀ u)
      = (1 / (3 : ℝ) ^ (k * d)) * ∑ x ∈ V, clusterGradSq (openEdges a) U' u x := by
        rw [avg, hL, hcube]
        ring
    _ ≤ 8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) / (lam : ℝ) *
          (3 : ℝ) ^ (d + 2) *
          ((1 / (3 : ℝ) ^ ((k + 1) * d)) * ∑ x ∈ U', clusterGradSq (openEdges a) U' u x ^ θ) ^
            (((d : ℝ) + 1) / d) := hrh
    _ ≤ 8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) / (lam : ℝ) *
          (3 : ℝ) ^ (d + 2) *
          avg (enl 1 k y) (fun x => clusterEnergy (openEdges a) U₀ u x ^ θ) ^
            (((d : ℝ) + 1) / d) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hexp) hC
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
            Real.rpow_nonneg (clusterGradSq_nonneg (openEdges a) U' u x) _)
        · rw [avg, henl, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hR (by positivity)

/-- **The Meyers estimate on a cluster with a weight for each cube** (Armstrong–Dario,
Proposition 3.8, deterministic part, with the Sobolev inequality of Proposition 3.4 as
hypothesis). As `meyers_cluster`, with `u` harmonic only at the vertices of `U₀ ∩ 3□`, and with
the weight `size` of the Sobolev inequality and of the moment bound chosen for each cube `□'`. -/
theorem meyers_cluster_env (hd : 1 ≤ d) {CS CG K : ℝ} (hCS : 0 ≤ CS) (hCG : 0 ≤ CG)
    (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (n : ℕ) (x₀ : Vertex d) (U₀ : Finset (Vertex d))
        (u : Vertex d → ℝ) (s : Vertex d → ℕ),
        (∀ x ∈ U₀, x ∈ enl 1 n x₀ → (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U₀) →
          envLaplacian a u x = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          ∃ (U' : Finset (Vertex d)) (size : Vertex d → ℝ), (∀ x, 0 ≤ size x) ∧
            U' ⊆ enl 1 k y ∧ U' ⊆ U₀ ∧
            (∀ z ∈ U', ∀ w, (openGraph (openEdges a)).Adj z w → w ∈ enl 1 k y → w ∈ U') ∧
            (∀ x ∈ U₀, x ∈ cube k y → x ∈ U') ∧ ClusterSobolevTwo (openEdges a) U' size CS ∧
            ∑ x ∈ U', size x ^ (2 * (d : ℝ) * (d + 2)) ≤ CG * (3 : ℝ) ^ ((k + 1) * d)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ t ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x => clusterEnergy (openEdges a) U₀ u x ^ (1 + ε / 2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) U₀ u) ^ (1 + ε / 2) := by
  set A₀ : ℝ := max 1 (8 * d * CS * CG ^ (2 / (((d : ℝ) + 2) * lowerSobolevTwo d)) /
    (lam : ℝ) * (3 : ℝ) ^ (d + 2)) with hA₀
  obtain ⟨ε, hε, t, ht, C, hC, hM⟩ := meyers_triadic (d := d) hd (le_max_left 1 _) hK (A₀ := A₀)
  refine ⟨ε, hε, t, ht, C, hC, ?_⟩
  intro a n x₀ U₀ u s hu hcell hnb hΩ hcubes hmom
  refine hM n x₀ (clusterEnergy (openEdges a) U₀ u) s (clusterEnergy_nonneg (openEdges a) U₀ u)
      hcell hnb hΩ ?_ hmom
  intro k y hk hsub
  obtain ⟨U', size, hsize, h1, h2, h3, h4, h5, h6⟩ := hcubes k y hk hsub
  have hrh := reverse_holder_clusterEnergy_env a (by omega) U₀ u k y
    (fun x hx hxe hall => hu x hx (hsub hxe) hall) U' h1 h2 h3 h4 size hsize hCS hCG h5 h6
  refine hrh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ?_ _))
  exact div_nonneg (Finset.sum_nonneg fun x _ =>
    Real.rpow_nonneg (clusterEnergy_nonneg (openEdges a) U₀ u x) _) (Nat.cast_nonneg _)

/-- **The Meyers estimate on the crossing clusters of the partition into good cubes**
(Armstrong–Dario, Proposition 3.8, deterministic part, in every dimension `d ≥ 2`, with the
Sobolev inequality of Proposition 3.4 on the clusters of the triples `3□'` proved). For constants
`C_G, K ≥ 0` there are `ε > 0`, `t > 0` and `C < ∞` with the following property. On the partition
event, let `V` be a resolved triadic cube containing `3□ = enl 1 n x₀`, `u` harmonic at the vertices
of `𝒞_*(V) ∩ 3□` whose open neighbours lie in `𝒞_*(V)`, the cells `cube (s x) x` of a partition of
`ℤᵈ` have comparable neighbours and tile `3□`, with `∑_{x ∈ □} (3^{s(x)})^t ≤ K |□|`, and let every
triadic cube `□' = cube k y` containing a cell with `3□' ⊆ 3□` have partition cubes of scale less
than `k` at the vertices of `3□'` and `∑_{z ∈ 3□'} partitionReach(z)^{2d(d+2)} ≤ C_G |3□'|`. Then,
with `E = |∇u 1_{𝐚≠0}|²` on `𝒞_*(V)` (zero outside), `avg_□ E^{1+ε/2} ≤ C (avg_{3□} E)^{1+ε/2}`. -/
theorem partition_meyers_env (hd : 2 ≤ d) {CG K : ℝ} (hCG : 0 ≤ CG) (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℝ, 0 < t ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Environment d lam) (_ : PartitionEvent (openEdges a)) (V : TriadicCube d)
        (_ : PartitionResolved (openEdges a) V) (n : ℕ) (x₀ : Vertex d) (u : Vertex d → ℝ)
        (s : Vertex d → ℕ),
        (↑(enl 1 n x₀) : Set (Vertex d)) ⊆ V.vertices →
        (∀ x ∈ crossingClusterVertices (openEdges a) V, x ∈ enl 1 n x₀ →
          (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ crossingClusterVertices (openEdges a) V) →
            envLaplacian a u x = 0) →
        (∀ x, ∀ z ∈ cube (s x) x, s z = s x) →
        (∀ x y, supDist x y ≤ 1 → s y ≤ s x + 1) →
        (∀ z ∈ enl 1 n x₀, cube (s z) z ⊆ enl 1 n x₀) →
        (∀ k y, s y ≤ k → enl 1 k y ⊆ enl 1 n x₀ →
          (∀ z ∈ enl 1 k y, (partitionCube (openEdges a) z).scale + 1 ≤ k) ∧
            ∑ z ∈ enl 1 k y, partitionReach (openEdges a) z ^ (2 * d * (d + 2)) ≤
              ENNReal.ofReal CG * 3 ^ ((k + 1) * d)) →
        ∑ x ∈ cube n x₀, ((3 : ℝ) ^ s x) ^ t ≤ K * (cube n x₀).card →
        avg (cube n x₀) (fun x =>
            clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a) V) u x ^ (1 + ε /
                2)) ≤
          C * avg (enl 1 n x₀) (clusterEnergy (openEdges a) (crossingClusterVertices (openEdges a)
              V) u) ^ (1 + ε / 2) := by
  have hd0 : 0 < d := by omega
  obtain ⟨K₀, hK₀, hSobK⟩ := exists_clusterSobolevTwo_box hd
  obtain ⟨ε, hε, t, ht, C, hC, hM⟩ := meyers_cluster_env (d := d) (by omega) hK₀ hCG hK
  refine ⟨ε, hε, t, ht, C, hC, ?_⟩
  intro a hP V hV n x₀ u s hVsub hu hcell hnb hΩ hcubes hmom
  refine hM a n x₀ (crossingClusterVertices (openEdges a) V) u s hu hcell hnb hΩ
    (fun k y hk hsub => ?_) hmom
  obtain ⟨hres, hreach⟩ := hcubes k y hk hsub
  have hBr := partitionBoxResolved_enlSquare hP hres
  set B := enlSquare k y with hBdef
  have hBpos : 0 < B.size := by
    change 0 < 3 ^ (k + 1)
    positivity
  set U' := partitionBoxCluster (openEdges a) B with hU'def
  set P := partitionBoxCoarseData hd0 hP B hBr with hPdef
  set size : Vertex d → ℝ := fun z => (3 : ℝ) ^ P.reachScale z with hsizedef
  have hU'E : ∀ z ∈ U', z ∈ enl 1 k y := fun z hz =>
    mem_enlSquare_vertices.1 (Finset.mem_filter.1 hz).1
  have hBV : (↑B.vertices : Set (Vertex d)) ⊆ V.vertices := fun z hz =>
    hVsub (Finset.mem_coe.2 (hsub (mem_enlSquare_vertices.1 (Finset.mem_coe.1 hz))))
  -- the moment bound
  have hN : (2 * (d : ℝ) * ((d : ℝ) + 2)) = ((2 * d * (d + 2) : ℕ) : ℝ) := by push_cast; ring
  have hmomR : ∑ z ∈ U', size z ^ (2 * (d : ℝ) * ((d : ℝ) + 2)) ≤ CG * (3 : ℝ) ^ ((k + 1) * d) := by
    have hterm : ∀ z ∈ U', ENNReal.ofReal (size z ^ (2 * (d : ℝ) * ((d : ℝ) + 2))) ≤
        partitionReach (openEdges a) z ^ (2 * d * (d + 2)) := by
      intro z hz
      rw [hN, Real.rpow_natCast, hsizedef, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      exact pow_le_pow_left₀ zero_le (three_pow_reachScale_le_partitionReach_box hd0 hP hBr hz) _
    have hsum : ENNReal.ofReal (∑ z ∈ U', size z ^ (2 * (d : ℝ) * ((d : ℝ) + 2))) ≤
        ENNReal.ofReal (CG * (3 : ℝ) ^ ((k + 1) * d)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => Real.rpow_nonneg (by positivity) _]
      calc ∑ z ∈ U', ENNReal.ofReal (size z ^ (2 * (d : ℝ) * ((d : ℝ) + 2)))
          ≤ ∑ z ∈ U', partitionReach (openEdges a) z ^ (2 * d * (d + 2)) := Finset.sum_le_sum hterm
        _ ≤ ∑ z ∈ enl 1 k y, partitionReach (openEdges a) z ^ (2 * d * (d + 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hU'E fun _ _ _ => zero_le
        _ ≤ ENNReal.ofReal CG * 3 ^ ((k + 1) * d) := hreach
        _ = ENNReal.ofReal (CG * (3 : ℝ) ^ ((k + 1) * d)) := by
            rw [ENNReal.ofReal_mul hCG, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
  refine ⟨U', size, fun z => by positivity, hU'E, ?_, ?_, ?_, ?_, ?_⟩
  · exact partitionBoxCluster_subset_crossingClusterVertices hd0 hP hBr hV hBV
  · intro z hz w hadj hw
    exact mem_partitionBoxCluster_of_adj hd0 hP hBr hz hadj (mem_enlSquare_vertices.2 hw)
  · exact fun x hx hxc => mem_partitionBoxCluster_of_mem_cube hd0 hP hV hres hx hxc
  · exact hSobK (openEdges a) hP B hBpos hBr
  · exact hmomR

end Rigidity.Conductance
