import PercolationClusterHomogenization.Proofs.Conductance.CaccioppoliEnv
import PercolationClusterHomogenization.Proofs.Cluster.ReverseHolderPartition

/-!
# The reverse Hölder inequality on clusters with conductances, deterministic part

The weighted versions of `reverse_holder_of_sobolev` (`Proofs/Cluster/ReverseHolder.lean`),
`reverse_holder_triadic` (`ReverseHolderCube.lean`) and `reverse_holder_partition`,
`reverse_holder_partition_cube` (`ReverseHolderPartition.lean`), Lemma 3.6 of Armstrong and
Dario. The functions `u` are harmonic for the open edges with the conductances of an environment
`a` in `{0} ∪ [λ, 1]` (`envLaplacian`). The proofs are those of the unit statements with the
Caccioppoli inequality `caccioppoli_env`, whose constant `8d/r²` becomes `8d/(λ r²)`: in every
conclusion the constant `8d C_S C_G^{2/(s 2_*)} K` of the unit statement is divided by `λ`. The
Sobolev inequality `ClusterSobolevTwo`, the cell sizes and the volume relation do not involve the
conductances and are used as they are (`triadic_volume_relation`, `le_supDist_of_exit`,
`mem_crossingCluster_of_adj`, `reverse_holder_exponents`). The partition statements keep the
quantification of the unit ones over the open edges `openEdges a` and the partition event.
-/

open LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster
open scoped BigOperators Classical

namespace Rigidity.Conductance

variable {d : ℕ} {lam : Set.Ioc (0 : ℝ) 1}

/-- **Reverse Hölder inequality on a cluster with conductances** (Armstrong–Dario, Lemma 3.6,
deterministic part): the statement of `reverse_holder_of_sobolev` for the open edges of `a` and
`u` harmonic for `envLaplacian a`, with the constant divided by `λ`. -/
theorem reverse_holder_env (a : Environment d lam) (hd : 0 < d) (U V : Finset (Vertex d))
    (hVU : V ⊆ U) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x ∈ V, ∀ z ∈ U, (∃ y, (openGraph (openEdges a)).Adj z y ∧ y ∉ U) →
      r ≤ supDist x z)
    (size : Vertex d → ℝ) (hsize : ∀ x, 0 ≤ size x) {CS CG s t N N' K : ℝ}
    (hCS : 0 ≤ CS) (hCG : 0 ≤ CG) (hst : s.HolderConjugate t) (hN : 0 < N) (hN' : 0 < N')
    (hSob : ClusterSobolevTwo (openEdges a) U size CS)
    (hgood : ∑ x ∈ U, size x ^ (2 * (d : ℝ) * s) ≤ CG * N)
    (hvol : N ^ (2 / lowerSobolevTwo d) ≤ K * N' * r ^ 2) (u : Vertex d → ℝ)
    (hu : ∀ x ∈ U, (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U) → envLaplacian a u x = 0) :
    (1 / N') * ∑ x ∈ V, clusterGradSq (openEdges a) U u x ≤
      8 * d * CS * CG ^ (2 / (s * lowerSobolevTwo d)) / (lam : ℝ) * K *
        ((1 / N) * ∑ x ∈ U, clusterGradSq (openEdges a) U u x ^ (t * lowerSobolevTwo d / 2)) ^
          (2 / (t * lowerSobolevTwo d)) := by
  set q := lowerSobolevTwo d with hqdef
  have hq : 0 < q := lowerSobolevTwo_pos hd
  have hlam0 : (0 : ℝ) < lam := lam.2.1
  have hs := hst.pos
  have ht := hst.symm.pos
  set m0 : ℝ := (∑ x ∈ U, u x) / U.card with hm0
  set w : Vertex d → ℝ := fun y => u y - m0 with hw
  have hw0 : ∑ x ∈ U, w x = 0 := by
    simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · rw [hm0, mul_div_cancel₀ _ (by exact_mod_cast h0.ne')]
      ring
  have hgw : ∀ x, clusterGradSq (openEdges a) U w x = clusterGradSq (openEdges a) U u x :=
    fun x => clusterGradSq_sub_const (openEdges a) U u m0 x
  have hcac := caccioppoli_env a U V hVU hr hdist w fun x hx hall => by
    rw [hw, envLaplacian_sub_const]
    exact hu x hx hall
  simp only [hgw] at hcac
  have hcac' : ∑ x ∈ V, clusterGradSq (openEdges a) U u x ≤
      8 * d / ((lam : ℝ) * r ^ 2) * ∑ x ∈ U, w x ^ 2 :=
    hcac.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun x _ _ => sq_nonneg _) (by positivity))
  have hsob := hSob w hw0
  simp only [hgw] at hsob
  -- Hölder's inequality, point by point
  set g : Vertex d → ℝ := fun x => clusterGradSq (openEdges a) U u x ^ (q / 2) with hg
  set X : ℝ := ∑ x ∈ U, size x ^ (2 * (d : ℝ)) * g x with hX
  set Y : ℝ := ∑ x ∈ U, clusterGradSq (openEdges a) U u x ^ (t * q / 2) with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hsize x) _)
      (Real.rpow_nonneg (clusterGradSq_nonneg (openEdges a) U u x) _)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun x _ =>
    Real.rpow_nonneg (clusterGradSq_nonneg (openEdges a) U u x) _
  have hHold : X ≤ (CG * N) ^ (1 / s) * Y ^ (1 / t) := by
    have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg U hst
      (f := fun x => size x ^ (2 * (d : ℝ))) (g := g)
      (fun x _ => Real.rpow_nonneg (hsize x) _)
      (fun x _ => Real.rpow_nonneg (clusterGradSq_nonneg (openEdges a) U u x) _)
    have h2 : ∑ x ∈ U, (size x ^ (2 * (d : ℝ))) ^ s = ∑ x ∈ U, size x ^ (2 * (d : ℝ) * s) :=
      Finset.sum_congr rfl fun x _ => (Real.rpow_mul (hsize x) _ _).symm
    have h3 : ∑ x ∈ U, g x ^ t = Y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hg, ← Real.rpow_mul (clusterGradSq_nonneg (openEdges a) U u x)]
      congr 1
      ring
    rw [h2, h3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY0 _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hsize x) _) hgood
      (by positivity)
  have hHoldPow : X ^ (2 / q) ≤
      CG ^ (2 / (s * q)) * N ^ (2 / (s * q)) * Y ^ (2 / (t * q)) := by
    have h1 := Real.rpow_le_rpow hX0 hHold (by positivity : (0 : ℝ) ≤ 2 / q)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hY0 _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hY0,
      Real.mul_rpow hCG hN.le] at h1
    have e1 : 1 / s * (2 / q) = 2 / (s * q) := by ring
    have e2 : 1 / t * (2 / q) = 2 / (t * q) := by ring
    rw [e1, e2] at h1
    exact h1
  -- assembling
  set E : ℝ := N ^ (2 / (s * q)) with hE
  set F : ℝ := N ^ (2 / (t * q)) with hF
  have hFpos : 0 < F := Real.rpow_pos_of_pos hN _
  have hEF : E * F ≤ K * N' * r ^ 2 := by
    rw [hE, hF, ← Real.rpow_add hN]
    have hsum : 2 / (s * q) + 2 / (t * q) = 2 / q := by
      have h1 := hst.inv_add_inv_eq_one
      calc 2 / (s * q) + 2 / (t * q) = 2 / q * (s⁻¹ + t⁻¹) := by
            field_simp
        _ = 2 / q := by rw [h1, mul_one]
    rw [hsum]
    exact hvol
  set P : ℝ := 8 * d * CS * CG ^ (2 / (s * q)) / lam with hP
  have hP0 : 0 ≤ P := by positivity
  have hZ0 : 0 ≤ Y ^ (2 / (t * q)) := Real.rpow_nonneg hY0 _
  have hV : ∑ x ∈ V, clusterGradSq (openEdges a) U u x ≤ P * (E * Y ^ (2 / (t * q))) / r ^ 2 := by
    have h1 : ∑ x ∈ V, clusterGradSq (openEdges a) U u x ≤
        8 * d / ((lam : ℝ) * r ^ 2) * (CS * X ^ (2 / q)) :=
      hcac'.trans (mul_le_mul_of_nonneg_left hsob (by positivity))
    have h2 : 8 * d / ((lam : ℝ) * r ^ 2) * (CS * X ^ (2 / q)) ≤
        8 * d / ((lam : ℝ) * r ^ 2) * (CS * (CG ^ (2 / (s * q)) * E * Y ^ (2 / (t * q)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHoldPow hCS) (by positivity)
    refine (h1.trans h2).trans_eq ?_
    rw [hP]
    ring
  have hRHS : ((1 / N) * Y) ^ (2 / (t * q)) = F⁻¹ * Y ^ (2 / (t * q)) := by
    rw [Real.mul_rpow (by positivity) hY0, one_div, Real.inv_rpow hN.le]
  rw [hRHS]
  have hkey : E / (N' * r ^ 2) ≤ K * F⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc E = E * F * F⁻¹ := by field_simp
      _ ≤ K * N' * r ^ 2 * F⁻¹ := mul_le_mul_of_nonneg_right hEF (inv_nonneg.mpr hFpos.le)
      _ = K * F⁻¹ * (N' * r ^ 2) := by ring
  calc (1 / N') * ∑ x ∈ V, clusterGradSq (openEdges a) U u x
      ≤ (1 / N') * (P * (E * Y ^ (2 / (t * q))) / r ^ 2) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = P * Y ^ (2 / (t * q)) * (E / (N' * r ^ 2)) := by
        field_simp
    _ ≤ P * Y ^ (2 / (t * q)) * (K * F⁻¹) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hP0 hZ0)
    _ = P * K * (F⁻¹ * Y ^ (2 / (t * q))) := by ring

/-- **Reverse Hölder inequality on triadic cubes with conductances** (Armstrong–Dario, Lemma 3.6,
deterministic part): `reverse_holder_triadic` with the constant divided by `λ`. -/
theorem reverse_holder_env_triadic (a : Environment d lam) (hd : 0 < d) (m : ℕ) (x₀ : Vertex d)
    (U V : Finset (Vertex d)) (hVU : V ⊆ U) (hV : V ⊆ cube m x₀)
    (hclosed : ∀ z ∈ U, ∀ y, (openGraph (openEdges a)).Adj z y → y ∈ enl 1 m x₀ → y ∈ U)
    (size : Vertex d → ℝ) (hsize : ∀ x, 0 ≤ size x) {CS CG s t : ℝ} (hCS : 0 ≤ CS) (hCG : 0 ≤ CG)
    (hst : s.HolderConjugate t) (hSob : ClusterSobolevTwo (openEdges a) U size CS)
    (hgood : ∑ x ∈ U, size x ^ (2 * (d : ℝ) * s) ≤ CG * (3 : ℝ) ^ ((m + 1) * d))
    (u : Vertex d → ℝ)
    (hu : ∀ x ∈ U, (∀ y, (openGraph (openEdges a)).Adj x y → y ∈ U) → envLaplacian a u x = 0) :
    (1 / (3 : ℝ) ^ (m * d)) * ∑ x ∈ V, clusterGradSq (openEdges a) U u x ≤
      8 * d * CS * CG ^ (2 / (s * lowerSobolevTwo d)) / (lam : ℝ) * (3 : ℝ) ^ (d + 2) *
        ((1 / (3 : ℝ) ^ ((m + 1) * d)) *
          ∑ x ∈ U, clusterGradSq (openEdges a) U u x ^ (t * lowerSobolevTwo d / 2)) ^
            (2 / (t * lowerSobolevTwo d)) := by
  refine reverse_holder_env a hd U V hVU (r := (3 : ℝ) ^ m) (by positivity)
    (fun x hx z hz hexit => le_supDist_of_exit (openEdges a) hclosed (hV hx) hz hexit) size hsize
    hCS hCG hst (by positivity) (by positivity) hSob hgood ?_ u hu
  rw [triadic_volume_relation hd m]

/-- **Reverse Hölder inequality on the crossing cluster of a resolved cube with conductances**
(Armstrong–Dario, Lemma 3.6, deterministic part): `reverse_holder_partition` with the constant
divided by `λ`; the constant `K` of the Sobolev inequality is that of the unit statement. -/
theorem reverse_holder_env_partition (hd : 2 ≤ d) {S : ℝ} (hS : 0 ≤ S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Environment d lam) (hP : PartitionEvent (openEdges a)) (m : ℕ)
      (hU : PartitionResolved (openEdges a) ⟨m + 1, 0⟩),
      LatticeSobolevOn (⟨m + 1, 0⟩ : TriadicCube d).toIntegerCube.vertices 2 (lowerSobolevTwo d) S →
      ∀ {CG s t : ℝ}, 0 ≤ CG → s.HolderConjugate t →
      ∑ z ∈ crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩,
          ((3 : ℝ) ^ (partitionCoarseData (by omega) hP ⟨m + 1, 0⟩ hU).reachScale z) ^
            (2 * (d : ℝ) * s) ≤ CG * (3 : ℝ) ^ ((m + 1) * d) →
      ∀ u : Vertex d → ℝ, (∀ x ∈ crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩,
          (∀ y, (openGraph (openEdges a)).Adj x y →
            y ∈ crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩) →
            envLaplacian a u x = 0) →
      (1 / (3 : ℝ) ^ (m * d)) * ∑ x ∈ (crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩).filter
          (· ∈ cube m (0 : Vertex d)),
          clusterGradSq (openEdges a) (crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩) u x ≤
        8 * d * K * CG ^ (2 / (s * lowerSobolevTwo d)) / (lam : ℝ) * (3 : ℝ) ^ (d + 2) *
          ((1 / (3 : ℝ) ^ ((m + 1) * d)) *
            ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩,
              clusterGradSq (openEdges a) (crossingClusterVertices (openEdges a) ⟨m + 1, 0⟩) u x ^
                (t * lowerSobolevTwo d / 2)) ^ (2 / (t * lowerSobolevTwo d)) := by
  obtain ⟨K, hK0, hK⟩ := clusterSobolevTwo_of_latticeSobolevOn (d := d) hd hS
  refine ⟨K, hK0, ?_⟩
  intro a hP m hU hLS CG s t hCG hst hgood u hu
  set Q : TriadicCube d := ⟨m + 1, 0⟩ with hQ
  set U := crossingClusterVertices (openEdges a) Q with hUdef
  have hclosed : ∀ z ∈ U, ∀ y, (openGraph (openEdges a)).Adj z y → y ∈ enl 1 m (0 : Vertex d) →
      y ∈ U := by
    intro z hz y hadj hy
    have hyQ : y ∈ Q.vertices := (triadicCube_vertices_eq_enl m y).mpr hy
    rw [hUdef, mem_crossingClusterVertices] at hz ⊢
    exact mem_crossingCluster_of_adj hz hadj hyQ
  exact reverse_holder_env_triadic a (by omega) m 0 U (U.filter (· ∈ cube m (0 : Vertex d)))
    (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2) hclosed _
    (fun z => by positivity) hK0 hCG hst (hK (openEdges a) hP Q hU hLS) hgood u hu

/-- **Reverse Hölder inequality on the crossing cluster of a resolved triadic cube with
conductances**: `reverse_holder_partition_cube` with the constant divided by `λ`, for every cube
`⟨m + 1, c⟩` and its central subcube `cube m (3^{m+1} c)`. -/
theorem reverse_holder_env_partition_cube (hd : 2 ≤ d) {S : ℝ} (hS : 0 ≤ S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Environment d lam) (hP : PartitionEvent (openEdges a)) (m : ℕ)
      (c : Vertex d) (hU : PartitionResolved (openEdges a) ⟨m + 1, c⟩),
      LatticeSobolevOn (⟨m + 1, c⟩ : TriadicCube d).toIntegerCube.vertices 2 (lowerSobolevTwo d) S →
      ∀ {CG s t : ℝ}, 0 ≤ CG → s.HolderConjugate t →
      ∑ z ∈ crossingClusterVertices (openEdges a) ⟨m + 1, c⟩,
          ((3 : ℝ) ^ (partitionCoarseData (by omega) hP ⟨m + 1, c⟩ hU).reachScale z) ^
            (2 * (d : ℝ) * s) ≤ CG * (3 : ℝ) ^ ((m + 1) * d) →
      ∀ u : Vertex d → ℝ, (∀ x ∈ crossingClusterVertices (openEdges a) ⟨m + 1, c⟩,
          (∀ y, (openGraph (openEdges a)).Adj x y →
            y ∈ crossingClusterVertices (openEdges a) ⟨m + 1, c⟩) →
            envLaplacian a u x = 0) →
      (1 / (3 : ℝ) ^ (m * d)) * ∑ x ∈ (crossingClusterVertices (openEdges a) ⟨m + 1, c⟩).filter
          (· ∈ cube m (centralPoint m c)),
          clusterGradSq (openEdges a) (crossingClusterVertices (openEdges a) ⟨m + 1, c⟩) u x ≤
        8 * d * K * CG ^ (2 / (s * lowerSobolevTwo d)) / (lam : ℝ) * (3 : ℝ) ^ (d + 2) *
          ((1 / (3 : ℝ) ^ ((m + 1) * d)) *
            ∑ x ∈ crossingClusterVertices (openEdges a) ⟨m + 1, c⟩,
              clusterGradSq (openEdges a) (crossingClusterVertices (openEdges a) ⟨m + 1, c⟩) u x ^
                (t * lowerSobolevTwo d / 2)) ^ (2 / (t * lowerSobolevTwo d)) := by
  obtain ⟨K, hK0, hK⟩ := clusterSobolevTwo_of_latticeSobolevOn (d := d) hd hS
  refine ⟨K, hK0, ?_⟩
  intro a hP m c hU hLS CG s t hCG hst hgood u hu
  set Q : TriadicCube d := ⟨m + 1, c⟩ with hQ
  set U := crossingClusterVertices (openEdges a) Q with hUdef
  have hclosed : ∀ z ∈ U, ∀ y, (openGraph (openEdges a)).Adj z y →
      y ∈ enl 1 m (centralPoint m c) → y ∈ U := by
    intro z hz y hadj hy
    have hyQ : y ∈ Q.vertices := (triadicCube_vertices_eq_enl_centralPoint m c y).mpr hy
    rw [hUdef, mem_crossingClusterVertices] at hz ⊢
    exact mem_crossingCluster_of_adj hz hadj hyQ
  exact reverse_holder_env_triadic a (by omega) m (centralPoint m c) U
    (U.filter (· ∈ cube m (centralPoint m c))) (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2) hclosed _ (fun z => by positivity) hK0 hCG hst
    (hK (openEdges a) hP Q hU hLS) hgood u hu

end Rigidity.Conductance
