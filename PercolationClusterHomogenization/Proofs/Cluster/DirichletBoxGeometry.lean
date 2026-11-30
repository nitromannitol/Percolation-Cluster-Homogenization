import PercolationClusterHomogenization.Proofs.Cluster.GeneralRHEvent
import PercolationClusterHomogenization.Proofs.Cluster.MeyersPartitionBox
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPoincareZero

/-!
# Triadic boxes at a crossing cluster boundary
-/

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- A crossing-cluster vertex in the middle of an enlarged box lies in the box cluster
when the partition cells are smaller than the base cube. -/
theorem mem_partitionBoxCluster_of_near_cube (hd : 0 < d) (hP : PartitionEvent ω) {k : ℕ}
    {y : Vertex d} {V : TriadicCube d} (hV : PartitionResolved ω V)
    (hres : ∀ z ∈ enl 1 k y, (partitionCube ω z).scale + 1 ≤ k) {x : Vertex d}
    (hx : x ∈ crossingClusterVertices ω V)
    (hxc : ∀ i : Fin d, |x i - center k y i| ≤ 2 * halfSide k) :
    x ∈ partitionBoxCluster ω (enlSquare k y) := by
  have hxE : x ∈ enl 1 k y := by
    rw [enl, mem_box]
    intro i
    have hhalf : halfSide (k + 1) = 3 * halfSide k + 1 := rfl
    linarith [hxc i, halfSide_nonneg k]
  have hxB := mem_enlSquare_vertices.2 hxE
  have hxC := mem_crossingClusterVertices.1 hx
  have hxV : x ∈ V.vertices := V.crossingCluster_subset ω hxC
  have h := reachable_partitionAnchor_of_mem_crossingCluster hd hP hxV (hV x hxV) hxC
  have hs := hres x hxE
  set Q := partitionCube ω x with hQ
  have hreg : Q.parent.vertices ∪ cubeAt x (3 ^ Q.scale - 1) ⊆
      ↑(enlSquare k y).vertices := by
    rintro z (hz | hz)
    · have hsub := TriadicCube.vertices_subset_of_mem_of_scale_le (R := ⟨k, idx k x⟩)
        (Q.vertices_subset_parent (mem_partitionCube hP x))
        (mem_triadicCube_idx_iff.2 (mem_cube_self k x)) (show Q.scale + 1 ≤ k from hs) hz
      exact mem_enlSquare_vertices.2 (cube_subset_enl_of_mem hxE (mem_triadicCube_idx_iff.1 hsub))
    · rw [Finset.mem_coe, mem_enlSquare_vertices, enl, mem_box]
      intro i
      have hhalf : halfSide (k + 1) = 3 * halfSide k + 1 := rfl
      have hcard := two_mul_halfSide_add_one k
      have hpow : (3 : ℤ) ^ (Q.scale + 1) ≤ 3 ^ k :=
        pow_le_pow_right₀ (by norm_num) (show Q.scale + 1 ≤ k from hs)
      rw [pow_succ] at hpow
      have hside : ((3 ^ Q.scale - 1 : ℕ) : ℤ) ≤ 3 ^ Q.scale := by
        exact_mod_cast Nat.sub_le (3 ^ Q.scale) 1
      calc |z i - center k y i| ≤ |z i - x i| + |x i - center k y i| := abs_sub_le _ _ _
        _ ≤ halfSide (k + 1) := by
          have hzx : |z i - x i| ≤ (3 : ℤ) ^ Q.scale := (hz i).trans hside
          linarith only [hzx, hxc i, hpow, hcard, hhalf, halfSide_nonneg k]
  refine mem_partitionBoxCluster.2 ⟨hxB, reachable_openIn_mono ?_ h⟩
  exact fun z hz => hreg hz.2

/-- Each vertex of an exterior set in cells of scale at most `k` can be assigned to a
cluster vertex outside `V`, with multiplicity at most `3 ^ (d * k)`. -/
theorem card_le_mul_card_partitionBoxCluster_sdiff_of_scale_le
    (hd : 0 < d) (hP : PartitionEvent ω) {B : IntegerCube d} (hB : PartitionBoxResolved ω B)
    {V : TriadicCube d} {S : Finset (Vertex d)} (hSB : S ⊆ B.vertices)
    (hOut : ∀ x ∈ S, x ∉ V.vertices) {k : ℕ} (hkV : k ≤ V.scale)
    (hk : ∀ x ∈ S, (partitionCube ω x).scale ≤ k) :
    S.card ≤ 3 ^ (d * k) * (partitionBoxCluster ω B \ V.toIntegerCube.vertices).card := by
  let f := partitionAnchor ω
  have himage : S.image f ⊆ partitionBoxCluster ω B \ V.toIntegerCube.vertices := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.mem_sdiff.2 ⟨partitionAnchor_mem_partitionBoxCluster hd hP hB (hSB hx), ?_⟩
    intro haV
    have hsub := TriadicCube.vertices_subset_of_mem_of_scale_le (partitionAnchor_mem hP x)
      ((V.mem_toIntegerCube_vertices _).1 haV) ((hk x hx).trans hkV)
    exact hOut x hx (hsub (mem_partitionCube hP x))
  have hfib : ∀ a ∈ S.image f, (S.filter fun x => f x = a).card ≤ 3 ^ (d * k) := by
    intro a ha
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 ha
    have hsub : S.filter (fun x => f x = f x₀) ⊆
        (partitionCube ω x₀).toIntegerCube.vertices := by
      intro x hx
      obtain ⟨-, hfx⟩ := Finset.mem_filter.1 hx
      have ha := partitionAnchor_mem hP x
      change partitionAnchor ω x = partitionAnchor ω x₀ at hfx
      rw [hfx] at ha
      have he := partitionCube_eq_of_mem hP ha
      rw [partitionCube_eq_of_mem hP (partitionAnchor_mem hP x₀)] at he
      rw [TriadicCube.mem_toIntegerCube_vertices, he]
      exact mem_partitionCube hP x
    refine (Finset.card_le_card hsub).trans ?_
    rw [IntegerCube.card_vertices_eq]
    change (3 ^ (partitionCube ω x₀).scale) ^ d ≤ 3 ^ (d * k)
    rw [← pow_mul, mul_comm (partitionCube ω x₀).scale d]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left d (hk x₀ hx₀))
  calc
    S.card = ∑ a ∈ S.image f, (S.filter fun x => f x = a).card := Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _a ∈ S.image f, 3 ^ (d * k) := Finset.sum_le_sum hfib
    _ = 3 ^ (d * k) * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card himage)

/-- A first moment of the partition sides controls the number of vertices in large cells
in any specified subregion. -/
theorem card_filter_partitionCube_scale_le (B S : Finset (Vertex d)) (hSB : S ⊆ B)
    {c K : ℝ} {k : ℕ} (hS : c * B.card ≤ S.card)
    (hMoment : ∑ x ∈ B, (3 : ℝ) ^ (partitionCube ω x).scale ≤ K * B.card)
    (hk : 2 * K ≤ c * 3 ^ k) :
    (c / 2) * B.card ≤ (S.filter fun x => (partitionCube ω x).scale ≤ k).card := by
  let T := S.filter fun x => (partitionCube ω x).scale ≤ k
  let W := S.filter fun x => ¬ (partitionCube ω x).scale ≤ k
  have hT : T.card + W.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) _
  have hW : (3 : ℝ) ^ k * W.card ≤ K * B.card := by
    calc
      _ = ∑ _x ∈ W, (3 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ W, (3 : ℝ) ^ (partitionCube ω x).scale := by
        apply sum_le_sum
        intro x hx
        exact pow_le_pow_right₀ (by norm_num)
          (Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.1 hx).2))
      _ ≤ ∑ x ∈ B, (3 : ℝ) ^ (partitionCube ω x).scale :=
        sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hSB) (fun _ _ _ => by positivity)
      _ ≤ _ := hMoment
  have hW' : (W.card : ℝ) ≤ (c / 2) * B.card := by
    have hP : 0 < (3 : ℝ) ^ k := by positivity
    apply le_of_mul_le_mul_left _ hP
    refine hW.trans ?_
    have hK : K ≤ (3 : ℝ) ^ k * (c / 2) := by linarith only [hk]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg B.card)
  have he : (T.card : ℝ) + W.card = S.card := by exact_mod_cast hT
  linarith only [hS, hW', he]

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical ENNReal

variable {d : ℕ} {ω : Configuration d}

/-- A cube of the exterior is covered by small partition cells in positive proportion.
Their anchors provide a positive proportion of exterior vertices in the box cluster. -/
theorem exterior_fraction_partitionBoxCluster (hd : 0 < d) (hP : PartitionEvent ω)
    {V : TriadicCube d} {k k₀ : ℕ} {y : Vertex d} (hscale : k ≤ V.scale)
    (hscale₀ : k₀ ≤ V.scale) (hB : PartitionBoxResolved ω (enlSquare k y))
    (hout : ∃ z ∈ enl 1 k y, z ∉ V.vertices) {CG : ℝ}
    (hMoment : ∑ x ∈ enl 1 k y, (3 : ℝ) ^ (partitionCube ω x).scale ≤ CG * (enl 1 k y).card)
    (hk₀ : 2 * CG ≤ (3 : ℝ)⁻¹ ^ d * 3 ^ k₀) :
    ((3 : ℝ)⁻¹ ^ d / (2 * (3 : ℝ) ^ (d * k₀))) * (partitionBoxCluster ω (enlSquare k y)).card ≤
      (partitionBoxCluster ω (enlSquare k y) \ V.toIntegerCube.vertices).card := by
  obtain ⟨z, hzB, hzV⟩ := hout
  let T := cube k z
  let B := enl 1 k y
  let D := partitionBoxCluster ω (enlSquare k y)
  let c : ℝ := (3 : ℝ)⁻¹ ^ d
  have hc : 0 < c := by dsimp [c]; positivity
  have hTB : T ⊆ B := cube_subset_enl_of_mem hzB
  have hT : c * B.card = T.card := by
    rw [show B = enl 1 k y from rfl, card_enl_eq, show T = cube k z from rfl, card_cube,
      card_cube, pow_one]
    dsimp only [c]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_pow, one_mul]
  have hOut : ∀ x ∈ T, x ∉ V.vertices := by
    intro x hx hxV
    have hxT := mem_triadicCube_idx_iff.2 hx
    have hzT := mem_triadicCube_idx_iff.2 (mem_cube_self k z)
    exact hzV (TriadicCube.vertices_subset_of_mem_of_scale_le hxT hxV hscale hzT)
  let S := T.filter fun x => (partitionCube ω x).scale ≤ k₀
  have hS : (c / 2) * B.card ≤ S.card :=
    card_filter_partitionCube_scale_le B T hTB hT.le hMoment hk₀
  have hSB : S ⊆ (enlSquare k y).vertices := fun x hx =>
    mem_enlSquare_vertices.2 (hTB ((mem_filter.1 hx).1))
  have hAnchor := card_le_mul_card_partitionBoxCluster_sdiff_of_scale_le hd hP hB hSB
    (fun x hx => hOut x (mem_filter.1 hx).1) hscale₀ (fun x hx => (mem_filter.1 hx).2)
  have hAnchor' : (S.card : ℝ) ≤ (3 : ℝ) ^ (d * k₀) *
      (D \ V.toIntegerCube.vertices).card := by exact_mod_cast hAnchor
  have hDB : (D.card : ℝ) ≤ B.card := by
    exact_mod_cast card_le_card (show D ⊆ B from fun x hx =>
      mem_enlSquare_vertices.1 (mem_filter.1 hx).1)
  have hPos : 0 < (3 : ℝ) ^ (d * k₀) := by positivity
  have hgoal := (mul_le_mul_of_nonneg_left hDB (div_nonneg hc.le two_pos.le)).trans (hS.trans hAnchor')
  have hdiv := (div_le_iff₀ hPos).2 (hgoal.trans_eq (mul_comm _ _))
  calc
    (c / (2 * (3 : ℝ) ^ (d * k₀))) * D.card =
        ((c / 2) * D.card) / (3 : ℝ) ^ (d * k₀) := by field_simp [hPos.ne']
    _ ≤ _ := hdiv

/-- The reach moment of the enlarged local box also controls the first moment of cell sides. -/
theorem sum_partition_side_le_of_reach_moment (hd : 0 < d) (hP : PartitionEvent ω)
    {k : ℕ} {y : Vertex d} {CG : ℝ} (hCG : 0 ≤ CG)
    (hMoment : ∑ z ∈ enl 1 k y, partitionReach ω z ^ (2 * d * (d + 2)) ≤
      ENNReal.ofReal CG * 3 ^ ((k + 1) * d)) :
    ∑ z ∈ enl 1 k y, (3 : ℝ) ^ (partitionCube ω z).scale ≤ CG * (enl 1 k y).card := by
  have he : 1 ≤ 2 * d * (d + 2) := by
    exact Nat.succ_le_of_lt (by positivity)
  have ht (z : Vertex d) :
      ENNReal.ofReal ((3 : ℝ) ^ (partitionCube ω z).scale) ≤ partitionReach ω z ^ (2 * d * (d + 2)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
    have hreach : (3 : ℝ≥0∞) ^ (partitionCube ω z).scale ≤ partitionReach ω z := by
      unfold partitionReach
      exact le_iSup₂_of_le (partitionCube ω z) ⟨(partitionCube_spec hP z).2,
        TriadicCube.cubeAt_subset_thicken (mem_partitionCube hP z) (k := 3) (r := 0)
          (by omega) (fun i => by simp)⟩ le_rfl
    have hR : 1 ≤ partitionReach ω z :=
      (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 3)).trans hreach
    exact hreach.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR he)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCG (Nat.cast_nonneg _))).1
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => by positivity)]
  calc
    _ ≤ ∑ z ∈ enl 1 k y, partitionReach ω z ^ (2 * d * (d + 2)) :=
      sum_le_sum fun z _ => ht z
    _ ≤ _ := hMoment
    _ = _ := by
      rw [card_enl, ← pow_mul, ENNReal.ofReal_mul hCG, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
        ENNReal.ofReal_ofNat]

end Rigidity.Proofs.Cluster

namespace Rigidity.Proofs.Cluster

open Finset LatticeProb.Percolation

variable {d : ℕ} {ω : Configuration d}

/-- A triadic cutoff equals one on the base cube. All nonzero sites and both ends of all
open edges on which it changes lie within twice the half-side of the base cube. -/
theorem exists_dirichlet_box_cutoff (k : ℕ) (hk : 1 ≤ k) (y : Vertex d) :
    ∃ η : Vertex d → ℝ, (∀ x, |η x| ≤ 1) ∧ (∀ x ∈ cube k y, η x = 1) ∧
      (∀ x, η x ≠ 0 → ∀ i : Fin d, |x i - center k y i| ≤ 2 * halfSide k) ∧
      (∀ x z, (openGraph ω).Adj x z → η x ≠ η z →
        ∀ i : Fin d, |x i - center k y i| ≤ 2 * halfSide k) ∧
      (∀ x z, (openGraph ω).Adj x z → |η x - η z| ≤ 1 / ((3 : ℝ) ^ k / 3)) := by
  let c := center k y
  let H : ℝ := halfSide k
  let r : ℝ := (3 : ℝ) ^ k / 3
  have hk' : (3 : ℝ) ≤ 3 ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk
  have hcard : 2 * H + 1 = (3 : ℝ) ^ k := by
    dsimp [H]
    exact_mod_cast two_mul_halfSide_add_one k
  have hr₁ : 1 ≤ r := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    (by simpa only [one_mul] using hk')
  have hr := zero_lt_one.trans_le hr₁
  have hrH : r ≤ H := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    (by linarith only [hk', hcard])
  let D (x : Vertex d) : ℝ := supDist x c
  let ρ (x : Vertex d) : ℝ := max (D x - H) 0
  let η (x : Vertex d) : ℝ := max (1 - ρ x / r) 0
  have hD (x : Vertex d) (i : Fin d) : ((|x i - c i| : ℤ) : ℝ) ≤ D x := by
    rw [← Int.natCast_natAbs]
    dsimp [D]
    exact_mod_cast natAbs_le_supDist x c i
  have hDlip {x z : Vertex d} (h : (openGraph ω).Adj x z) : |D x - D z| ≤ 1 := by
    have h₁ : D x ≤ D z + 1 := by dsimp [D]; exact_mod_cast supDist_le_supDist_add_one h c
    have h₂ : D z ≤ D x + 1 := by dsimp [D]; exact_mod_cast supDist_le_supDist_add_one h.symm c
    exact abs_le.2 ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have hsmall (x : Vertex d) (h : η x ≠ 0) : D x < 2 * H := by
    have hη : 0 < η x := lt_of_le_of_ne (le_max_right _ _) h.symm
    have hρ : ρ x < r := by
      have hq : 0 < 1 - ρ x / r := (lt_max_iff.1 hη).resolve_right (lt_irrefl 0)
      exact (div_lt_one hr).1 (sub_pos.mp hq)
    have hdist := (le_max_left (D x - H) (0 : ℝ)).trans_lt hρ
    linarith only [hdist, hrH]
  have hnear (x : Vertex d) (h : D x ≤ 2 * H) (i : Fin d) :
      |x i - c i| ≤ 2 * halfSide k := by
    have he := (hD x i).trans h
    dsimp [H] at he
    exact_mod_cast he
  refine ⟨η, ?_, ?_, fun x hx => hnear x (hsmall x hx).le, ?_, ?_⟩
  · intro x
    have hρ : 0 ≤ ρ x := le_max_right _ _
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (div_nonneg hρ hr.le)) zero_le_one
  · intro x hx
    have hdist : D x ≤ H := by
      have hb := (mem_box.1 hx)
      have hInt : (supDist x c : ℤ) ≤ halfSide k := by
        have h : supDist x c ≤ (halfSide k).toNat := by
          refine Finset.sup_le fun i _ => ?_
          have hi : (|x i - c i| : ℤ) ≤ halfSide k := hb i
          exact_mod_cast (show ((x i - c i).natAbs : ℤ) ≤ ((halfSide k).toNat : ℤ) by
            simpa only [Int.natCast_natAbs, Int.toNat_of_nonneg (halfSide_nonneg k)] using hi)
        exact (Int.ofNat_le.2 h).trans_eq (Int.toNat_of_nonneg (halfSide_nonneg k))
      dsimp [D, H]
      exact_mod_cast hInt
    simp [η, ρ, max_eq_right (sub_nonpos.2 hdist)]
  · intro x z hxz hne
    by_cases hx : η x = 0
    · have hz : η z ≠ 0 := fun hz => hne (hx.trans hz.symm)
      have hz' := hsmall z hz
      have hzInt : (supDist z c : ℤ) < 2 * halfSide k := by
        dsimp [D, H] at hz'
        exact_mod_cast hz'
      have h₁ : (supDist x c : ℤ) ≤ (supDist z c : ℤ) + 1 := by
        exact_mod_cast supDist_le_supDist_add_one hxz c
      have h₂ : (supDist x c : ℤ) ≤ 2 * halfSide k := by omega
      exact hnear x (by dsimp [D, H]; exact_mod_cast h₂)
    · exact hnear x (hsmall x hx).le
  · intro x z hxz
    have hρ : |ρ x - ρ z| ≤ 1 := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show D x - H - (D z - H) = D x - D z by ring]
      exact hDlip hxz
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - ρ x / r - (1 - ρ z / r) = (ρ z - ρ x) / r by ring,
      abs_div, abs_of_pos hr, abs_sub_comm]
    exact div_le_div_of_nonneg_right hρ hr.le

end Rigidity.Proofs.Cluster
