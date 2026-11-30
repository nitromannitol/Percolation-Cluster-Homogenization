import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralMuTest
import PercolationClusterHomogenization.Proofs.Dirichlet.MesoscopicSlopeEnergy
import PercolationClusterHomogenization.Proofs.Dirichlet.SubquadraticMissingEdges

/-!
# The energy of the moving average of the coarsened cluster function
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ} {ω : Configuration d}

/-- At each interior translate, tile convergence controls the quadratic energy of the
smoothed datum. Only a subquadratic moment of the unaveraged coarse gradient is needed. -/
theorem cube_slope_energy_le_of_subquadratic {m n k r : ℕ} (hd : 0 < d)
    (hP : PartitionEvent ω) (hkn : k ≤ n) (hkm : k ≤ m)
    (hk : ∀ y ∈ (⟨m, 0⟩ : TriadicCube d).vertices, (partitionCube ω y).scale ≤ k)
    {u : Vertex d → ℝ}
    (hu : (fun y : ↥(crossingClusterVertices ω ⟨m, 0⟩) => u y) ∈ cubeHarmonic ω ⟨m, 0⟩)
    {σ ε ξ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hξ : 0 < ξ)
    (hconv : ∀ T : TriadicCube d, T.scale = k → T.vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices →
      ∀ q : Fin d → ℝ, |(∑ j, q j ^ 2 / σ) / 2 + cubeMu ω T q| ≤ ε * ∑ j, q j ^ 2)
    {x : Vertex d} (hx : x ∈ (trimCube (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ n)).vertices \
      cubeLayer (trimCube (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ n)) (r + 1))
    {t F : ℝ} (ht : 1 < t) :
    let N := (3 : ℕ) ^ n
    let K := (3 : ℕ) ^ k
    let M := (3 : ℕ) ^ (n - k) - 1
    let w := fun y => u (partitionAnchor ω y)
    let β := (1 - ((M * K : ℕ) : ℝ) ^ d / (N : ℝ) ^ d) ^ (1 - 1 / t) +
      (1 / (K : ℝ)) ^ (1 - 1 / t)
    (∀ j : Fin d, (∑ y ∈ (cornerCube x N).vertices, |w (y + unit j) - w y| ^ t) /
      (N : ℝ) ^ d ≤ F) →
    (1 - 2 * ε * σ - ξ) * (∑ j, σ * cubeSlope N w x j ^ 2) ≤
      cubeAverage N (cubeEnergy ω ⟨m, 0⟩ u) x + (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 / ξ := by
  dsimp only
  intro hgrad
  let N := (3 : ℕ) ^ n
  let K := (3 : ℕ) ^ k
  let M := (3 : ℕ) ^ (n - k) - 1
  let z := triadicGridCorner k x
  let w := fun y => u (partitionAnchor ω y)
  let p : Fin d → ℝ := cubeSlope N w x
  let I := (cornerCube (0 : Vertex d) M).vertices
  let T : Vertex d → TriadicCube d := gridTile k z
  let V := (N : ℝ) ^ d
  let W := (K : ℝ) ^ d
  let G (i : Vertex d) := cubeEdgeSlope K w (z + (K : ℤ) • i)
  let E (i : Vertex d) := ∑ y ∈ (T i).toIntegerCube.vertices, cubeEnergy ω ⟨m, 0⟩ u y
  let β := (1 - ((M * K : ℕ) : ℝ) ^ d / V) ^ (1 - 1 / t) + (1 / (K : ℝ)) ^ (1 - 1 / t)
  have hV : 0 < V := by dsimp [V, N]; positivity
  have hW : 0 < W := by dsimp [W, K]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hMK : (M + 1) * K ≤ N := by
    dsimp [M, K, N]
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), ← pow_add, Nat.sub_add_cancel hkn]
  have hz (j : Fin d) : x j ≤ z j ∧ z j < x j + (K : ℤ) := by
    have h := triadicGridCorner_spec k x j
    exact ⟨h.1, by exact_mod_cast h.2.1⟩
  have hT (i : Vertex d) : (T i).toIntegerCube = cornerCube (z + (K : ℤ) • i) K :=
    gridTile_toIntegerCube (fun j => (triadicGridCorner_spec k x j).2.2) i
  have hTU (i : Vertex d) (hi : i ∈ I) : (T i).vertices ⊆ (⟨m, 0⟩ : TriadicCube d).vertices := by
    obtain ⟨-, hinner⟩ := gridTile_vertices_subset (r := r) hkn hx hi
    exact fun y hy => (TriadicCube.mem_toIntegerCube_vertices _ y).1
      (Finset.filter_subset _ _ (hinner y hy))
  have hvol (i : Vertex d) : (T i).latticeVolume = W := by
    change ((3 : ℝ) ^ k) ^ d = ((3 ^ k : ℕ) : ℝ) ^ d
    norm_cast
  have htest (i : Vertex d) (hi : i ∈ I) : cubeMu ω (T i) (fun j => σ * p j) ≤
      E i / W / 2 - ∑ j, σ * p j * G i j := by
    have hresolved : PartitionResolved ω (T i) := fun y hy => hk y (hTU i hi hy)
    have h := cubeMu_le_test hd hP (hTU i hi) hresolved hkm hu (fun j => σ * p j)
    rw [hvol i] at h
    have hG (j : Fin d) : (∑ y ∈ (T i).toIntegerCube.vertices,
        (if y + unit j ∈ (T i).toIntegerCube.vertices then w (y + unit j) - w y else 0)) / W =
          G i j := by
      unfold G cubeEdgeSlope
      rw [← hT i, Finset.sum_filter]
    exact (show _ ≤ E i / W / 2 - ∑ j, σ * p j *
      ((∑ y ∈ (T i).toIntegerCube.vertices,
        (if y + unit j ∈ (T i).toIntegerCube.vertices then w (y + unit j) - w y else 0)) / W) from h).trans_eq
      (by simp only [hG])
  have hconv' (i : Vertex d) (hi : i ∈ I) :
      -(∑ j, σ * p j ^ 2) / 2 - ε * ∑ j, (σ * p j) ^ 2 ≤ cubeMu ω (T i) (fun j => σ * p j) := by
    have h := (abs_le.1 (hconv (T i) rfl (hTU i hi) (fun j => σ * p j))).1
    have heq : (∑ j, (σ * p j) ^ 2 / σ) = ∑ j, σ * p j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by field_simp
    rw [heq] at h
    linarith only [h]
  have hcard : (I.card : ℝ) * W = ((M * K : ℕ) : ℝ) ^ d := by
    dsimp [I, W]
    rw [card_vertices]
    simp [cornerCube, mul_pow]
  have hfrac : ((M * K : ℕ) : ℝ) ^ d ≤ V := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast (Nat.mul_le_mul_right K (Nat.le_succ M)).trans hMK
  have hβ : 0 ≤ β := by
    dsimp [β]
    exact add_nonneg (Real.rpow_nonneg (sub_nonneg.2 ((div_le_one hV).2 hfrac)) _)
      (Real.rpow_nonneg (by positivity) _)
  have henergy : (∑ i ∈ I, E i) / V ≤ cubeAverage N (cubeEnergy ω ⟨m, 0⟩ u) x := by
    have hblock : ∑ i ∈ I, E i = ∑ y ∈ (cornerCube z (M * K)).vertices, cubeEnergy ω ⟨m, 0⟩ u y := by
      rw [sum_cornerCube_mul hK z M]
      exact Finset.sum_congr rfl fun i _ => by simp only [E, hT]
    rw [hblock]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (block_subset_cornerCube hMK hz)
      fun y _ _ => cubeEnergy_nonneg _ u y) hV.le
  have hJ (j : Fin d) : (p j - (∑ i ∈ I, W * G i j) / V) ^ 2 ≤ (β * F ^ (1 / t)) ^ 2 := by
    have h := abs_cubeSlope_sub_sum_tiles_le_rpow hK hMK w hz j ht
    have ht0 : 0 < t := by linarith
    have hFj : 0 ≤ (∑ y ∈ (cornerCube x N).vertices, |w (y + unit j) - w y| ^ t) / V :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hV.le
    have ha : |p j - (∑ i ∈ I, W * G i j) / V| ≤ β * F ^ (1 / t) :=
      h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hFj (hgrad j) (by positivity)) hβ)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hJsum : (∑ j, σ * (p j - (∑ i ∈ I, W * G i j) / V) ^ 2) ≤
      (d : ℝ) * σ * (β * F ^ (1 / t)) ^ 2 := by
    calc _ ≤ ∑ _j : Fin d, σ * (β * F ^ (1 / t)) ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hJ j) hσ.le
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hb := mesoscopic_slope_energy_le_of_mu_test I (fun _ => σ) p G
    (fun i => cubeMu ω (T i) (fun j => σ * p j)) E hV hW (fun _ => hσ.le) (fun _ => le_rfl)
    hσ.le hε hξ (hcard.trans_le hfrac) htest hconv'
  exact hb.trans (add_le_add henergy (div_le_div_of_nonneg_right hJsum hξ.le))

end Rigidity.Dirichlet
