import PercolationClusterHomogenization.Proofs.Cluster.OpenBoundarySobolev
import PercolationClusterHomogenization.Proofs.Dirichlet.GeneralPoincareZero

/-!
# Zero-trace Poincaré inequality with a dimension-dependent reach moment

The open-boundary Sobolev inequality controls the squared norm by the edge energy
and the reach moment of order `d²`, with no bound on the largest partition cell.
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open scoped Classical

variable {d : ℕ}

/-- Hölder's inequality converts the Sobolev reach weight into the moment of order `d²`. -/
theorem rpow_sum_weight_le_reachMoment (hd : 2 ≤ d) {S : Finset (Vertex d)}
    (ρ : Vertex d → ℕ) (g : Vertex d → ℝ) (hg : ∀ x, 0 ≤ g x) :
    let t : ℝ := 2 * d / (2 + d)
    (∑ x ∈ S, ((3 : ℝ) ^ ρ x) ^ (t * d) * g x ^ t) ^ (2 / t) ≤
      (∑ x ∈ S, ((3 : ℝ) ^ ρ x) ^ (d ^ 2 : ℕ)) ^ (2 / (d : ℝ)) *
        ∑ x ∈ S, g x ^ 2 := by
  dsimp only
  let D : ℝ := d
  let t : ℝ := 2 * D / (2 + D)
  let a : ℝ := (2 + D) / 2
  let b : ℝ := (2 + D) / D
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (show 0 < d by omega)
  have hA : 0 < 2 + D := by positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a.HolderConjugate b := by
    refine Real.holderConjugate_iff.2 ⟨by dsimp [a]; linarith, ?_⟩
    dsimp [a, b]
    field_simp [hA.ne', hD.ne']
  have hta : t * D * a = D ^ 2 := by dsimp [t, a]; field_simp [hA.ne']
  have htb : t * b = 2 := by dsimp [t, b]; field_simp [hA.ne', hD.ne']
  have hbt : 2 / t = b := by dsimp [t, b]; field_simp [hA.ne', hD.ne']
  have hba : (1 / a) * b = 2 / D := by dsimp [a, b]; field_simp [hA.ne', hD.ne']
  let f (x : Vertex d) := ((3 : ℝ) ^ ρ x) ^ (t * D)
  let F := ∑ x ∈ S, ((3 : ℝ) ^ ρ x) ^ (d ^ 2 : ℕ)
  let G := ∑ x ∈ S, g x ^ 2
  have hf (x : Vertex d) : 0 ≤ f x := Real.rpow_nonneg (by positivity) _
  have hg' (x : Vertex d) : 0 ≤ g x ^ t := Real.rpow_nonneg (hg x) _
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => by positivity
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL := Real.inner_le_Lp_mul_Lq_of_nonneg S hab (f := f) (g := fun x => g x ^ t)
    (fun x _ => hf x) (fun x _ => hg' x)
  have eF : ∑ x ∈ S, f x ^ a = F := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [f]
    rw [← Real.rpow_mul (by positivity), hta, ← Nat.cast_pow, Real.rpow_natCast]
  have eG : ∑ x ∈ S, (g x ^ t) ^ b = G := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (hg x), htb, Real.rpow_two]
  rw [eF, eG] at hL
  change (∑ x ∈ S, f x * g x ^ t) ^ (2 / t) ≤ F ^ (2 / D) * G
  rw [hbt]
  calc
    _ ≤ (F ^ (1 / a) * G ^ (1 / b)) ^ b :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (hf x) (hg' x)) hL hb.le
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hF _) (Real.rpow_nonneg hG _),
        ← Real.rpow_mul hF, ← Real.rpow_mul hG, hba,
        one_div_mul_cancel hb.ne', Real.rpow_one]

/-- Zero lattice trace implies a Poincaré bound with the reach moment of order `d²`. -/
theorem exists_cube_sum_sq_le_of_eq_zero_reachMoment (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω)
      (U : TriadicCube d) (hU : PartitionResolved ω U) (f : Vertex d → ℝ),
      (∀ x, ¬(x ∈ crossingClusterVertices ω U ∧ U.IsLatticeInterior x) → f x = 0) →
      ∑ x ∈ crossingClusterVertices ω U, f x ^ 2 ≤
        K * (∑ z ∈ crossingClusterVertices ω U,
          ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hU).reachScale z) ^ (d ^ 2 : ℕ)) ^
            (2 / (d : ℝ)) *
          ∑ z ∈ crossingClusterVertices ω U, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices ω U ∧ (openGraph ω).Adj z (z + unit j) then
              (f (z + unit j) - f z) ^ 2 else 0) := by
  have hd₀ : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (d : ℝ) / (d - 1) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  obtain ⟨K, hK, hSob⟩ := exists_partition_sum_rpow_le_of_eq_zero_on_open_boundary
    hd (s := 2) (t := 2 * d / (2 + d)) hs rfl
  refine ⟨K, hK, fun ω hP U hU f hf => ?_⟩
  let C := crossingClusterVertices ω U
  let ρ := (partitionCoarseData hd₀ hP U hU).reachScale
  let g := gradNormIn (openGraph ω) C f
  have htrace : ∀ x ∈ C, ∀ y ∉ U.vertices, (openGraph ω).Adj x y → f x = 0 :=
    fun x _ y hy hxy => hf x fun hx => hy (hx.2 y ((openGraph_adj_iff ω x y).1 hxy).1)
  have hbound := hSob ω hP U hU f htrace
  simp only [Real.rpow_two, sq_abs] at hbound
  have hW := rpow_sum_weight_le_reachMoment (S := C) hd ρ g (fun _ => gradNormIn_nonneg _ _ _ _)
  have hE := sum_gradNormIn_sq_le_of_support hd₀ hP (U' := U) subset_rfl hU le_rfl f hf
  have hM : 0 ≤ (∑ z ∈ C, ((3 : ℝ) ^ ρ z) ^ (d ^ 2 : ℕ)) ^ (2 / (d : ℝ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _
  rw [mul_assoc K]
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (hW.trans (mul_le_mul_of_nonneg_left hE hM)) hK)

end Rigidity.Dirichlet
