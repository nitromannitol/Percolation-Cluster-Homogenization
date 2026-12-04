import PercolationClusterHomogenization.Proofs.Continuum.AnalyticEstimates

/-!
# The inner cube in the Dirichlet application

A positive boundary layer gives a compactly contained open inner cube.
-/

namespace PercolationClusterHomogenization.Continuum

open Set

/-- The inner cube is compactly contained in the outer real cube. -/
theorem triadic_inner_cube_compact_subset {d l m : ℕ} (hl : 1 ≤ l) (hlm : l < m) :
    let r : ℝ := ((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2
    0 < 2 * r ∧ IsCompact (closure (openCube (fun _ : Fin d => -r) (2 * r))) ∧
      closure (openCube (fun _ : Fin d => -r) (2 * r)) ⊆
        triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) := by
  dsimp only
  let r : ℝ := ((3 : ℝ) ^ m - (3 : ℝ) ^ l) / 2
  let R : ℝ := ((3 : ℝ) ^ m - 1) / 2
  let I := openCube (fun _ : Fin d => -r) (2 * r)
  let K : Set (Point d) := Set.pi Set.univ (fun _ => Set.Icc (-r) r)
  have hr : 0 < r := by
    dsimp [r]
    have h := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) hlm
    linarith
  have hrR : r < R := by
    dsimp [r, R]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hl
    norm_num only [pow_one] at h
    linarith
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hIK : I ⊆ K := by
    intro x hx i hi
    have h := hx i
    dsimp [I, openCube] at h
    change -r ≤ x i ∧ x i ≤ r
    constructor <;> linarith
  have hc : closure I ⊆ K := closure_minimal hIK hK.isClosed
  have hcompact : IsCompact (closure I) := hK.of_isClosed_subset isClosed_closure hc
  have hsub : closure I ⊆ triadicOpenCube m (fun _ : Fin d => -R) := by
    intro x hx i
    have hi := hc hx i (Set.mem_univ i)
    change -R < x i ∧ x i < -R + ((3 : ℝ) ^ m - 1)
    dsimp [R] at *
    constructor <;> linarith [hi.1, hi.2]
  refine ⟨?_, hcompact, hsub⟩
  change 0 < 2 * r
  linarith

end PercolationClusterHomogenization.Continuum
