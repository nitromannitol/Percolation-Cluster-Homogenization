import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDist
import PercolationClusterHomogenization.Proofs.Dirichlet.FixedPartitionCap

/-!
# The local harmonic distance estimate
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.Cluster Rigidity.Proofs.Cluster.GeneralDim Rigidity.Proofs.S2
open scoped Classical

variable {d : ℕ}

/-- The harmonic distance estimate from the smoothed comparison, with the
fixed moments and mesoscopic variational bounds at the comparison scale. -/
def SmoothedCubeHarmonicDistInput (d : ℕ) (hd : 2 ≤ d)
    (σ δ E CM Kreg B κ P Areg : ℝ) : Prop :=
    ∃ α X C₀ : ℝ, 0 < α ∧ 1 ≤ X ∧ 0 ≤ C₀ ∧
      ∀ (ω : Configuration d) (hPω : PartitionEvent ω) (C : OpenComponent ω) (u : C → ℝ)
        (j : ℕ) (sc : Vertex d → ℕ),
      let m := j + 1
      let T : TriadicCube d := ⟨m, 0⟩
      let U : TriadicCube d := ⟨m + 1, 0⟩
      let S := crossingClusterVertices ω U
      let S' := crossingClusterVertices ω ⟨j + 3, 0⟩
      let k₀ := (m + 1) / (32 * d)
      let k := (m + 7) / 8
      let k' := (m + 8) / 8
      ∀ (hU : PartitionResolved ω U) (hT : PartitionResolved ω T),
      16 ≤ m → d + 2 ≤ j → X ≤ (3 : ℝ) ^ m →
      (∀ x ∈ U.vertices, (partitionCube ω x).scale ≤ k₀) →
      crossingClusterVertices ω T ⊆ S → S ⊆ S' →
      (∀ x ∈ S', x ∈ C.supp) →
      (∀ x, x ∈ C.supp → (∀ i, 2 * |x i| < 17 * 3 ^ j) → x ∈ S') →
      (∀ (x : Vertex d) (hx : x ∈ C.supp), x ∈ triadicCubeFinset d (j + 3) 0 →
        componentLaplacian C u ⟨x, hx⟩ = 0) →
      (∀ x, ∀ z ∈ cube (sc x) x, sc z = sc x) →
      (∀ x y, supDist x y ≤ 1 → sc y ≤ sc x + 1) →
      (∀ z ∈ U.toIntegerCube.vertices, sc z ≤ j) →
      (∀ k y, sc y ≤ k → (⟨k, idx k y⟩ : TriadicCube d) ∈ rhGood Areg ω) →
      (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ sc x) ^ (2 * d : ℕ)) ≤ Kreg * U.latticeVolume →
      κ * U.latticeVolume ≤ S.card →
      (∑ z ∈ S, ((3 : ℝ) ^ (partitionCoarseData (by omega) hPω U hU).reachScale z) ^ rhReachExp d) ≤
        B * U.latticeVolume →
      (∑ z ∈ crossingClusterVertices ω T,
        ((3 : ℝ) ^ (partitionCoarseData (by omega) hPω T hT).reachScale z) ^ rhReachExp d) ≤
        B * T.latticeVolume →
      (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ (partitionCube ω x).scale) ^
        (datumPartitionMomentOrder d : ℝ)) / U.latticeVolume ≤ CM →
      (∀ V : TriadicCube d, V.scale = k' → V.vertices ⊆ U.vertices →
        ∀ ξ : Fin d → ℝ, |(∑ i, ξ i ^ 2 / σ) / 2 + cubeMu ω V ξ| ≤
          (E * ((3 : ℝ) ^ m) ^ (-δ)) * ∑ i, ξ i ^ 2) →
      (∀ V : TriadicCube d, V.scale = k → V.vertices ⊆ T.vertices →
        ∀ ξ : Fin d → ℝ, |cubeNu ω V ξ - σ * (∑ i, ξ i ^ 2) / 2| ≤
          (E * ((3 : ℝ) ^ m) ^ (-δ)) * ∑ i, ξ i ^ 2) →
      (∀ V : TriadicCube d, (V = T ∨ (V.scale = k ∧ V.vertices ⊆ T.vertices)) →
        ∀ g : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices ω V ∧ V.IsLatticeInterior x) → g x = 0) →
        ∑ x ∈ crossingClusterVertices ω V, g x ^ 2 ≤
          (P * ((3 : ℝ) ^ V.scale) ^ 2) * ∑ z ∈ crossingClusterVertices ω V, ∑ i : Fin d,
            (if z + unit i ∈ crossingClusterVertices ω V ∧ (openGraph ω).Adj z (z + unit i) then
              (g (z + unit i) - g z) ^ 2 else 0)) →
      cubeHarmonicDist d j (partitionCoarse C u) ≤ C₀ / ((3 : ℝ) ^ j) ^ α * clusterCubeOsc C u (j + 3)

/-- A lower partition moment on a subset follows from the normalized datum moment. -/
theorem sum_partition_pow_le_of_datum_moment {ω : Configuration d} {U : TriadicCube d}
    {B : Finset (Vertex d)} (hBU : B ⊆ U.toIntegerCube.vertices) {a : ℕ}
    (ha : a ≤ datumPartitionMomentOrder d) {CM : ℝ}
    (hmom : (∑ x ∈ U.toIntegerCube.vertices, ((3 : ℝ) ^ (partitionCube ω x).scale) ^
      (datumPartitionMomentOrder d : ℝ)) / U.latticeVolume ≤ CM) :
    ∑ x ∈ B, ((3 : ℝ) ^ (partitionCube ω x).scale) ^ a ≤ CM * U.latticeVolume := by
  have ha' : (a : ℝ) ≤ datumPartitionMomentOrder d := by exact_mod_cast ha
  refine (Finset.sum_le_sum_of_subset_of_nonneg hBU fun _ _ _ => by positivity).trans ?_
  refine (Finset.sum_le_sum fun x _ => ?_).trans ((div_le_iff₀ U.latticeVolume_pos).1 hmom)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ha'

end Rigidity.Proofs.Regularity
