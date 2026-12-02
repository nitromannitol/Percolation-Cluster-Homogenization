import PercolationClusterHomogenization.Proofs.Regularity.ScaledCoarseningError
import PercolationClusterHomogenization.Proofs.Regularity.HarmonicResidualEnergy
import PercolationClusterHomogenization.Proofs.Regularity.GeneralHarmonicDistAS

/-!
# From a cluster comparison to lattice harmonic approximation with fixed moments
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation Rigidity.External
open Rigidity.Dirichlet Rigidity.Proofs.S2 Rigidity.Proofs.Cluster.GeneralDim
open scoped Classical

variable {d : ℕ}

/-- Coarsening a cluster homogenization comparison loses only a fixed power of
its error, using fixed reach and anchor multiplicity moments. -/
theorem exists_cubeHarmonicDist_sq_le_fixed_moments (hd : 2 ≤ d)
    {A A₂ B D : ℝ} (hA : 0 ≤ A) (hA₂ : 0 ≤ A₂) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Configuration d) (hP : PartitionEvent ω) (C : OpenComponent ω)
      (u : C → ℝ) (i : ℕ) (hi : d ≤ i) (hres : PartitionResolved ω ⟨i + 3, 0⟩)
      (w : Vertex d → ℝ)
      (hw : ∀ x ∈ cubeInterior (⟨i + 3, 0⟩ : TriadicCube d).toIntegerCube,
        condLaplacian (constCond fun _ => (1 : ℝ)) w x = 0)
      (hsmall : ∀ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCube ω y).scale ≤ i)
      {M H : ℝ}, 0 ≤ M → 0 ≤ H →
      let U : TriadicCube d := ⟨i + 3, 0⟩
      let L := (3 : ℝ) ^ (i + 3)
      let V := L ^ d
      let v := Rigidity.Section3.extend C u
      (∑ z ∈ crossingClusterVertices ω U,
        ((3 : ℝ) ^ (partitionCoarseData (by omega) hP U hres).reachScale z) ^ rhReachExp d) ≤ B * V →
      (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ (4 * d * d)) ≤ A * V →
      (∑ y ∈ triadicCubeFinset d (i + 2) 0,
        ((3 : ℝ) ^ (partitionCube ω y).scale) ^ 2) ≤ A₂ * V →
      (∑ z ∈ crossingClusterVertices ω U,
        gradNormIn (openGraph ω) (crossingClusterVertices ω U) v z ^ 2) ≤ V * M ^ 2 →
      innerEdgeEnergy (constCond fun _ => (1 : ℝ)) U.toIntegerCube w ≤ V * D * M ^ 2 →
      (∑ z ∈ crossingClusterVertices ω U, (v z - w z) ^ 2) ≤ V * (L * M * H) ^ 2 →
      cubeHarmonicDist d (i + 2) (partitionCoarse C u) ^ 2 ≤
        K * ((L * M) ^ 2 * H ^ (4 / (2 + fixedSobolevExponent d)) + M ^ 2) := by
  have hd0 : 0 < d := by omega
  obtain ⟨K₀, hK₀, hco⟩ := exists_scaled_sum_sq_coarse_sub_const_le hd
  let s := fixedSobolevExponent d
  let E := 2 + 2 * D
  let G₀ := (d : ℝ) * 2 ^ d * √((10 * (d : ℝ)) ^ d) * √(((3 : ℝ) ^ (d + 3)) ^ d) * √D
  let P₁ := 2 * A ^ (1 / (4 * (d : ℝ) + 1)) *
    (K₀ * B ^ (1 + s / d - s / 2) * E ^ (s / 2)) ^ (1 / (2 * ((2 + s) / 4)))
  let P₂ := 2 * G₀ ^ 2 * A₂
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
  have hP₁ : 0 ≤ P₁ := by dsimp [P₁]; positivity
  have hP₂ : 0 ≤ P₂ := by dsimp [P₂]; positivity
  refine ⟨3 ^ d * max P₁ P₂, by positivity, ?_⟩
  intro ω hP C u i hi hres w hw hsmall M H hM hH
  dsimp only
  intro hR hp hp₂ hgrad hwE hf
  let U : TriadicCube d := ⟨i + 3, 0⟩
  let L := (3 : ℝ) ^ (i + 3)
  let V := L ^ d
  let v := Rigidity.Section3.extend C u
  let T : ℕ := 3 ^ (i - d)
  let I := innerEdgeEnergy (constCond fun _ => (1 : ℝ)) U.toIntegerCube w
  have hV : 0 < V := by dsimp [V, L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hL : L = (3 : ℝ) ^ (d + 3) * (T : ℝ) := by
    dsimp [L, T]
    push_cast
    rw [← pow_add]
    congr 1
    omega
  have hVratio : V = ((3 : ℝ) ^ (d + 3)) ^ d * (T : ℝ) ^ d := by
    dsimp [V]
    rw [hL, mul_pow]
  have hG : (d : ℝ) * (2 ^ d * (√((10 * (d : ℝ)) ^ d) / √((T : ℝ) ^ d)) * √I) ≤ G₀ * M := by
    have h := Real.sqrt_le_sqrt hwE
    change √I ≤ √(V * D * M ^ 2) at h
    rw [Real.sqrt_mul (mul_nonneg hV.le hD), Real.sqrt_sq hM, Real.sqrt_mul hV.le,
      hVratio, Real.sqrt_mul (by positivity : 0 ≤ ((3 : ℝ) ^ (d + 3)) ^ d)] at h
    have hdiv := mul_le_mul_of_nonneg_left h (show 0 ≤
      (d : ℝ) * 2 ^ d * √((10 * (d : ℝ)) ^ d) / √((T : ℝ) ^ d) by positivity)
    have hh : 0 < √((T : ℝ) ^ d) := Real.sqrt_pos.2 (by positivity)
    calc
      _ = ((d : ℝ) * 2 ^ d * √((10 * (d : ℝ)) ^ d) / √((T : ℝ) ^ d)) * √I := by ring
      _ ≤ _ := hdiv
      _ = G₀ * M := by dsimp [G₀]; field_simp
  have hpoint : ∀ y ∈ triadicCubeFinset d (i + 2) 0,
      |w (partitionAnchor ω y) - w y| ≤ G₀ * M * (3 : ℝ) ^ (partitionCube ω y).scale := by
    intro y hy
    have h := abs_sub_partitionAnchor_homogenized_le_cube hd0 hP hT
      (three_pow_sub_condition hd0 hi) hw hy le_rfl (hsmall y hy)
    let ℓ := (3 : ℝ) ^ (partitionCube ω y).scale
    calc
      _ ≤ (d : ℝ) * ℓ * (2 ^ d * (√((10 * (d : ℝ)) ^ d) / √((T : ℝ) ^ d)) * √I) := h
      _ = ((d : ℝ) * (2 ^ d * (√((10 * (d : ℝ)) ^ d) / √((T : ℝ) ^ d)) * √I)) * ℓ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hG (by dsimp [ℓ]; positivity)
  have hresid : (∑ z ∈ crossingClusterVertices ω U,
      gradNormIn (openGraph ω) (crossingClusterVertices ω U) (fun x => v x - w x) z ^ 2) ≤
        E * V * M ^ 2 := by
    refine (sum_gradNormIn_residual_sq_le U v w).trans ?_
    dsimp [E]
    nlinarith only [hgrad, hwE]
  obtain ⟨b, hb⟩ := hco ω hP C u w i hres hA hB hE hM hH hpoint hR hp hp₂ hf hresid
  let z := fun x => w x + b
  have hz : ∀ x ∈ cubeInterior U.toIntegerCube,
      condLaplacian (constCond fun _ => (1 : ℝ)) z x = 0 := by
    intro x hx
    have h := hw x hx
    unfold condLaplacian at h ⊢
    simpa only [z, add_sub_add_right_eq_sub] using h
  have hz' := mem_cubeLatticeHarmonic_of_cubeInterior hz
  have hdist := ciInf_le (f := fun F : cubeLatticeHarmonic d (i + 2) =>
    cubeL2 d (i + 2) (partitionCoarse C u - F))
    ⟨0, fun _ ⟨_, hF⟩ => hF ▸ cubeL2_nonneg _ _⟩ ⟨z, hz'⟩
  have hs := pow_le_pow_left₀ (cubeHarmonicDist_nonneg (d := d) _ _) hdist 2
  have hc : V = 3 ^ d * ((3 : ℝ) ^ (i + 2)) ^ d := by
    dsimp [V, L]
    rw [show i + 3 = 1 + (i + 2) by omega, pow_add, pow_one, mul_pow]
  have hv₂ : 0 < ((3 : ℝ) ^ (i + 2)) ^ d := by positivity
  have hnorm : cubeL2 d (i + 2) (partitionCoarse C u - z) ^ 2 =
      3 ^ d * ((∑ y ∈ triadicCubeFinset d (i + 2) 0, (partitionCoarse C u y - z y) ^ 2) / V) := by
    rw [cubeL2, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hv₂.le), hc]
    field_simp
    rfl
  rw [hnorm] at hs
  rw [mul_assoc ((3 : ℝ) ^ d) (max P₁ P₂)]
  refine hs.trans (mul_le_mul_of_nonneg_left (hb.trans ?_) (show (0 : ℝ) ≤ (3 : ℝ) ^ d by positivity))
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left P₁ P₂)
    (show 0 ≤ (L * M) ^ 2 * H ^ (4 / (2 + fixedSobolevExponent d)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right P₁ P₂) (sq_nonneg M)
  change P₁ * (L * M) ^ 2 * H ^ (1 / ((2 + s) / 4)) + 2 * (G₀ * M) ^ 2 * A₂ ≤
    max P₁ P₂ * ((L * M) ^ 2 * H ^ (4 / (2 + s)) + M ^ 2)
  rw [one_div_div]
  dsimp only [P₂] at h₂
  nlinarith only [h₁, h₂]

end Rigidity.Proofs.Regularity
