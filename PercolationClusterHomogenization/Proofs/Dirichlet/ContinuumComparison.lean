import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumNearBounds

/-!
# Comparison of the discrete and the continuum Dirichlet solutions on the origin cube

Let `u_d` be discrete harmonic at the interior points of `□_m` and equal to a lattice datum `g`
elsewhere, and let `u` be smooth and harmonic in the open cube `Q`, equal outside `Q` to a smooth
datum `F` with `F = g(z)` near every lattice point `z` of `□_m`, with a weak graph `v` as in
`exists_sum_sq_sample_sub_layer_le`. For `2 ≤ l`, the energy bound for the difference
(`sum_sq_sub_le_of_shell_bounds`) with the comparison function `w(y) = u(y)`, the near-boundary
bound (`sum_sq_latticeSecondDifference_near_le` and `exists_sum_sq_sample_sub_layer_le`) and the
shell bound (`exists_sum_sq_latticeSecondDifference_shell_le`) give
`Σ_{□_m} (u_d − u)² ≤ 2·9^m (4·9^l A + 96 C E 9^{-l})`, where `E = ∫_Q |∇u|²` and `A` is
controlled by the layer integrals of `|∂ᵢv − ∂ᵢF|²` and the edge differences of `g` near the
boundary.
-/

open Finset MeasureTheory Metric LatticeProb LatticeHC
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-- **The discrete and the continuum Dirichlet solutions on the origin cube.** -/
theorem exists_sum_sq_discrete_sub_continuum_le (d : ℕ) (hd : 0 < d) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ (m l : ℕ), 2 ≤ l → ∀ (g ud : Vertex d → ℝ),
      (∀ x ∈ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube,
        condLaplacian (constCond fun _ => (1 : ℝ)) ud x = 0) →
      (∀ x, x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube → ud x = g x) →
      ∀ (F : Point d → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F),
      (∀ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∀ q : Point d,
        (∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) → F q = g z) →
      ∀ u : Point d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) u (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
        (∀ y ∈ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ i, partialDeriv i (partialDeriv i u) y = 0) →
        (∀ q, q ∉ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) → u q = F q) →
        IntegrableOn (fun y => ∑ j : Fin d, partialDeriv j u y ^ 2)
          (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
        ∀ v : WeakW1 (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) 2,
          v.value =ᵐ[volume.restrict (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)))] u →
          graph v - graph (cubeSmoothGraph m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) F hF hFc) ∈
            zeroTraceSubmodule (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
          ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
              (ud x - u (fun i => (x i : ℝ))) ^ 2 ≤
            2 * (9 : ℝ) ^ m * (4 * (9 : ℝ) ^ l *
              (36 * (d : ℝ) ^ 2 * (K * (2 * ((3 : ℝ) ^ l + 2)) ^ 2 * ∑ i : Fin d,
                ((∫ x in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
                  {q : Point d | 1 * q i < -(((3 : ℝ) ^ m - 1) / 2) +
                    2 * ((3 : ℝ) ^ l + 2)}.indicator
                    (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) +
                 ∫ x in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
                  {q : Point d | -1 * q i < -(-(((3 : ℝ) ^ m - 1) / 2) + ((3 : ℝ) ^ m - 1)) +
                      2 * ((3 : ℝ) ^ l + 2)}.indicator
                    (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x)) +
              8 * d * ∑ y ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1),
                ∑ j : Fin d, (if y + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
                  (g (y + unit j) - g y) ^ 2 else 0)) +
              96 * (C * ∫ y in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
                ∑ j : Fin d, partialDeriv j u y ^ 2) * ((1 : ℝ) / 9) ^ l) := by
  obtain ⟨K, hK0, hnear⟩ := exists_sum_sq_sample_sub_layer_le d
  obtain ⟨C, hC0, hshell⟩ := exists_sum_sq_latticeSecondDifference_shell_le d
  refine ⟨K, C, hK0, hC0, ?_⟩
  intro m l hl g ud hud hudg F hF hFc hFg u hu hΔ hout hE v hv hz
  have hE0 : 0 ≤ ∫ y in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
      ∑ j : Fin d, partialDeriv j u y ^ 2 :=
    setIntegral_nonneg (isOpen_triadicOpenCube m _).measurableSet
      fun y _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hw : ∀ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices,
      x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube →
        u (fun i => (x i : ℝ)) = ud x := by
    intro x hx hxi
    rw [hout _ (not_mem_triadicOpenCube_of_not_mem_cubeInterior hx hxi),
      hFg x hx _ fun i => by simp, hudg x hxi]
  have hA := (sum_sq_latticeSecondDifference_near_le (⟨m, 0⟩ : TriadicCube d).toIntegerCube l
    (fun y => u (fun i => (y i : ℝ))) g).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (hnear m l g F hF hFc hFg u hu hΔ hout v hv hz) (by positivity)) le_rfl)
  have hB : ∀ k, l ≤ k → k < m →
      ∑ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
          latticeSecondDifference (fun y : Vertex d => u (fun i => (y i : ℝ))) x ^ 2 ≤
        (C * ∫ y in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ j : Fin d, partialDeriv j u y ^ 2) * ((1 : ℝ) / 81) ^ k := by
    intro k hlk _
    have := hshell m k (hl.trans hlk) hu hΔ hE
    calc _ ≤ _ := this
      _ = _ := by ring
  exact sum_sq_sub_le_of_shell_bounds (⟨m, 0⟩ : TriadicCube d).toIntegerCube hd
    (originCube_size m) hud hw (mul_nonneg hC0 hE0) hA hB

end Rigidity.Dirichlet
