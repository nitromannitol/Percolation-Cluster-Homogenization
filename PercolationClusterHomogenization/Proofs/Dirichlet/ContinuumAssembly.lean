import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumRates

/-!
# Layer bounds for the assembly of Theorem 1 with the continuum solution

On the origin cube, with `ρ = 3^l/3^m ≤ 1`, `N = 3^{dm}` and `κ ≤ 1 − 2/r, 1 − 2/t`:
* the square integral of `φ − ψ` over the layer of width `2(3^l + 2)` at a face is at most
  `12 ρ^κ N (A_v² + A_F²)` when `|φ| ≤ G_v`, `|ψ| ≤ G_F` and the normalized `L^r`, `L^t` norms of
  `G_v`, `G_F` are at most `A_v`, `A_F`;
* the squared edge differences of a lattice function over the layer of width `3^l + 1` sum to at
  most `4 d² ρ^κ N B^{2/t}` when the normalized sum of their `t`-th powers is at most `B`;
* an elementary combination of these bounds with the rates of `ContinuumRates`.
-/

open Finset MeasureTheory LatticeProb LatticeHC
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-- The volume of a layer of width `2(3^l + 2)` at a face of the open origin cube is at most
`6 ρ 3^{dm}`, `ρ = 3^l/3^m`. -/
theorem toReal_volume_origin_slab_le (hd : 0 < d) (m l : ℕ) (i : Fin d) {s c : ℝ}
    (hsc : (s = 1 ∧ c = -(((3 : ℝ) ^ m - 1) / 2)) ∨
      (s = -1 ∧ c = -(-(((3 : ℝ) ^ m - 1) / 2) + ((3 : ℝ) ^ m - 1)))) :
    (volume (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
      {y : Point d | s * y i < c + 2 * ((3 : ℝ) ^ l + 2)})).toReal ≤
      6 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ d := by
  have h3l : (1 : ℝ) ≤ 3 ^ l := one_le_pow₀ (by norm_num)
  have h3m : (0 : ℝ) < 3 ^ m := by positivity
  have hvol := volume_triadicOpenCube_inter_slab_le m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
    i (s := s) (c := c) hsc (by positivity : (0 : ℝ) ≤ 2 * ((3 : ℝ) ^ l + 2))
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hvol).trans ?_
  have hN : ((3 : ℝ) ^ m) ^ d = (3 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hN]
  have e : 6 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ (d - 1)) =
      6 * (3 : ℝ) ^ l * ((3 : ℝ) ^ m) ^ (d - 1) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Layer integral at a face.** -/
theorem continuum_slab_integral_le (hd : 0 < d) {m l : ℕ} {r t κ ρ Av AF : ℝ} (hr : 2 < r)
    (ht : 2 < t) (hκr : κ ≤ 1 - 2 / r) (hκt : κ ≤ 1 - 2 / t)
    (hρdef : ρ = (3 : ℝ) ^ l / (3 : ℝ) ^ m) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hAv : 0 ≤ Av)
    (hAF : 0 ≤ AF) {φ ψ Gv GF : Point d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))))
    (hψ : MemLp ψ 2 (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))))
    (hGv : AEStronglyMeasurable Gv
      (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))))
    (hGF : AEStronglyMeasurable GF
      (volume.restrict (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))))
    (hGv2 : IntegrableOn (fun x => Gv x ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))))
    (hGF2 : IntegrableOn (fun x => GF x ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))))
    (hφG : ∀ x, φ x ^ 2 ≤ Gv x ^ 2) (hψG : ∀ x, ψ x ^ 2 ≤ GF x ^ 2)
    (hvreg : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
      r Gv ≤ ENNReal.ofReal Av)
    (hFreg : normalizedPower m (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)))
      t GF ≤ ENNReal.ofReal AF)
    (i : Fin d) {s c : ℝ}
    (hsc : (s = 1 ∧ c = -(((3 : ℝ) ^ m - 1) / 2)) ∨
      (s = -1 ∧ c = -(-(((3 : ℝ) ^ m - 1) / 2) + ((3 : ℝ) ^ m - 1)))) :
    ∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)),
      {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}.indicator
        (fun q => (φ q - ψ q) ^ 2) x ≤
      12 * ρ ^ κ * ((3 : ℝ) ^ m) ^ d * (Av ^ 2 + AF ^ 2) := by
  have hNpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  have h3dm : (3 : ℝ) ^ (d * m) = ((3 : ℝ) ^ m) ^ d := by rw [← pow_mul, mul_comm]
  have hQm := (isOpen_triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))).measurableSet
  have hQfin := volume_triadicOpenCube_ne_top m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2))
  have hSm : MeasurableSet {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)} :=
    (isOpen_lt (continuous_const.mul (continuous_apply i)) continuous_const).measurableSet
  have hsub : triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
      {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)} ⊆
      triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) := Set.inter_subset_left
  have hfin : volume (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
      {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt hQfin.lt_top).ne
  have hvol := toReal_volume_origin_slab_le hd m l i hsc
  rw [← hρdef] at hvol
  have hv1 := setIntegral_sq_le_of_volume_le hsub hfin
    (hGv.mono_measure (Measure.restrict_mono hsub le_rfl)) hr hAv hvreg hvol
  have hF1 := setIntegral_sq_le_of_volume_le hsub hfin
    (hGF.mono_measure (Measure.restrict_mono hsub le_rfl)) ht hAF hFreg hvol
  rw [h3dm] at hv1 hF1
  have hv2 := hv1.trans (layer_factor_le hNpos hρ0 hρ1 (by norm_num : (1 : ℝ) ≤ 6) hr hκr)
  have hF2 := hF1.trans (layer_factor_le hNpos hρ0 hρ1 (by norm_num : (1 : ℝ) ≤ 6) ht hκt)
  have hint1 : IntegrableOn (fun x => (φ x - ψ x) ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
        {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}) :=
    IntegrableOn.mono_set (hφ.sub hψ).integrable_sq hsub
  have hGv2' := hGv2.mono_set hsub
  have hGF2' := hGF2.mono_set hsub
  have hint2 : IntegrableOn (fun x => 2 * Gv x ^ 2 + 2 * GF x ^ 2)
      (triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
        {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}) :=
    (hGv2'.const_mul 2).add (hGF2'.const_mul 2)
  rw [setIntegral_indicator hSm]
  calc ∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
        {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}, (φ x - ψ x) ^ 2
      ≤ ∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
        {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}, (2 * Gv x ^ 2 + 2 * GF x ^ 2) := by
        refine setIntegral_mono_on hint1 hint2 (hQm.inter hSm) fun x _ => ?_
        nlinarith [sq_nonneg (φ x + ψ x), hφG x, hψG x]
    _ = 2 * (∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
          {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}, Gv x ^ 2) +
        2 * ∫ x in triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) ∩
          {q : Point d | s * q i < c + 2 * ((3 : ℝ) ^ l + 2)}, GF x ^ 2 := by
        rw [integral_add (hGv2'.const_mul 2) (hGF2'.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (6 * ρ ^ κ * ((3 : ℝ) ^ m) ^ d * Av ^ 2) +
        2 * (6 * ρ ^ κ * ((3 : ℝ) ^ m) ^ d * AF ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hv2 (by norm_num))
          (mul_le_mul_of_nonneg_left hF2 (by norm_num))
    _ = 12 * ρ ^ κ * ((3 : ℝ) ^ m) ^ d * (Av ^ 2 + AF ^ 2) := by ring

/-- **Edge differences of a lattice function in the boundary layer.** -/
theorem lattice_edge_layer_le (hd : 0 < d) {m l : ℕ} (hlm : l ≤ m) (g : Vertex d → ℝ)
    {t κ B : ℝ} (ht : 2 < t) (hκt : κ ≤ 1 - 2 / t) (hB : 0 ≤ B)
    (hdat : (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
        (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
          |g (x + unit j) - g x| ^ t else 0)) / ((3 : ℝ) ^ m) ^ d ≤ B) :
    ∑ y ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1), ∑ j : Fin d,
        (if y + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
          (g (y + unit j) - g y) ^ 2 else 0) ≤
      4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ * ((3 : ℝ) ^ m) ^ d * B ^ (2 / t) := by
  have hNpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ d := by positivity
  have ht0 : 0 < t := by linarith
  have hβ : 0 ≤ 1 - 2 / t := by
    rw [sub_nonneg, div_le_one ht0]
    linarith
  have hρ0 : (0 : ℝ) < (3 : ℝ) ^ l / (3 : ℝ) ^ m := by positivity
  have hρ1 : (3 : ℝ) ^ l / (3 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hlm
  have hG := sum_edge_sq_le_card_rpow (⟨m, 0⟩ : TriadicCube d).toIntegerCube
    (cubeLayer_subset _ (3 ^ l + 1)) g ht.le
  -- the number of edges in the layer
  have hcard : ((#(cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1)) * d : ℕ) : ℝ) ≤
      4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ d := by
    have h1 := card_cubeLayer_le (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1)
    rw [originCube_size] at h1
    have h1' : (#(cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1)) : ℝ) ≤
        2 * d * ((3 : ℝ) ^ l + 1) * ((3 : ℝ) ^ m) ^ (d - 1) := by
      exact_mod_cast h1
    have h3l : (1 : ℝ) ≤ 3 ^ l := one_le_pow₀ (by norm_num)
    have hN : ((3 : ℝ) ^ m) ^ d = (3 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have e : 4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ d =
        4 * (d : ℝ) ^ 2 * (3 : ℝ) ^ l * ((3 : ℝ) ^ m) ^ (d - 1) := by
      rw [hN]
      field_simp
    rw [e]
    push_cast
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc (#(cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1)) : ℝ) * d
        ≤ 2 * d * ((3 : ℝ) ^ l + 1) * ((3 : ℝ) ^ m) ^ (d - 1) * d :=
          mul_le_mul_of_nonneg_right h1' hd0
      _ ≤ 2 * d * (2 * (3 : ℝ) ^ l) * ((3 : ℝ) ^ m) ^ (d - 1) * d := by
          gcongr
          linarith
      _ = 4 * (d : ℝ) ^ 2 * (3 : ℝ) ^ l * ((3 : ℝ) ^ m) ^ (d - 1) := by ring
  -- the sum of the powers
  have hsum0 : 0 ≤ ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
      (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
        |g (x + unit j) - g x| ^ t else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · positivity
      · exact le_rfl
  have hsum : ∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
      (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
        |g (x + unit j) - g x| ^ t else 0) ≤ ((3 : ℝ) ^ m) ^ d * B := by
    rw [div_le_iff₀ hNpos] at hdat
    linarith
  refine hG.trans ?_
  have hA : (B ^ (1 / t)) ^ 2 = B ^ (2 / t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    congr 1
    push_cast
    ring
  calc ((#(cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1)) * d : ℕ) : ℝ) ^
        (1 - 2 / t) * (∑ x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∑ j : Fin d,
          (if x + unit j ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices then
            |g (x + unit j) - g x| ^ t else 0)) ^ (2 / t)
      ≤ (4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ d) ^ (1 - 2 / t) *
          (((3 : ℝ) ^ m) ^ d * B) ^ (2 / t) :=
        mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hβ)
          (Real.rpow_le_rpow hsum0 hsum (by positivity)) (by positivity) (by positivity)
    _ = (((3 : ℝ) ^ m) ^ d) ^ (2 / t) * (B ^ (1 / t)) ^ 2 *
          (4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) * ((3 : ℝ) ^ m) ^ d) ^ (1 - 2 / t) := by
        rw [hA, Real.mul_rpow hNpos.le hB]
        ring
    _ ≤ 4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ * ((3 : ℝ) ^ m) ^ d *
          (B ^ (1 / t)) ^ 2 :=
        layer_factor_le hNpos hρ0 hρ1 (by nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]) ht
          hκt
    _ = 4 * (d : ℝ) ^ 2 * ((3 : ℝ) ^ l / (3 : ℝ) ^ m) ^ κ * ((3 : ℝ) ^ m) ^ d * B ^ (2 / t) := by
        rw [hA]

/-- **The algebra of the comparison bound.** -/
theorem comparison_algebra {S d' N W9 L9 L81 Linv ρκ T Kn Cs h2 J G E Av AF B' : ℝ}
    (hd' : 0 ≤ d') (hN : 0 ≤ N) (hKn : 0 ≤ Kn) (hCs : 0 ≤ Cs)
    (hL9 : 0 ≤ L9) (hW9 : 0 ≤ W9) (hB' : 0 ≤ B')
    (hS : S ≤ 2 * W9 * (4 * L9 * (36 * d' ^ 2 * (Kn * h2 * J) + 8 * d' * G) +
      96 * (Cs * E) * Linv))
    (hh2 : h2 ≤ 36 * L9) (hJ : J ≤ d' * (24 * ρκ * N * (Av ^ 2 + AF ^ 2)))
    (hG : G ≤ 4 * d' ^ 2 * ρκ * N * B') (hE : E ≤ N * Av ^ 2)
    (hJ0 : 0 ≤ J) (hLinv0 : 0 ≤ Linv)
    (hr1 : L81 * ρκ ≤ T) (hL81 : L81 = L9 * L9) (hr3 : L9 * ρκ ≤ T) (hr2 : Linv ≤ 9 * T) :
    S ≤ W9 * N * T * (2 * (4 * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2))) +
      8 * d' * (4 * d' ^ 2 * B')) + 96 * (Cs * Av ^ 2) * 9)) := by
  have hA : 36 * d' ^ 2 * (Kn * h2 * J) + 8 * d' * G ≤
      L9 * ρκ * N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2)))) +
        ρκ * N * (8 * d' * (4 * d' ^ 2 * B')) := by
    have h1 : Kn * h2 * J ≤ Kn * (36 * L9) * (d' * (24 * ρκ * N * (Av ^ 2 + AF ^ 2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh2 hKn) hJ hJ0 (by positivity)
    have h2' : 8 * d' * G ≤ 8 * d' * (4 * d' ^ 2 * ρκ * N * B') :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 36 * d' ^ 2 by positivity)]
  have hP1 : L9 * (L9 * ρκ) ≤ T := by
    rw [← mul_assoc, ← hL81]
    exact hr1
  have hstep : 4 * L9 * (36 * d' ^ 2 * (Kn * h2 * J) + 8 * d' * G) ≤
      4 * T * N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2)))) +
        4 * T * N * (8 * d' * (4 * d' ^ 2 * B')) := by
    have hc1 : 0 ≤ N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2)))) := by
      positivity
    have hc2 : 0 ≤ N * (8 * d' * (4 * d' ^ 2 * B')) := by positivity
    calc 4 * L9 * (36 * d' ^ 2 * (Kn * h2 * J) + 8 * d' * G)
        ≤ 4 * L9 * (L9 * ρκ * N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2)))) +
          ρκ * N * (8 * d' * (4 * d' ^ 2 * B'))) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = 4 * (L9 * (L9 * ρκ)) * (N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2))))) +
          4 * (L9 * ρκ) * (N * (8 * d' * (4 * d' ^ 2 * B'))) := by ring
      _ ≤ 4 * T * (N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2))))) +
          4 * T * (N * (8 * d' * (4 * d' ^ 2 * B'))) := by
          gcongr
      _ = _ := by ring
  have hstep2 : 96 * (Cs * E) * Linv ≤ 96 * (Cs * (N * Av ^ 2)) * (9 * T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hCs)
      (by norm_num)) hr2 hLinv0 (by positivity)
  calc S ≤ 2 * W9 * (4 * L9 * (36 * d' ^ 2 * (Kn * h2 * J) + 8 * d' * G) +
        96 * (Cs * E) * Linv) := hS
    _ ≤ 2 * W9 * ((4 * T * N * (36 * d' ^ 2 * (Kn * 36 * (24 * d' * (Av ^ 2 + AF ^ 2)))) +
          4 * T * N * (8 * d' * (4 * d' ^ 2 * B'))) + 96 * (Cs * (N * Av ^ 2)) * (9 * T)) :=
        mul_le_mul_of_nonneg_left (add_le_add hstep hstep2) (by positivity)
    _ = _ := by ring

end Rigidity.Dirichlet
