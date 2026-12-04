import PercolationClusterHomogenization.Proofs.Dirichlet.ContinuumShellBounds
import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeNearBounds
import PercolationClusterHomogenization.Proofs.Continuum.ThinLayerPoincare
import PercolationClusterHomogenization.Proofs.Continuum.BoundaryContinuity

/-!
# Lattice samples of the continuum solution near the boundary

Let `u` be smooth and harmonic in the open cube `Q = triadicOpenCube m a`, equal outside `Q` to a
smooth compactly supported datum `F`, and let `v` be a weak graph with value `u` almost
everywhere whose difference with the graph of `F` has zero trace. Suppose `F = g(z)` on the box
of half-width `1/4` about every lattice point `z` of `□_m`.

At an interior lattice point `y`, the mean value property gives
`(u(y) − g(y))² ≤ K ∫_{B(y, 1/8)} (u − F)²`; at the other points of `□_m`, `u = F = g`. The
balls about the points within `3^l + 1` lattice steps of a face lie in the layer of width
`3^l + 2` at that face and overlap at most `(5/4)^d` times, and the thin-layer Poincaré
inequality for the zero-trace graph `v − F` bounds the square integral of `u − F` there by
`4 e² h²` times that of `∂ᵢ(v − F)` over the layer of width `h = 2 (3^l + 2)`.
-/

open Finset MeasureTheory Metric LatticeProb LatticeHC
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

theorem not_mem_cubeLayer_one_of_mem_cubeInterior {Q : IntegerCube d} {x : Vertex d}
    (hx : x ∈ cubeInterior Q) : x ∉ cubeLayer Q 1 := by
  intro hl
  obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp hl
  have h := (Finset.mem_filter.mp hx).2 i
  push_cast at hi
  omega

theorem exists_scaledKernel_le (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, scaledKernel d r z ≤ K := by
  obtain ⟨C, hC⟩ := (contDiff_scaledKernel d r).continuous.bounded_above_of_compact_support
    (hasCompactSupport_scaledKernel hr)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun z => (le_abs_self _).trans ?_⟩
  have := hC z
  rwa [Real.norm_eq_abs] at this

/-- Closed balls about lattice points far from the boundary of an integer cube of side `3^m`
lie in the open real cube with the same corner. -/
theorem closedBall_subset_of_corner {m R : ℕ} {C : IntegerCube d} {a : Point d}
    (hcorner : ∀ i, ((C.corner i : ℤ) : ℝ) = a i) (hsize : C.size = 3 ^ m) {x : Vertex d}
    (hx : x ∈ C.vertices) (hR : x ∉ cubeLayer C R) {ρ : ℝ} (hρ : ρ < R) :
    closedBall (fun i => (x i : ℝ)) ρ ⊆ triadicOpenCube m a := by
  intro q hq i
  have hRi : ¬ (x i < C.corner i + R ∨ C.corner i + C.size ≤ x i + R) :=
    fun h => hR (Finset.mem_filter.mpr ⟨hx, i, h⟩)
  obtain ⟨h1, h2⟩ := not_or.mp hRi
  have h1' : C.corner i + R ≤ x i := not_lt.mp h1
  have h2' : x i + R + 1 ≤ C.corner i + (3 ^ m : ℕ) := by
    rw [hsize] at h2
    omega
  have c1 : ((C.corner i : ℤ) : ℝ) + R ≤ (x i : ℝ) := by exact_mod_cast h1'
  have c2 : (x i : ℝ) + R + 1 ≤ ((C.corner i : ℤ) : ℝ) + (3 : ℝ) ^ m := by exact_mod_cast h2'
  rw [hcorner] at c1 c2
  have hqi : |q i - (x i : ℝ)| ≤ ρ := by
    have := (dist_le_pi_dist q (fun i => (x i : ℝ)) i).trans (mem_closedBall.mp hq)
    rwa [Real.dist_eq] at this
  rw [abs_le] at hqi
  constructor <;> linarith [hqi.1, hqi.2]

/-- The non-interior points of an integer cube of side `3^m` lie outside the open real cube with
the same corner. -/
theorem not_mem_triadicOpenCube_of_corner {m : ℕ} {C : IntegerCube d} {a : Point d}
    (hcorner : ∀ i, ((C.corner i : ℤ) : ℝ) = a i) (hsize : C.size = 3 ^ m) {x : Vertex d}
    (hx : x ∈ C.vertices) (hxi : x ∉ cubeInterior C) :
    (fun i => (x i : ℝ)) ∉ triadicOpenCube m a := by
  intro hq
  apply hxi
  refine Finset.mem_filter.mpr ⟨hx, fun k => ?_⟩
  have hk := hq k
  have c1 : ((C.corner k : ℤ) : ℝ) < (x k : ℝ) := by
    rw [hcorner]
    exact hk.1
  have c2 : (x k : ℝ) < ((C.corner k : ℤ) : ℝ) + (((3 ^ m : ℕ) : ℤ) : ℝ) - 1 := by
    rw [hcorner]
    push_cast
    linarith [hk.2]
  have i1 : C.corner k < x k := by exact_mod_cast c1
  have i2 : x k < C.corner k + ((3 ^ m : ℕ) : ℤ) - 1 := by exact_mod_cast c2
  rw [hsize]
  constructor <;> omega

private theorem sample_layer_aux {Kκ : ℝ} (hKκ0 : 0 ≤ Kκ)
    (hKκ : ∀ z, scaledKernel d (1 / 8) z ≤ Kκ) {m l : ℕ} {C : IntegerCube d} {a : Point d}
    (hcorner : ∀ i, ((C.corner i : ℤ) : ℝ) = a i) (hsize : C.size = 3 ^ m)
    {h : ℝ} (hh : h = 2 * ((3 : ℝ) ^ l + 2)) (g : Vertex d → ℝ) (F : Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hFg : ∀ z ∈ C.vertices, ∀ q : Point d, (∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) → F q = g z)
    (u : Point d → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (triadicOpenCube m a))
    (hΔ : ∀ y ∈ triadicOpenCube m a, ∑ i, partialDeriv i (partialDeriv i u) y = 0)
    (hout : ∀ q, q ∉ triadicOpenCube m a → u q = F q)
    (v : WeakW1 (triadicOpenCube m a) 2)
    (hv : v.value =ᵐ[volume.restrict (triadicOpenCube m a)] u)
    (hz : graph v - graph (cubeSmoothGraph m a F hF hFc) ∈
      zeroTraceSubmodule (triadicOpenCube m a)) :
    ∑ y ∈ cubeLayer C (3 ^ l + 1), (u (fun i => (y i : ℝ)) - g y) ^ 2 ≤
      Kκ * (5 / 4) ^ d * (4 * Real.exp 2) * h ^ 2 * ∑ i : Fin d,
        ((∫ x in triadicOpenCube m a, {q : Point d | 1 * q i < a i + h}.indicator
          (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) +
         ∫ x in triadicOpenCube m a,
          {q : Point d | -1 * q i < -(a i + ((3 : ℝ) ^ m - 1)) + h}.indicator
          (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) := by
  classical
  have hh0 : 0 < h := by rw [hh]; positivity
  have hQo : IsOpen (triadicOpenCube m a) := isOpen_triadicOpenCube m a
  have hQm : MeasurableSet (triadicOpenCube m a) := hQo.measurableSet
  -- the components of the zero-trace graph
  have hw0 : ((graph v - graph (cubeSmoothGraph m a F hF hFc)) 0 : Point d → ℝ)
      =ᵐ[volume.restrict (triadicOpenCube m a)] fun x => u x - F x := by
    filter_upwards [Lp.coeFn_sub (graph v 0) (graph (cubeSmoothGraph m a F hF hFc) 0),
      v.value_memLp.coeFn_toLp, (cubeSmoothGraph m a F hF hFc).value_memLp.coeFn_toLp, hv]
      with x h1 h2 h3 h4
    have e1 : (graph v - graph (cubeSmoothGraph m a F hF hFc)) 0 x = v.value x - F x := by
      rw [PiLp.sub_apply, h1, Pi.sub_apply]
      change (v.value_memLp.toLp v.value) x - ((cubeSmoothGraph m a F hF hFc).value_memLp.toLp
        (cubeSmoothGraph m a F hF hFc).value) x = _
      rw [h2, h3]
      rfl
    rw [e1, h4]
  have hwi : ∀ i : Fin d, ((graph v - graph (cubeSmoothGraph m a F hF hFc)) i.succ :
      Point d → ℝ) =ᵐ[volume.restrict (triadicOpenCube m a)]
        fun x => v.grad i x - partialDeriv i F x := by
    intro i
    filter_upwards [Lp.coeFn_sub (graph v i.succ) (graph (cubeSmoothGraph m a F hF hFc) i.succ),
      (v.grad_memLp i).coeFn_toLp, ((cubeSmoothGraph m a F hF hFc).grad_memLp i).coeFn_toLp]
      with x h1 h2 h3
    rw [PiLp.sub_apply, h1, Pi.sub_apply]
    change ((v.grad_memLp i).toLp (v.grad i)) x -
      (((cubeSmoothGraph m a F hF hFc).grad_memLp i).toLp
        ((cubeSmoothGraph m a F hF hFc).grad i)) x = _
    rw [h2, h3]
    rfl
  have hint : IntegrableOn (fun q => (u q - F q) ^ 2) (triadicOpenCube m a) :=
    ((Lp.memLp ((graph v - graph (cubeSmoothGraph m a F hF hFc)) 0)).integrable_sq).congr
      (hw0.mono fun x hx => by
        simp only
        rw [hx])
  -- the sample bounds
  obtain ⟨T, hTdef⟩ : ∃ T : Vertex d → ℝ, T = fun y =>
      Kκ * ∫ q in closedBall (fun i => (y i : ℝ)) (1 / 8), (u q - F q) ^ 2 := ⟨_, rfl⟩
  have hT0 : ∀ y, 0 ≤ T y := fun y => by
    rw [hTdef]
    exact mul_nonneg hKκ0 (setIntegral_nonneg measurableSet_closedBall fun q _ => sq_nonneg _)
  have hTsum : ∀ S : Finset (Vertex d), ∑ y ∈ S, T y = ∑ y ∈ S,
      Kκ * ∫ q in closedBall (fun i => (y i : ℝ)) (1 / 8), (u q - F q) ^ 2 := by
    intro S
    rw [hTdef]
  -- one face
  have hface : ∀ (i : Fin d) (s c : ℝ), s * s = 1 → (∀ x ∈ triadicOpenCube m a, c < s * x i) →
      ∀ (S : Finset (Vertex d)), (∀ y ∈ S, y ∈ cubeInterior C) →
      (∀ y ∈ S, ∀ q ∈ closedBall (fun i => (y i : ℝ)) (1 / 8), s * q i < c + h / 2) →
      ∑ y ∈ S, T y ≤ Kκ * (5 / 4) ^ d * (4 * Real.exp 2) * h ^ 2 *
          ∫ x in triadicOpenCube m a, {q : Point d | s * q i < c + h}.indicator
            (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x := by
    intro i s c hs hcQ S hSi hSs
    rw [hTsum]
    have hslab2 : MeasurableSet {q : Point d | s * q i < c + h / 2} :=
      (isOpen_lt (continuous_const.mul (continuous_apply i)) continuous_const).measurableSet
    have hballs : ∀ y ∈ S, closedBall (fun i => (y i : ℝ)) (1 / 8) ⊆
        triadicOpenCube m a ∩ {q : Point d | s * q i < c + h / 2} := by
      intro y hy q hq
      have hyi := hSi y hy
      have hsub : closedBall (fun i => (y i : ℝ)) (1 / 2) ⊆ triadicOpenCube m a :=
        closedBall_subset_of_corner hcorner hsize (mem_vertices_of_mem_cubeInterior hyi)
          (not_mem_cubeLayer_one_of_mem_cubeInterior hyi) (by norm_num)
      exact ⟨hsub (closedBall_subset_closedBall (by norm_num) hq), hSs y hy q hq⟩
    have hcount := sum_setIntegral_closedBall_le (S := S) (fun y => sq_nonneg (u y - F y))
      (hQm.inter hslab2) (hint.mono_set Set.inter_subset_left) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      hballs
    have hlayer := setIntegral_layer_sq_le hQm i hs hh0 hcQ hz
    have e1 : ∫ y in triadicOpenCube m a ∩ {q : Point d | s * q i < c + h / 2}, (u y - F y) ^ 2 =
        ∫ x in triadicOpenCube m a, {q : Point d | s * q i < c + h / 2}.indicator
          (fun y => ((graph v - graph (cubeSmoothGraph m a F hF hFc)) 0 y) ^ 2) x := by
      rw [← setIntegral_indicator hslab2]
      refine integral_congr_ae ?_
      filter_upwards [hw0] with x hx
      by_cases hxs : x ∈ {q : Point d | s * q i < c + h / 2}
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hx]
      · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs]
    have e2 : ∫ x in triadicOpenCube m a, {q : Point d | s * q i < c + h}.indicator
        (fun y => ((graph v - graph (cubeSmoothGraph m a F hF hFc)) i.succ y) ^ 2) x =
        ∫ x in triadicOpenCube m a, {q : Point d | s * q i < c + h}.indicator
          (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x := by
      refine integral_congr_ae ?_
      filter_upwards [hwi i] with x hx
      by_cases hxs : x ∈ {q : Point d | s * q i < c + h}
      · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hx]
      · rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs]
    rw [e1] at hcount
    rw [e2] at hlayer
    calc ∑ y ∈ S, Kκ * ∫ q in closedBall (fun i => (y i : ℝ)) (1 / 8), (u q - F q) ^ 2
        = Kκ * ∑ y ∈ S, ∫ q in closedBall (fun i => (y i : ℝ)) (1 / 8), (u q - F q) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ Kκ * ((2 * (1 / 8) + 1) ^ d *
            ∫ x in triadicOpenCube m a, {q : Point d | s * q i < c + h / 2}.indicator
              (fun y => ((graph v - graph (cubeSmoothGraph m a F hF hFc)) 0 y) ^ 2) x) :=
          mul_le_mul_of_nonneg_left hcount hKκ0
      _ ≤ Kκ * ((5 / 4) ^ d * (4 * Real.exp 2 * h ^ 2 * ∫ x in triadicOpenCube m a,
            {q : Point d | s * q i < c + h}.indicator
              (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x)) := by
          refine mul_le_mul_of_nonneg_left ?_ hKκ0
          rw [show (2 * (1 / 8 : ℝ) + 1) = 5 / 4 by norm_num]
          exact mul_le_mul_of_nonneg_left hlayer (by positivity)
      _ = _ := by ring
  -- the pointwise bounds at the lattice points
  have hT : ∀ y ∈ cubeInterior C, (u (fun i => (y i : ℝ)) - g y) ^ 2 ≤ T y := by
    intro y hyi
    rw [hTdef]
    have hyQ := mem_vertices_of_mem_cubeInterior hyi
    have hball : closedBall (fun i => (y i : ℝ)) (1 / 2) ⊆ triadicOpenCube m a :=
      closedBall_subset_of_corner hcorner hsize hyQ
        (not_mem_cubeLayer_one_of_mem_cubeInterior hyi) (by norm_num)
    have hFy : F (fun i => (y i : ℝ)) = g y := hFg y hyQ _ fun i => by simp
    have hconst : ∀ q ∈ closedBall (fun i => (y i : ℝ)) (1 / 8),
        F q = F (fun i => (y i : ℝ)) := by
      intro q hq
      rw [hFy]
      refine hFg y hyQ q fun i => ?_
      have := (dist_le_pi_dist q (fun i => (y i : ℝ)) i).trans (mem_closedBall.mp hq)
      rw [Real.dist_eq] at this
      linarith
    have := sq_sub_le_integral_of_harmonic hQo hu hΔ (r := 1 / 8) (R := 1 / 2) (by norm_num)
      (by norm_num) hball hconst hKκ
    rwa [hFy] at this
  have hzero : ∀ y ∈ C.vertices, y ∉ cubeInterior C → (u (fun i => (y i : ℝ)) - g y) ^ 2 = 0 := by
    intro y hyQ hyi
    rw [hout _ (not_mem_triadicOpenCube_of_corner hcorner hsize hyQ hyi),
      hFg y hyQ _ fun i => by simp, sub_self]
    ring
  -- the faces
  obtain ⟨low, hlow⟩ : ∃ low : Fin d → Vertex d → Prop, low = fun i y =>
      y ∈ cubeInterior C ∧ y i < C.corner i + ((3 ^ l + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨up, hup⟩ : ∃ up : Fin d → Vertex d → Prop, up = fun i y =>
      y ∈ cubeInterior C ∧ C.corner i + (C.size : ℤ) ≤ y i + ((3 ^ l + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hptw : ∀ y ∈ cubeLayer C (3 ^ l + 1), (u (fun i => (y i : ℝ)) - g y) ^ 2 ≤
      ∑ i : Fin d, ((if low i y then T y else 0) + (if up i y then T y else 0)) := by
    intro y hy
    have hnn : 0 ≤ ∑ i : Fin d, ((if low i y then T y else 0) + (if up i y then T y else 0)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (by split_ifs <;> simp [hT0 y])
        (by split_ifs <;> simp [hT0 y])
    obtain ⟨hyQ, i, hi⟩ := Finset.mem_filter.mp hy
    by_cases hyi : y ∈ cubeInterior C
    · refine (hT y hyi).trans ?_
      have hterm : T y ≤ (if low i y then T y else 0) + (if up i y then T y else 0) := by
        rcases hi with hi | hi
        · have hl : low i y := by rw [hlow]; exact ⟨hyi, hi⟩
          rw [if_pos hl]
          have : 0 ≤ (if up i y then T y else 0) := by split_ifs <;> simp [hT0 y]
          linarith
        · have hu' : up i y := by rw [hup]; exact ⟨hyi, hi⟩
          rw [if_pos hu']
          have : 0 ≤ (if low i y then T y else 0) := by split_ifs <;> simp [hT0 y]
          linarith
      exact hterm.trans (Finset.single_le_sum (f := fun i =>
        (if low i y then T y else 0) + (if up i y then T y else 0))
        (fun j _ => add_nonneg (by split_ifs <;> simp [hT0 y]) (by split_ifs <;> simp [hT0 y]))
        (Finset.mem_univ i))
    · rw [hzero y hyQ hyi]
      exact hnn
  have hlowB : ∀ i, ∀ y ∈ (cubeLayer C (3 ^ l + 1)).filter (low i),
      ∀ q ∈ closedBall (fun i => (y i : ℝ)) (1 / 8), 1 * q i < a i + h / 2 := by
    intro i y hy q hq
    have hyl0 := (Finset.mem_filter.mp hy).2
    rw [hlow] at hyl0
    have hyl := hyl0.2
    have hyl' : (y i : ℝ) + 1 ≤ ((C.corner i : ℤ) : ℝ) + ((3 : ℝ) ^ l + 1) := by
      have : y i + 1 ≤ C.corner i + ((3 ^ l + 1 : ℕ) : ℤ) := hyl
      exact_mod_cast this
    rw [hcorner] at hyl'
    have hqi := (dist_le_pi_dist q (fun i => (y i : ℝ)) i).trans (mem_closedBall.mp hq)
    rw [Real.dist_eq, abs_le] at hqi
    rw [hh]
    linarith [hqi.2]
  have hupB : ∀ i, ∀ y ∈ (cubeLayer C (3 ^ l + 1)).filter (up i),
      ∀ q ∈ closedBall (fun i => (y i : ℝ)) (1 / 8),
        -1 * q i < -(a i + ((3 : ℝ) ^ m - 1)) + h / 2 := by
    intro i y hy q hq
    have hyl0 := (Finset.mem_filter.mp hy).2
    rw [hup] at hyl0
    have hyl := hyl0.2
    rw [hsize] at hyl
    have hyl' : ((C.corner i : ℤ) : ℝ) + (3 : ℝ) ^ m ≤ (y i : ℝ) + ((3 : ℝ) ^ l + 1) := by
      have : C.corner i + ((3 ^ m : ℕ) : ℤ) ≤ y i + ((3 ^ l + 1 : ℕ) : ℤ) := hyl
      exact_mod_cast this
    rw [hcorner] at hyl'
    have hqi := (dist_le_pi_dist q (fun i => (y i : ℝ)) i).trans (mem_closedBall.mp hq)
    rw [Real.dist_eq, abs_le] at hqi
    rw [hh]
    linarith [hqi.1]
  have hbound : ∀ i : Fin d,
      ∑ y ∈ (cubeLayer C (3 ^ l + 1)).filter (low i), T y +
        ∑ y ∈ (cubeLayer C (3 ^ l + 1)).filter (up i), T y ≤
      Kκ * (5 / 4) ^ d * (4 * Real.exp 2) * h ^ 2 *
        (∫ x in triadicOpenCube m a, {q : Point d | 1 * q i < a i + h}.indicator
          (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) +
      Kκ * (5 / 4) ^ d * (4 * Real.exp 2) * h ^ 2 *
        ∫ x in triadicOpenCube m a,
          {q : Point d | -1 * q i < -(a i + ((3 : ℝ) ^ m - 1)) + h}.indicator
          (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x := by
    intro i
    refine add_le_add ?_ ?_
    · exact hface i 1 (a i) (by norm_num) (fun x hx => by simpa using (hx i).1)
        ((cubeLayer C (3 ^ l + 1)).filter (low i))
        (fun y hy => by
          have := (Finset.mem_filter.mp hy).2
          rw [hlow] at this
          exact this.1) (hlowB i)
    · exact hface i (-1) (-(a i + ((3 : ℝ) ^ m - 1))) (by norm_num)
        (fun x hx => by have := (hx i).2; linarith)
        ((cubeLayer C (3 ^ l + 1)).filter (up i))
        (fun y hy => by
          have := (Finset.mem_filter.mp hy).2
          rw [hup] at this
          exact this.1) (hupB i)
  calc ∑ y ∈ cubeLayer C (3 ^ l + 1), (u (fun i => (y i : ℝ)) - g y) ^ 2
      ≤ ∑ y ∈ cubeLayer C (3 ^ l + 1),
          ∑ i : Fin d, ((if low i y then T y else 0) + (if up i y then T y else 0)) :=
        Finset.sum_le_sum hptw
    _ = ∑ i : Fin d, (∑ y ∈ (cubeLayer C (3 ^ l + 1)).filter (low i), T y +
          ∑ y ∈ (cubeLayer C (3 ^ l + 1)).filter (up i), T y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
    _ ≤ ∑ i : Fin d, (Kκ * (5 / 4) ^ d * (4 * Real.exp 2) * h ^ 2 *
          (∫ x in triadicOpenCube m a, {q : Point d | 1 * q i < a i + h}.indicator
            (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) +
          Kκ * (5 / 4) ^ d * (4 * Real.exp 2) * h ^ 2 *
          ∫ x in triadicOpenCube m a,
            {q : Point d | -1 * q i < -(a i + ((3 : ℝ) ^ m - 1)) + h}.indicator
            (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm

/-- **Lattice samples near the boundary.** -/
theorem exists_sum_sq_sample_sub_layer_le (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m l : ℕ) (g : Vertex d → ℝ) (F : Point d → ℝ)
      (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F),
      (∀ z ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices, ∀ q : Point d,
        (∀ i, |q i - (z i : ℝ)| ≤ 1 / 4) → F q = g z) →
      ∀ u : Point d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) u (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
        (∀ y ∈ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ i, partialDeriv i (partialDeriv i u) y = 0) →
        (∀ q, q ∉ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) → u q = F q) →
        ∀ v : WeakW1 (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) 2,
          v.value =ᵐ[volume.restrict (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)))] u →
          graph v - graph (cubeSmoothGraph m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) F hF hFc) ∈
            zeroTraceSubmodule (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
          ∑ y ∈ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube (3 ^ l + 1),
              (u (fun i => (y i : ℝ)) - g y) ^ 2 ≤
            K * (2 * ((3 : ℝ) ^ l + 2)) ^ 2 * ∑ i : Fin d,
              ((∫ x in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
                {q : Point d | 1 * q i < -(((3 : ℝ) ^ m - 1) / 2) + 2 * ((3 : ℝ) ^ l + 2)}.indicator
                  (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) +
               ∫ x in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
                {q : Point d | -1 * q i < -(-(((3 : ℝ) ^ m - 1) / 2) + ((3 : ℝ) ^ m - 1)) +
                    2 * ((3 : ℝ) ^ l + 2)}.indicator
                  (fun q => (v.grad i q - partialDeriv i F q) ^ 2) x) := by
  obtain ⟨Kκ, hKκ0, hKκ⟩ := exists_scaledKernel_le d (r := 1 / 8) (by norm_num)
  refine ⟨Kκ * (5 / 4) ^ d * (4 * Real.exp 2), by positivity, ?_⟩
  intro m l g F hF hFc hFg u hu hΔ hout v hv hz
  exact sample_layer_aux hKκ0 hKκ (C := (⟨m, 0⟩ : TriadicCube d).toIntegerCube)
    (a := fun _ => -(((3 : ℝ) ^ m - 1) / 2)) (fun i => originCube_corner_cast m i)
    (originCube_size m) rfl g F hF hFc hFg u hu hΔ hout v hv hz

end Rigidity.Dirichlet
