import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeErrorEnergy
import PercolationClusterHomogenization.Proofs.Continuum.SmoothRepresentative
import PercolationClusterHomogenization.Proofs.Continuum.CubeLayerHolder

/-!
# Lattice samples of a harmonic function on the origin cube

The lattice cube `□_m` of the origin triadic cube has corner `−(3^m − 1)/2` in every coordinate,
so its points are the lattice points of the closed real cube whose interior is
`triadicOpenCube m a`, `aᵢ = −(3^m − 1)/2`. A lattice point at lattice distance at least `R`
from the boundary of `□_m` has its closed ball of radius `ρ < R` in the open cube, and the
non-interior points of `□_m` lie on the boundary of the real cube.

For `h` smooth with vanishing Laplacian in the open cube, the lattice Laplacian of the samples
of `h` on the shell of interior points at lattice distance in `[3^k, 3^{k+1})`, `k ≥ 2`, has
square sum at most `C 81^{-k} ∫ |∇h|²` (from `exists_abs_latticeLaplacian_le` at the radius
`r = 3^k/3 − 2`, Cauchy–Schwarz on balls, and a count of the lattice points in a ball).
-/

open Finset MeasureTheory Metric LatticeProb LatticeHC
open PercolationClusterHomogenization.Continuum

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

/-! ### Coordinates of the origin cube -/

theorem cast_add_unit (x : Vertex d) (j : Fin d) :
    (fun i => ((x + unit j) i : ℝ)) = (fun i => (x i : ℝ)) + Pi.single j (1 : ℝ) := by
  funext i
  simp only [Pi.add_apply, unit, Pi.single_apply]
  split_ifs <;> simp

theorem cast_sub_unit (x : Vertex d) (j : Fin d) :
    (fun i => ((x - unit j) i : ℝ)) = (fun i => (x i : ℝ)) - Pi.single j (1 : ℝ) := by
  funext i
  simp only [Pi.sub_apply, unit, Pi.single_apply]
  split_ifs <;> simp

theorem originCube_size (m : ℕ) : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size = 3 ^ m := rfl

theorem originCube_corner_cast (m : ℕ) (i : Fin d) :
    (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i : ℤ) : ℝ) = -(((3 : ℝ) ^ m - 1) / 2) := by
  have hodd : (3 : ℤ) ^ m % 2 = 1 := Int.odd_iff.mp ((show Odd (3 : ℤ) from ⟨1, by norm_num⟩).pow)
  have hdiv := Int.emod_add_mul_ediv ((3 : ℤ) ^ m) 2
  have hcorner : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i = -((3 : ℤ) ^ m / 2) := by
    simp [TriadicCube.toIntegerCube, TriadicCube.side]
  have h2 : ((3 : ℤ) ^ m / 2) * 2 = (3 : ℤ) ^ m - 1 := by
    generalize (3 : ℤ) ^ m = N at hodd hdiv ⊢
    omega
  have h2r : (((3 : ℤ) ^ m / 2 : ℤ) : ℝ) * 2 = (3 : ℝ) ^ m - 1 := by exact_mod_cast h2
  rw [hcorner, Int.cast_neg]
  linarith

/-- A point of `□_m` at lattice distance at least `R` from its boundary has its closed ball of
radius `ρ < R` in the open cube. -/
theorem closedBall_subset_triadicOpenCube {m R : ℕ} {x : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hR : x ∉ cubeLayer (⟨m, 0⟩ : TriadicCube d).toIntegerCube R) {ρ : ℝ} (hρ : ρ < R) :
    closedBall (fun i => (x i : ℝ)) ρ ⊆
      triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) := by
  intro q hq i
  have hRi : ¬ (x i < (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i + R ∨
      (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i +
        (⟨m, 0⟩ : TriadicCube d).toIntegerCube.size ≤ x i + R) :=
    fun h => hR (Finset.mem_filter.mpr ⟨hx, i, h⟩)
  obtain ⟨h1, h2⟩ := not_or.mp hRi
  have h1' : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i + R ≤ x i := not_lt.mp h1
  have h2' : x i + R + 1 ≤ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i + (3 ^ m : ℕ) := by
    rw [originCube_size] at h2
    omega
  have c1 : (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i : ℤ) : ℝ) + R ≤ (x i : ℝ) := by
    exact_mod_cast h1'
  have c2 : (x i : ℝ) + R + 1 ≤
      (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner i : ℤ) : ℝ) + (3 : ℝ) ^ m := by
    exact_mod_cast h2'
  rw [originCube_corner_cast] at c1 c2
  have hqi : |q i - (x i : ℝ)| ≤ ρ := by
    have := (dist_le_pi_dist q (fun i => (x i : ℝ)) i).trans (mem_closedBall.mp hq)
    rwa [Real.dist_eq] at this
  rw [abs_le] at hqi
  constructor <;> linarith [hqi.1, hqi.2]

/-- The non-interior points of `□_m` lie outside the open cube. -/
theorem not_mem_triadicOpenCube_of_not_mem_cubeInterior {m : ℕ} {x : Vertex d}
    (hx : x ∈ (⟨m, 0⟩ : TriadicCube d).toIntegerCube.vertices)
    (hxi : x ∉ cubeInterior (⟨m, 0⟩ : TriadicCube d).toIntegerCube) :
    (fun i => (x i : ℝ)) ∉ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)) := by
  intro hq
  apply hxi
  refine Finset.mem_filter.mpr ⟨hx, fun k => ?_⟩
  have hk := hq k
  have hcast := originCube_corner_cast (d := d) m k
  have c1 : (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner k : ℤ) : ℝ) < (x k : ℝ) := by
    rw [hcast]
    exact hk.1
  have c2 : (x k : ℝ) < (((⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner k : ℤ) : ℝ) +
      (((3 ^ m : ℕ) : ℤ) : ℝ) - 1 := by
    rw [hcast]
    push_cast
    linarith [hk.2]
  have i1 : (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner k < x k := by exact_mod_cast c1
  have i2 : x k < (⟨m, 0⟩ : TriadicCube d).toIntegerCube.corner k + ((3 ^ m : ℕ) : ℤ) - 1 := by
    exact_mod_cast c2
  rw [originCube_size]
  constructor <;> omega

/-! ### Cauchy–Schwarz on sets and lattice point counts -/

/-- `(∫_S |f|)² ≤ |S| ∫_S f²`. -/
theorem sq_setIntegral_abs_le {S : Set (Point d)} (hSfin : volume S ≠ ⊤) {f : Point d → ℝ}
    (hf1 : IntegrableOn f S) (hf2 : IntegrableOn (fun y => f y ^ 2) S) :
    (∫ y in S, |f y|) ^ 2 ≤ (volume S).toReal * ∫ y in S, f y ^ 2 := by
  set V := (volume S).toReal with hV
  set I := ∫ y in S, |f y| with hI
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hV0 with hV0' | hVpos
  · have hzero : volume S = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp hV0'.symm with h | h
      · exact h
      · exact absurd h hSfin
    have hI0 : I = 0 := by
      rw [hI, Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    rw [hI0, ← hV0']
    simp
  · have hconst : IntegrableOn (fun _ : Point d => (1 : ℝ)) S :=
      integrableOn_const (C := (1 : ℝ)) hSfin
    have h0 : 0 ≤ ∫ y in S, (|f y| - I / V) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : ∫ y in S, (|f y| - I / V) ^ 2 =
        (∫ y in S, f y ^ 2) - 2 * (I / V) * I + (I / V) ^ 2 * V := by
      have e : (fun y => (|f y| - I / V) ^ 2) =
          fun y => (f y ^ 2 - 2 * (I / V) * |f y|) + (I / V) ^ 2 * 1 := by
        funext y
        rw [← sq_abs (f y)]
        ring
      have hA : IntegrableOn (fun y => f y ^ 2 - 2 * (I / V) * |f y|) S :=
        hf2.sub (hf1.abs.const_mul (2 * (I / V)))
      have hB : IntegrableOn (fun _ : Point d => (I / V) ^ 2 * 1) S :=
        hconst.const_mul ((I / V) ^ 2)
      have hV' : volume.real S = V := rfl
      rw [e, integral_add hA hB, integral_sub hf2 (hf1.abs.const_mul (2 * (I / V))),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one, hV']
    have hkey : I ^ 2 / V ≤ ∫ y in S, f y ^ 2 := by
      have e2 : (∫ y in S, f y ^ 2) - 2 * (I / V) * I + (I / V) ^ 2 * V =
          (∫ y in S, f y ^ 2) - I ^ 2 / V := by
        field_simp
        ring
      rw [hexp, e2] at h0
      linarith
    rw [div_le_iff₀ hVpos] at hkey
    linarith

/-- A ball of radius `ρ` contains at most `(2ρ + 1)^d` lattice points. -/
theorem card_filter_dist_le (S : Finset (Vertex d)) (q : Point d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((S.filter fun x => ∀ i, |(x i : ℝ) - q i| ≤ ρ).card : ℝ) ≤ (2 * ρ + 1) ^ d := by
  classical
  have hsub : S.filter (fun x => ∀ i, |(x i : ℝ) - q i| ≤ ρ) ⊆
      Fintype.piFinset (fun i => Finset.Icc ⌈q i - ρ⌉ ⌊q i + ρ⌋) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_le.mp ((Finset.mem_filter.mp hx).2 i)
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by linarith [h.1])
    · exact Int.le_floor.mpr (by linarith [h.2])
  have hcard : ∀ i : Fin d, (((Finset.Icc ⌈q i - ρ⌉ ⌊q i + ρ⌋).card : ℕ) : ℝ) ≤ 2 * ρ + 1 := by
    intro i
    rw [Int.card_Icc]
    have hb : (⌊q i + ρ⌋ : ℝ) ≤ q i + ρ := Int.floor_le _
    have ha : q i - ρ ≤ (⌈q i - ρ⌉ : ℝ) := Int.le_ceil _
    rcases le_or_gt (⌊q i + ρ⌋ + 1 - ⌈q i - ρ⌉) 0 with h0 | h0
    · rw [Int.toNat_of_nonpos h0]
      simp only [Nat.cast_zero]
      linarith
    · have e : (((⌊q i + ρ⌋ + 1 - ⌈q i - ρ⌉).toNat : ℕ) : ℝ) =
          ((⌊q i + ρ⌋ + 1 - ⌈q i - ρ⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0.le]
      rw [e]
      push_cast
      linarith
  calc ((S.filter fun x => ∀ i, |(x i : ℝ) - q i| ≤ ρ).card : ℝ)
      ≤ ((Fintype.piFinset (fun i => Finset.Icc ⌈q i - ρ⌉ ⌊q i + ρ⌋)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ∏ i : Fin d, (((Finset.Icc ⌈q i - ρ⌉ ⌊q i + ρ⌋).card : ℕ) : ℝ) := by
        rw [Fintype.card_piFinset]
        push_cast
        rfl
    _ ≤ ∏ _i : Fin d, (2 * ρ + 1) :=
        Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hcard i)
    _ = (2 * ρ + 1) ^ d := by simp

/-- **Overlap of lattice balls.** -/
theorem sum_setIntegral_closedBall_le {S : Finset (Vertex d)} {f : Point d → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) {V : Set (Point d)} (hVm : MeasurableSet V) (hfV : IntegrableOn f V)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hS : ∀ x ∈ S, closedBall (fun i => (x i : ℝ)) ρ ⊆ V) :
    ∑ x ∈ S, ∫ y in closedBall (fun i => (x i : ℝ)) ρ, f y ≤
      (2 * ρ + 1) ^ d * ∫ y in V, f y := by
  classical
  have h1 : ∀ x ∈ S, ∫ y in closedBall (fun i => (x i : ℝ)) ρ, f y =
      ∫ y in V, (closedBall (fun i => (x i : ℝ)) ρ).indicator f y := by
    intro x hx
    rw [setIntegral_indicator measurableSet_closedBall, Set.inter_eq_right.mpr (hS x hx)]
  have hint : ∀ x ∈ S, IntegrableOn ((closedBall (fun i => (x i : ℝ)) ρ).indicator f) V :=
    fun x _ => hfV.indicator measurableSet_closedBall
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum S hint, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum S hint) (hfV.const_mul _) hVm fun y _ => ?_
  have hsum : ∑ x ∈ S, (closedBall (fun i => (x i : ℝ)) ρ).indicator f y =
      ((S.filter fun x => ∀ i, |(x i : ℝ) - y i| ≤ ρ).card : ℝ) * f y := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : y ∈ closedBall (fun i => (x i : ℝ)) ρ ↔ ∀ i, |(x i : ℝ) - y i| ≤ ρ := by
      rw [mem_closedBall, dist_pi_le_iff hρ]
      refine forall_congr' fun i => ?_
      rw [Real.dist_eq, abs_sub_comm]
    by_cases hy : y ∈ closedBall (fun i => (x i : ℝ)) ρ
    · rw [Set.indicator_of_mem hy, if_pos (hiff.mp hy)]
      simp
    · rw [Set.indicator_of_notMem hy, if_neg (fun h => hy (hiff.mpr h))]
  rw [hsum]
  exact mul_le_mul_of_nonneg_right (card_filter_dist_le S y hρ) (hf0 y)

/-! ### The shells -/

private theorem three_pow_ge_nine {k : ℕ} (hk : 2 ≤ k) : (9 : ℝ) ≤ (3 : ℝ) ^ k := by
  calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
    _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk

/-- **Lattice Laplacian of a harmonic function on the interior shells.** -/
theorem exists_sum_sq_latticeSecondDifference_shell_le (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m k : ℕ), 2 ≤ k → ∀ {h : Point d → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) h (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
      (∀ y ∈ triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
        ∑ i, partialDeriv i (partialDeriv i h) y = 0) →
      IntegrableOn (fun y => ∑ j : Fin d, partialDeriv j h y ^ 2)
        (triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2))) →
      ∑ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
          latticeSecondDifference (fun y : Vertex d => h (fun i => (y i : ℝ))) x ^ 2 ≤
        C * ((1 : ℝ) / 81) ^ k * ∫ y in triadicOpenCube m (fun _ => -(((3 : ℝ) ^ m - 1) / 2)),
          ∑ j : Fin d, partialDeriv j h y ^ 2 := by
  obtain ⟨C0, hC0, hlap⟩ := exists_abs_latticeLaplacian_le d
  refine ⟨C0 ^ 2 * d * 20 ^ d * 6561, by positivity, ?_⟩
  intro m k hk h hh hΔ hE
  set Q := triadicOpenCube m (fun _ : Fin d => -(((3 : ℝ) ^ m - 1) / 2)) with hQ
  have hQo : IsOpen Q := isOpen_triadicOpenCube m _
  have h9 := three_pow_ge_nine hk
  set r : ℝ := (3 : ℝ) ^ k / 3 - 2 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hrk : (3 : ℝ) ^ k / 9 ≤ r := by rw [hr]; linarith
  -- the balls lie in the cube
  have hball : ∀ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
      closedBall (fun i => (x i : ℝ)) (3 * r + 3) ⊆ Q := by
    intro x hx
    obtain ⟨hxi, -, hxk⟩ := Finset.mem_filter.mp hx
    refine closedBall_subset_triadicOpenCube (mem_vertices_of_mem_cubeInterior hxi) hxk ?_
    push_cast
    rw [hr]
    linarith
  have hdh : ∀ j : Fin d, ContinuousOn (partialDeriv j h) Q := fun j =>
    (hh.continuousOn_fderiv_of_isOpen hQo (by simp)).clm_apply continuousOn_const
  have hvolB : ∀ x : Vertex d,
      (volume (closedBall (fun i => (x i : ℝ)) (r + 1))).toReal = (2 * (r + 1)) ^ d := by
    intro x
    rw [Real.volume_pi_closedBall _ (by linarith), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  -- the bound at one point
  have hpt : ∀ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
      latticeSecondDifference (fun y : Vertex d => h (fun i => (y i : ℝ))) x ^ 2 ≤
        C0 ^ 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) ^ 2 * (d * (2 * (r + 1)) ^ d) *
          ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), ∑ j : Fin d, partialDeriv j h y ^ 2 := by
    intro x hx
    have hB := hball x hx
    have hB1 : closedBall (fun i => (x i : ℝ)) (r + 1) ⊆ Q :=
      (closedBall_subset_closedBall (by linarith)).trans hB
    have hL := hlap hQo hh hΔ hr0 hB
    have heq : latticeSecondDifference (fun y : Vertex d => h (fun i => (y i : ℝ))) x =
        ∑ j : Fin d, (h ((fun i => (x i : ℝ)) + Pi.single j 1) +
          h ((fun i => (x i : ℝ)) - Pi.single j 1) - 2 * h (fun i => (x i : ℝ))) := by
      unfold latticeSecondDifference
      refine Finset.sum_congr rfl fun j _ => ?_
      show h (fun i => ((x + unit j) i : ℝ)) + h (fun i => ((x - unit j) i : ℝ)) -
        2 * h (fun i => (x i : ℝ)) = _
      rw [cast_add_unit, cast_sub_unit]
    rw [heq]
    have hint1 : ∀ j : Fin d, IntegrableOn (partialDeriv j h) (closedBall (fun i => (x i : ℝ)) (r + 1)) :=
      fun j => ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ((hdh j).mono hB1)
    have hint2 : ∀ j : Fin d, IntegrableOn (fun y => partialDeriv j h y ^ 2)
        (closedBall (fun i => (x i : ℝ)) (r + 1)) :=
      fun j => ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        (((hdh j).mono hB1).pow 2)
    have hfin : volume (closedBall (fun i => (x i : ℝ)) (r + 1)) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    have hcs : ∀ j : Fin d, (∫ y in closedBall (fun i => (x i : ℝ)) (r + 1),
        |partialDeriv j h y|) ^ 2 ≤ (2 * (r + 1)) ^ d *
          ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), partialDeriv j h y ^ 2 := by
      intro j
      rw [← hvolB x]
      exact sq_setIntegral_abs_le hfin (hint1 j) (hint2 j)
    have hsq : (∑ j : Fin d, ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1),
        |partialDeriv j h y|) ^ 2 ≤ d * ((2 * (r + 1)) ^ d *
          ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), ∑ j : Fin d, partialDeriv j h y ^ 2) := by
      calc (∑ j : Fin d, ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), |partialDeriv j h y|) ^ 2
          ≤ (Finset.univ : Finset (Fin d)).card * ∑ j : Fin d,
              (∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), |partialDeriv j h y|) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ d * ∑ j : Fin d, (2 * (r + 1)) ^ d *
              ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), partialDeriv j h y ^ 2 := by
            rw [Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcs j)
              (Nat.cast_nonneg d)
        _ = d * ((2 * (r + 1)) ^ d *
              ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), ∑ j : Fin d, partialDeriv j h y ^ 2) := by
            rw [← Finset.mul_sum, integral_finsetSum _ fun j _ => hint2 j]
    have hc0 : 0 ≤ C0 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) := by positivity
    have hsum0 : 0 ≤ ∑ j : Fin d, ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1),
        |partialDeriv j h y| :=
      Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_closedBall
        fun y _ => abs_nonneg _
    calc (∑ j : Fin d, (h ((fun i => (x i : ℝ)) + Pi.single j 1) +
          h ((fun i => (x i : ℝ)) - Pi.single j 1) - 2 * h (fun i => (x i : ℝ)))) ^ 2
        = |∑ j : Fin d, (h ((fun i => (x i : ℝ)) + Pi.single j 1) +
          h ((fun i => (x i : ℝ)) - Pi.single j 1) - 2 * h (fun i => (x i : ℝ)))| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (C0 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) * ∑ j : Fin d,
            ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), |partialDeriv j h y|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hL 2
      _ = (C0 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹)) ^ 2 * (∑ j : Fin d,
            ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), |partialDeriv j h y|) ^ 2 := by
          ring
      _ ≤ (C0 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹)) ^ 2 * (d * ((2 * (r + 1)) ^ d *
            ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), ∑ j : Fin d, partialDeriv j h y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  -- sum over the shell
  have hE0 : ∀ y, 0 ≤ ∑ j : Fin d, partialDeriv j h y ^ 2 :=
    fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcount := sum_setIntegral_closedBall_le (S := interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k)
    hE0 (isOpen_triadicOpenCube m _).measurableSet hE (by linarith : (0 : ℝ) ≤ r + 1)
    fun x hx => (closedBall_subset_closedBall (by linarith)).trans (hball x hx)
  have hfactor : C0 ^ 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) ^ 2 * (d * (2 * (r + 1)) ^ d) *
      (2 * (r + 1) + 1) ^ d ≤ C0 ^ 2 * d * 20 ^ d * 6561 * ((1 : ℝ) / 81) ^ k := by
    have hprod : (2 * (r + 1)) ^ d * (2 * (r + 1) + 1) ^ d ≤ 20 ^ d * (r ^ d) ^ 2 := by
      rw [← mul_pow, ← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
    have hrd : 0 < r ^ d := by positivity
    have hr4 : r⁻¹ ^ 4 ≤ 6561 * ((1 : ℝ) / 81) ^ k := by
      have h81 : (81 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hr4' : ((3 : ℝ) ^ k) ^ 4 ≤ 6561 * r ^ 4 := by
        have h1 : (3 : ℝ) ^ k ≤ 9 * r := by linarith
        calc ((3 : ℝ) ^ k) ^ 4 ≤ (9 * r) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
          _ = 6561 * r ^ 4 := by ring
      have e1 : r⁻¹ ^ 4 = 1 / r ^ 4 := by rw [inv_pow, one_div]
      have e2 : 6561 * ((1 : ℝ) / 81) ^ k = 6561 / ((3 : ℝ) ^ k) ^ 4 := by
        rw [one_div_pow, h81, mul_one_div]
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc C0 ^ 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) ^ 2 * (d * (2 * (r + 1)) ^ d) *
          (2 * (r + 1) + 1) ^ d
        = C0 ^ 2 * d * ((r ^ d)⁻¹ ^ 2 * r⁻¹ ^ 4) *
            ((2 * (r + 1)) ^ d * (2 * (r + 1) + 1) ^ d) := by ring
      _ ≤ C0 ^ 2 * d * ((r ^ d)⁻¹ ^ 2 * r⁻¹ ^ 4) * (20 ^ d * (r ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = C0 ^ 2 * d * 20 ^ d * r⁻¹ ^ 4 * ((r ^ d)⁻¹ ^ 2 * (r ^ d) ^ 2) := by ring
      _ = C0 ^ 2 * d * 20 ^ d * r⁻¹ ^ 4 := by
          rw [← mul_pow, inv_mul_cancel₀ hrd.ne', one_pow, mul_one]
      _ ≤ C0 ^ 2 * d * 20 ^ d * (6561 * ((1 : ℝ) / 81) ^ k) :=
          mul_le_mul_of_nonneg_left hr4 (by positivity)
      _ = _ := by ring
  calc ∑ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
        latticeSecondDifference (fun y : Vertex d => h (fun i => (y i : ℝ))) x ^ 2
      ≤ ∑ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
          C0 ^ 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) ^ 2 * (d * (2 * (r + 1)) ^ d) *
            ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), ∑ j : Fin d, partialDeriv j h y ^ 2 :=
        Finset.sum_le_sum hpt
    _ = C0 ^ 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) ^ 2 * (d * (2 * (r + 1)) ^ d) *
          ∑ x ∈ interiorShell (⟨m, 0⟩ : TriadicCube d).toIntegerCube k,
            ∫ y in closedBall (fun i => (x i : ℝ)) (r + 1), ∑ j : Fin d, partialDeriv j h y ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ C0 ^ 2 * ((r ^ d)⁻¹ * r⁻¹ * r⁻¹) ^ 2 * (d * (2 * (r + 1)) ^ d) *
          ((2 * (r + 1) + 1) ^ d * ∫ y in Q, ∑ j : Fin d, partialDeriv j h y ^ 2) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ C0 ^ 2 * d * 20 ^ d * 6561 * ((1 : ℝ) / 81) ^ k *
          ∫ y in Q, ∑ j : Fin d, partialDeriv j h y ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hfactor
          (setIntegral_nonneg (isOpen_triadicOpenCube m _).measurableSet fun y _ => hE0 y)

end Rigidity.Dirichlet
