import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothingMuBound
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedNuTrial
import PercolationClusterHomogenization.Proofs.Dirichlet.SmoothedCutoffComparison
import PercolationClusterHomogenization.Proofs.Dirichlet.FixedPartitionCap

/-!
# Approximation by the Dirichlet solution of the smoothed data
-/

namespace Rigidity.Dirichlet

open Finset LatticeProb LatticeHC LatticeProb.Percolation Rigidity.Percolation
open scoped Classical

variable {d : ℕ}

/-- The smoothed Dirichlet comparison has a power rate given the fixed
moments of the cluster energy and a squared smoothing mismatch estimate. -/
theorem exists_smoothed_dirichlet_approximation (hd : 2 ≤ d)
    {σ δ E q A A₀ J₀ P G : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hE : 0 ≤ E) (hq : 1 < q)
    (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀) (hJ₀ : 0 ≤ J₀) (hP : 0 ≤ P) (hG : 0 ≤ G) :
    ∃ b X C D : ℝ, 0 < b ∧ 1 ≤ X ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (ω : Configuration d) (hPω : PartitionEvent ω) (m : ℕ),
      let T : TriadicCube d := ⟨m, 0⟩
      let U : TriadicCube d := ⟨m + 1, 0⟩
      let Q := T.toIntegerCube
      let L := (3 : ℝ) ^ m
      let N := (3 : ℕ) ^ smoothingScaleIndex d m
      let r := (3 : ℕ) ^ smoothingCutoffIndex d m
      let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
      let k := (m + 7) / 8
      let k' := (m + 8) / 8
      let k₀ := (m + 1) / (32 * d)
      let B := (cornerCube Q.corner (Q.size + N)).vertices
      ∀ (hU : PartitionResolved ω U) (hT : PartitionResolved ω T)
        (u : Vertex d → ℝ) (M : ℝ),
      let Z := L ^ d * M ^ 2
      let f := cubeAverage N (fun x => u (partitionAnchor ω x))
      16 ≤ m → X ≤ L → 0 ≤ M →
      (∀ x ∈ U.vertices, (partitionCube ω x).scale ≤ k₀) →
      crossingClusterVertices ω T ⊆ crossingClusterVertices ω U →
      (fun x : ↥(crossingClusterVertices ω U) => u x) ∈ cubeHarmonic ω U →
      (fun x : ↥(crossingClusterVertices ω T) => u x) ∈ cubeHarmonic ω T →
      (∀ S : TriadicCube d, S.scale = k' → S.vertices ⊆ U.vertices →
        ∀ ξ : Fin d → ℝ, |(∑ j, ξ j ^ 2 / σ) / 2 + cubeMu ω S ξ| ≤
          (E * L ^ (-δ)) * ∑ j, ξ j ^ 2) →
      (∀ S : TriadicCube d, S.scale = k → S.vertices ⊆ T.vertices →
        ∀ ξ : Fin d → ℝ, |cubeNu ω S ξ - σ * (∑ j, ξ j ^ 2) / 2| ≤
          (E * L ^ (-δ)) * ∑ j, ξ j ^ 2) →
      (∀ S : TriadicCube d, (S = T ∨ (S.scale = k ∧ S.vertices ⊆ T.vertices)) →
        ∀ g : Vertex d → ℝ,
        (∀ x, ¬(x ∈ crossingClusterVertices ω S ∧ S.IsLatticeInterior x) → g x = 0) →
        ∑ x ∈ crossingClusterVertices ω S, g x ^ 2 ≤
          (P * ((3 : ℝ) ^ S.scale) ^ 2) * ∑ z ∈ crossingClusterVertices ω S, ∑ j : Fin d,
            (if z + unit j ∈ crossingClusterVertices ω S ∧ (openGraph ω).Adj z (z + unit j) then
              (g (z + unit j) - g z) ^ 2 else 0)) →
      innerRpowSum U.toIntegerCube (cubeDatum (by omega) hPω (m + 1) hU u)
          (datumSubquadraticExponent d) / ((3 : ℝ) ^ (m + 1)) ^ d ≤
        A * M ^ datumSubquadraticExponent d →
      innerEdgeEnergy (cubeCond ω T) Q u ≤ A₀ * Z →
      (∑ x ∈ B, cubeEnergy ω U u x ^ q) ≤ J₀ * (L ^ d * M ^ (2 * q)) →
      (∑ x ∈ crossingClusterVertices ω T, (u x - f x) ^ 2) ≤ G * ((r : ℝ) ^ 2 * Z) * L ^ (-(2 * ζ)) →
      ∃ w : Vertex d → ℝ,
        (∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => (1 : ℝ)) w x = 0) ∧
        innerEdgeEnergy (constCond fun _ => (1 : ℝ)) Q w ≤ D * Z ∧
        (∑ x ∈ crossingClusterVertices ω T, (u x - w x) ^ 2) ≤ C * (L ^ 2 * Z) * L ^ (-b) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq₀ : 0 < q := by linarith
  let θ := 1 - 1 / q
  have hθ : 0 < θ := sub_pos.2 ((div_lt_one hq₀).2 hq)
  let γ := min (1 / 16) (θ / 2)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ₁ : γ ≤ 1 / 16 := min_le_left _ _
  have hγq : γ * (q / (q - 1)) < 1 := by
    have hθ' : θ * (q / (q - 1)) = 1 := by
      have hq₁ : 0 < q - 1 := sub_pos.2 hq
      have hθeq : θ = (q - 1) / q := by
        dsimp only [θ]
        rw [sub_div, div_self hq₀.ne']
      rw [hθeq, div_mul_div_comm, mul_comm (q - 1) q,
        div_self (mul_ne_zero hq₀.ne' hq₁.ne')]
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 16) (θ / 2))
      (show 0 ≤ q / (q - 1) by positivity)
    change γ * (q / (q - 1)) ≤ θ / 2 * (q / (q - 1)) at h
    linarith only [h, hθ']
  let c := min (1 / 2) (min (4 * θ) (min (4 * γ) (8 * δ)))
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hc₁ : c ≤ 1 / 2 := min_le_left _ _
  have hcθ : c ≤ 4 * θ := (min_le_right _ _).trans (min_le_left _ _)
  have hcγ : c ≤ 4 * γ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcδ : c ≤ 8 * δ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨bμ, Xμ, Cμ, H, hbμ, hXμ, hCμ, hH, hμBound⟩ :=
    exists_smoothed_datum_mu_bounds hd hσ hδ hE hq hA hA₀ hJ₀
  let E₀ := A₀ + 1
  let A₂ := E₀ / σ
  let E' := E * 3 ^ (7 * δ)
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  obtain ⟨C₂, C₃, hC₂, hC₃, htrial⟩ :=
    exists_cube_nu_trial_of_gradient_moment hd hσ hγ hγ₁ hq hγq
      (show 0 ≤ E' by dsimp [E']; positivity) hP hA₂ hH hc₁ hcθ hcγ
  let ζ := 1 / (1024 * (d : ℝ) * (2 * d + 1))
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  let C₄ := (4 * (d : ℝ)) ^ θ * J₀ ^ (1 / q)
  let C₅ := 88 * Real.exp (γ + 4 * γ ^ 2) *
    ((2 * (d : ℝ)) ^ (q / (q - 1)) / (1 - γ * (q / (q - 1)))) ^ θ
  let C₆ := (6 * (4 * (d : ℝ)) ^ θ + 2 * C₅ * 2 ^ γ) * H ^ (1 / q)
  let e := min bμ (min (c / 8) (min 1 (min (ζ * θ) (min (ζ * min θ γ) (2 * ζ)))))
  have he : 0 < e := lt_min hbμ (lt_min (by positivity) (lt_min one_pos
    (lt_min (mul_pos hζ hθ) (lt_min (mul_pos hζ (lt_min hθ hγ)) (by positivity)))))
  let b := e / 4
  have hb : 0 < b := by dsimp only [b]; positivity
  let Cs : Fin 6 → ℝ := ![Cμ, C₂, 243 * C₃, C₄, 48 * d * C₆, 6 * G]
  let bs : Fin 6 → ℝ := ![bμ, c / 8, 1, ζ * θ, ζ * min θ γ, 2 * ζ]
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  have hC₆ : 0 ≤ C₆ := by
    have hden : 0 < 1 - γ * (q / (q - 1)) := sub_pos.2 hγq
    dsimp only [C₆, C₅]
    positivity
  have hCs : ∀ i, 0 ≤ Cs i := by
    intro i
    fin_cases i
    · exact hCμ
    · exact hC₂
    · change 0 ≤ 243 * C₃
      positivity
    · exact hC₄
    · change 0 ≤ 48 * (d : ℝ) * C₆
      positivity
    · change 0 ≤ 6 * G
      positivity
  have he₀ : e ≤ bμ := min_le_left _ _
  have he₁ : e ≤ min (c / 8) (min 1 (min (ζ * θ) (min (ζ * min θ γ) (2 * ζ)))) :=
    min_le_right _ _
  have he₂ : e ≤ min 1 (min (ζ * θ) (min (ζ * min θ γ) (2 * ζ))) :=
    he₁.trans (min_le_right _ _)
  have he₃ : e ≤ min (ζ * θ) (min (ζ * min θ γ) (2 * ζ)) := he₂.trans (min_le_right _ _)
  have he₄ : e ≤ min (ζ * min θ γ) (2 * ζ) := he₃.trans (min_le_right _ _)
  have hbs : ∀ i, 2 * b < bs i := by
    intro i
    have hmin : e ≤ bs i := by
      fin_cases i
      · exact he₀
      · exact he₁.trans (min_le_left _ _)
      · exact he₂.trans (min_le_left _ _)
      · exact he₃.trans (min_le_left _ _)
      · exact he₄.trans (min_le_left _ _)
      · exact he₄.trans (min_le_right _ _)
    dsimp only [b]
    linarith only [he, hmin]
  obtain ⟨X₀, -, hsmall⟩ := exists_common_power_error_threshold Cs bs hCs hb hbs
  let X := max Xμ X₀
  let D := A₂
  let C := 2 * P * (E₀ + 5 + 4 * d) + 4
  refine ⟨b, X, C, D, hb, hXμ.trans (le_max_left _ _), by dsimp [C]; positivity, hA₂, ?_⟩
  intro ω hPω m
  dsimp only
  intro hU hT u M
  try dsimp only
  intro hm hmX hM hsize hnest huU huT hμ hν hPoinc hpart hEu hmom hdiff
  let T : TriadicCube d := ⟨m, 0⟩
  let U : TriadicCube d := ⟨m + 1, 0⟩
  let Q := T.toIntegerCube
  let L := (3 : ℝ) ^ m
  let Z := L ^ d * M ^ 2
  let N := (3 : ℕ) ^ smoothingScaleIndex d m
  let r := (3 : ℕ) ^ smoothingCutoffIndex d m
  let k := (m + 7) / 8
  let k' := (m + 8) / 8
  let k₀ := (m + 1) / (32 * d)
  let B := (cornerCube Q.corner (Q.size + N)).vertices
  let f := cubeAverage N (fun x => u (partitionAnchor ω x))
  let w := dirichletSolution (constCond fun _ => σ) (cubeInterior Q) f
  let ε := E * L ^ (-δ)
  let η := L ^ (-b)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL := zero_lt_one.trans_le hL₁
  have hη : 0 < η := Real.rpow_pos_of_pos hL _
  have hη₁ : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (neg_nonpos.2 hb.le)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hXμL : Xμ ≤ L := (le_max_left _ _).trans hmX
  have err (i : Fin 6) := hsmall L ((le_max_right _ _).trans hmX) i
  obtain ⟨hk₀, hk, hbig, -, -⟩ := datum_cap_and_tile_geometry hd hm
  have hk₀' : k₀ ≤ k' := by dsimp only [k₀, k']; omega
  have hk₀m : 16 * k₀ ≤ m := by
    have hn : k₀ * (32 * d) ≤ m + 1 := Nat.div_mul_le_self _ _
    have h₁ := (Nat.mul_le_mul_left k₀ (show 32 ≤ 32 * d by omega)).trans hn
    omega
  obtain ⟨hEf, hF⟩ := hμBound ω hPω m k₀ hU hT u M hm hXμL hk₀' hk₀m hM
    hsize huU hμ hpart hEu hmom
  have hEf' : innerEdgeEnergy (constCond fun _ => σ) Q f ≤ innerEdgeEnergy (cubeCond ω T) Q u + Z * η := by
    refine hEf.trans (add_le_add le_rfl ?_)
    have h := (err 0).2
    change Cμ * L ^ (-bμ) ≤ η at h
    calc
      Cμ * Z * L ^ (-bμ) = Z * (Cμ * L ^ (-bμ)) := by ring
      _ ≤ Z * η := mul_le_mul_of_nonneg_left h hZ
  have hEfin : innerEdgeEnergy (constCond fun _ => σ) Q f ≤ E₀ * Z := by
    refine hEf'.trans ?_
    dsimp only [E₀]
    linarith only [hEu, mul_le_mul_of_nonneg_left hη₁ hZ]
  have hε' : ε ≤ E' * ((3 : ℝ) ^ k) ^ (-c) :=
    (mul_le_mul_of_nonneg_left (domain_rpow_neg_le_mul_tile_rpow hk hδ.le hcδ) hE).trans_eq
      (by dsimp only [E']; ring)
  obtain ⟨v, hvE, hvD⟩ := htrial ω hPω m k k₀ hk₀ hk hbig hsize
    (fun S hS ht => hPoinc S (Or.inr ⟨hS, ht⟩)) hT hε hε' hν f M hM
    (hEfin.trans_eq (by dsimp only [A₂]; field_simp [hσ.ne']; ring)) hF
  have hvE' : innerEdgeEnergy (cubeCond ω T) Q v ≤
      innerEdgeEnergy (constCond fun _ => σ) Q w + Z * η := by
    refine hvE.trans (add_le_add le_rfl ?_)
    have hK := tile_rpow_neg_le_domain_rpow (show m ≤ 8 * k by dsimp [k]; omega) hc.le
    have h := (err 1).2
    change C₂ * L ^ (-(c / 8)) ≤ η at h
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hK hC₂).trans h) hZ]
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrL : (r : ℝ) ≤ L := by
    simpa only [r, Nat.cast_pow, Nat.cast_ofNat] using
      (smoothingCutoffIndex_bounds hd (by omega : 1 ≤ m)).2.2.1
  have hrsmall : ((r : ℝ) + 1) / L ≤ 2 * L ^ (-ζ) := by
    simpa only [r, Nat.cast_pow, Nat.cast_ofNat] using
      (smoothingCutoffIndex_bounds hd (by omega : 1 ≤ m)).2.2.2.1
  have hvD' : (∑ x ∈ crossingClusterVertices ω T, (v x - w x) ^ 2) ≤
      (r : ℝ) ^ 2 * Z * η ^ 2 / 3 := by
    refine hvD.trans ?_
    have hK := tile_sq_div_cutoff_sq_le_domain_inv hd (by omega : 1 ≤ m) hk
    have hK' : ((3 : ℝ) ^ k) ^ 2 ≤ (81 * L ^ (-1 : ℝ)) * (r : ℝ) ^ 2 := by
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      have h : ((3 : ℝ) ^ k / (r : ℝ)) ^ 2 ≤ 81 * L ^ (-1 : ℝ) := by
        simpa only [r, Nat.cast_pow, Nat.cast_ofNat] using hK
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr0)] at h
      exact h
    have h := (err 2).1
    change (243 * C₃) * L ^ (-1 : ℝ) ≤ η ^ 2 at h
    linarith only [mul_le_mul_of_nonneg_left hK' (show 0 ≤ C₃ * Z by positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ (r : ℝ) ^ 2 * Z by positivity)]
  have hdiff' : (∑ x ∈ crossingClusterVertices ω T, (u x - f x) ^ 2) ≤
      (r : ℝ) ^ 2 * Z * η ^ 2 / 6 := by
    have h := (err 5).1
    change (6 * G) * L ^ (-(2 * ζ)) ≤ η ^ 2 at h
    linarith only [hdiff, mul_le_mul_of_nonneg_right h (show 0 ≤ (r : ℝ) ^ 2 * Z by positivity)]
  have hsz : (Q.size : ℝ) = L := by
    change (((3 : ℕ) ^ m : ℕ) : ℝ) = (3 : ℝ) ^ m
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hQB : Q.vertices ⊆ B := by
    intro x hx
    rw [IntegerCube.mem_vertices] at hx ⊢
    intro j
    have hj := hx j
    simp only [cornerCube, Nat.cast_add]
    have hN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    omega
  have hcollar : edgeEnergy (innerCond (cubeCond ω T) Q)
      (crossingClusterVertices ω T ∩ cubeLayer Q (r + 1)) u ≤ Z * η := by
    have hvol := card_cubeLayer_div_le Q (by change 0 < (3 : ℕ) ^ m; positivity) (r + 1)
    rw [hsz] at hvol
    simp only [Nat.cast_add, Nat.cast_one] at hvol
    have hcard : ((cubeLayer Q (r + 1)).card : ℝ) / L ^ d ≤ 4 * (d : ℝ) * L ^ (-ζ) := by
      refine hvol.trans ?_
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hrsmall (by positivity : 0 ≤ 2 * (d : ℝ))).trans_eq (by ring)
    have h := sum_nonneg_le_of_rpow_and_card_decay ((cubeLayer_subset Q _).trans hQB)
      (cubeEnergy ω U u) (cubeEnergy_nonneg U u) hq.le (show 0 < L ^ d by positivity)
      (show 0 ≤ 4 * (d : ℝ) by positivity) hJ₀ hM hL hcard hmom
    have h' := (err 3).2
    change C₄ * L ^ (-(ζ * θ)) ≤ η at h'
    refine (edgeEnergy_cluster_layer_le_sum_cubeEnergy hnest u (r + 1)).trans (h.trans ?_)
    change C₄ * Z * L ^ (-ζ * θ) ≤ Z * η
    rw [neg_mul, mul_comm C₄ Z, mul_assoc]
    exact mul_le_mul_of_nonneg_left h' hZ
  have hw (x : Vertex d) (hx : x ∈ cubeInterior Q) :
      condLaplacian (constCond fun _ => σ) w x = 0 :=
    condLaplacian_dirichletSolution (by omega) _ (fun _ => hσ) _ _ x hx
  have htrace (x : Vertex d) (hx : x ∉ cubeInterior Q) : w x = f x :=
    dirichletSolution_eq_of_not_mem _ _ _ hx
  have hres : 48 * (d : ℝ) * (∑ x ∈ cubeLayer Q (r + 1), ∑ j : Fin d,
      ((f (x + unit j) - w (x + unit j)) - (f x - w x)) ^ 2) ≤ Z * η ^ 2 := by
    have h := sum_layer_residual_grad_le_of_decay hq hγ hγ₁ hγq (by omega : 0 < d) hσ Q
      (by change 0 < (3 : ℕ) ^ m; positivity) w f hw htrace r hM hH hζ.le
      (by rwa [hsz]) (by rwa [hsz])
    dsimp only at h
    rw [hsz] at h
    have h' := (err 4).1
    change (48 * (d : ℝ) * C₆) * L ^ (-(ζ * min θ γ)) ≤ η ^ 2 at h'
    have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 48 * (d : ℝ) by positivity)
    change _ ≤ 48 * (d : ℝ) * (C₆ * Z * L ^ (-(ζ * min θ γ))) at he
    linarith only [he, mul_le_mul_of_nonneg_right h' hZ]
  have hwE := innerEdgeEnergy_dirichletSolution_le (by omega : 1 ≤ d) (fun _ => σ) (fun _ => hσ) Q f
  have hwEn := hwE.trans hEfin
  have hwback := hwE.trans hEf'
  refine ⟨w, fun x hx => condLaplacian_constCond_one_eq_zero (by omega) hσ Q f hx, ?_, ?_⟩
  · rw [innerEdgeEnergy_constCond_eq_mul_innerSqSum] at hwEn ⊢
    rw [one_mul]
    apply (mul_le_mul_iff_right₀ hσ).1
    exact hwEn.trans_eq (by dsimp only [D, A₂]; field_simp [hσ.ne']; ring)
  · have h := sum_sq_cluster_sub_dirichletSolution_le_of_small_errors hP hE₀ hZ hη hη₁
      (hPoinc T (Or.inl rfl)) hr hrL huT hwEn hwback hvE' hvD' hdiff' hres hcollar
    exact h.trans_eq (by dsimp only [C, η]; ring)

end Rigidity.Dirichlet
