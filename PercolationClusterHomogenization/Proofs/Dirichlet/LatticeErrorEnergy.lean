import PercolationClusterHomogenization.Proofs.Dirichlet.LatticeLayerPoincare

/-!
# The energy of the difference between a discrete harmonic function and a comparison function

Let `u` be discrete harmonic at the interior points of an integer cube `Q` of side `3^m`, `w` a
function equal to `u` at the other points of `Q`, `e = u − w` at the interior points and `0`
elsewhere, and `Λ(x) = Σ_j (w(x + e_j) + w(x − e_j) − 2 w(x))` the lattice Laplacian of `w`.
Summation by parts gives `E(e) = Σ_{x interior} e(x) Λ(x)`, `E(e)` the lattice energy of `e`.

Split the interior points into those within `3^l` lattice steps of the boundary and the shells
of points at distance in `[3^k, 3^{k+1})`, `l ≤ k < m`. If `Σ Λ² ≤ A` on the first set and
`Σ Λ² ≤ B / 81^k` on the `k`-th shell, Young's inequality on each piece with the layer Poincaré
inequality `Σ_{layer of width R} e² ≤ 2 R² E(e)` gives `E(e) ≤ 4·9^l A + 96 B / 9^l`, and
`Σ_Q (u − w)² ≤ 2·9^m E(e)`.
-/

open Finset LatticeProb LatticeHC

namespace Rigidity.Dirichlet

open Rigidity.Percolation LatticeProb.Percolation

variable {d : ℕ}

theorem cubeLayer_mono (Q : IntegerCube d) {r r' : ℕ} (h : r ≤ r') :
    cubeLayer Q r ⊆ cubeLayer Q r' := by
  intro x hx
  obtain ⟨hxQ, i, hi⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxQ, i, ?_⟩
  have : (r : ℤ) ≤ r' := by exact_mod_cast h
  rcases hi with hi | hi
  · left
    omega
  · right
    omega

theorem cubeLayer_size_eq_vertices (Q : IntegerCube d) (hd : 0 < d) :
    cubeLayer Q Q.size = Q.vertices := by
  ext x
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).1
  · intro hx
    exact Finset.mem_filter.mpr ⟨hx, ⟨0, hd⟩,
      Or.inl ((IntegerCube.mem_vertices Q x).mp hx ⟨0, hd⟩).2⟩

theorem coversEdges_cubeInterior (Q : IntegerCube d) :
    CoversEdges (cubeInterior Q) Q.vertices := by
  intro x j hx
  rcases hx with hx | hx
  · exact mem_vertices_of_mem_cubeInterior hx
  · exact mem_vertices_of_add_unit_mem_cubeInterior j hx

theorem add_unit_mem_vertices_of_mem_cubeInterior {Q : IntegerCube d} {x : Vertex d} (j : Fin d)
    (hx : x ∈ cubeInterior Q) : x + unit j ∈ Q.vertices := by
  obtain ⟨hQ, hint⟩ := Finset.mem_filter.mp hx
  rw [IntegerCube.mem_vertices] at hQ ⊢
  intro k
  have h1 := hint k
  have h2 := hQ k
  simp only [Pi.add_apply, unit, Pi.single_apply]
  split_ifs <;> omega

theorem sub_unit_mem_vertices_of_mem_cubeInterior {Q : IntegerCube d} {x : Vertex d} (j : Fin d)
    (hx : x ∈ cubeInterior Q) : x - unit j ∈ Q.vertices := by
  obtain ⟨hQ, hint⟩ := Finset.mem_filter.mp hx
  rw [IntegerCube.mem_vertices] at hQ ⊢
  intro k
  have h1 := hint k
  have h2 := hQ k
  simp only [Pi.sub_apply, unit, Pi.single_apply]
  split_ifs <;> omega

/-- The difference `u − w` at the interior points of `Q`, and `0` elsewhere. -/
noncomputable def interiorDifference (Q : IntegerCube d) (u w : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  if x ∈ cubeInterior Q then u x - w x else 0

/-- The lattice Laplacian `Σ_j (w(x + e_j) + w(x − e_j) − 2 w(x))`. -/
noncomputable def latticeSecondDifference (w : Vertex d → ℝ) (x : Vertex d) : ℝ :=
  ∑ j : Fin d, (w (x + unit j) + w (x - unit j) - 2 * w x)

theorem interiorDifference_eq_zero {Q : IntegerCube d} (u w : Vertex d → ℝ) {x : Vertex d}
    (hx : x ∉ cubeInterior Q) : interiorDifference Q u w x = 0 := by
  simp [interiorDifference, hx]

theorem interiorDifference_eq_of_mem {Q : IntegerCube d} {u w : Vertex d → ℝ}
    (hw : ∀ x ∈ Q.vertices, x ∉ cubeInterior Q → w x = u x) {x : Vertex d}
    (hx : x ∈ Q.vertices) : interiorDifference Q u w x = u x - w x := by
  by_cases hxi : x ∈ cubeInterior Q
  · simp [interiorDifference, hxi]
  · simp [interiorDifference, hxi, hw x hx hxi]

/-- **Summation by parts for the difference.** -/
theorem sum_grad_sq_interiorDifference_eq (Q : IntegerCube d) {u w : Vertex d → ℝ}
    (hu : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => (1 : ℝ)) u x = 0)
    (hw : ∀ x ∈ Q.vertices, x ∉ cubeInterior Q → w x = u x) :
    ∑ y ∈ Q.vertices, ∑ j : Fin d,
        (interiorDifference Q u w (y + unit j) - interiorDifference Q u w y) ^ 2 =
      ∑ x ∈ cubeInterior Q, interiorDifference Q u w x * latticeSecondDifference w x := by
  have h := sum_mul_condLaplacian_eq_sum_gradient_mul (constCond fun _ => (1 : ℝ))
    (cubeInterior Q) Q.vertices (interiorDifference Q u w) (interiorDifference Q u w)
    (fun x hx => interiorDifference_eq_zero u w hx) (coversEdges_cubeInterior Q)
  have hL : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => (1 : ℝ))
      (interiorDifference Q u w) x = latticeSecondDifference w x := by
    intro x hx
    have hL0 := hu x hx
    have hxQ := mem_vertices_of_mem_cubeInterior hx
    unfold condLaplacian at hL0 ⊢
    unfold latticeSecondDifference
    simp only [constCond, one_mul] at hL0 ⊢
    have hj : ∀ j : Fin d, (interiorDifference Q u w x - interiorDifference Q u w (x + unit j)) +
        (interiorDifference Q u w x - interiorDifference Q u w (x - unit j)) =
        ((u x - u (x + unit j)) + (u x - u (x - unit j))) +
          (w (x + unit j) + w (x - unit j) - 2 * w x) := by
      intro j
      rw [interiorDifference_eq_of_mem hw hxQ,
        interiorDifference_eq_of_mem hw (add_unit_mem_vertices_of_mem_cubeInterior j hx),
        interiorDifference_eq_of_mem hw (sub_unit_mem_vertices_of_mem_cubeInterior j hx)]
      ring
    simp_rw [hj]
    rw [Finset.sum_add_distrib, hL0, zero_add]
  have hS : ∑ x ∈ cubeInterior Q, interiorDifference Q u w x *
      condLaplacian (constCond fun _ => (1 : ℝ)) (interiorDifference Q u w) x =
      ∑ x ∈ cubeInterior Q, interiorDifference Q u w x * latticeSecondDifference w x :=
    Finset.sum_congr rfl fun x hx => by rw [hL x hx]
  rw [← hS, h]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [constCond, one_mul]
  ring

/-- Young's inequality `|a b| ≤ ε a² + b²/(4ε)`. -/
theorem abs_mul_le_young {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    |a * b| ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  rw [abs_mul, ← sq_abs a, ← sq_abs b]
  have h := sq_nonneg (2 * ε * |a| - |b|)
  have h4 : 0 < 4 * ε := by linarith
  have key : |a| * |b| * (4 * ε) ≤ (ε * |a| ^ 2 + |b| ^ 2 / (4 * ε)) * (4 * ε) := by
    have e : (ε * |a| ^ 2 + |b| ^ 2 / (4 * ε)) * (4 * ε) = 4 * ε ^ 2 * |a| ^ 2 + |b| ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ h4.ne']
      ring
    rw [e]
    nlinarith [h]
  exact le_of_mul_le_mul_right key h4

/-- The points of the interior within `3^l` lattice steps of the boundary. -/
noncomputable def nearInterior (Q : IntegerCube d) (l : ℕ) : Finset (Vertex d) :=
  (cubeInterior Q).filter fun x => x ∈ cubeLayer Q (3 ^ l)

/-- The interior points at lattice distance in `[3^k, 3^{k+1})` from the boundary. -/
noncomputable def interiorShell (Q : IntegerCube d) (k : ℕ) : Finset (Vertex d) :=
  (cubeInterior Q).filter fun x => x ∈ cubeLayer Q (3 ^ (k + 1)) ∧ x ∉ cubeLayer Q (3 ^ k)

private theorem pointwise_shell_cover (Q : IntegerCube d) (hd : 0 < d) {m l : ℕ}
    (hsize : Q.size = 3 ^ m) (f : Vertex d → ℝ) (hf : ∀ x, 0 ≤ f x) {x : Vertex d}
    (hx : x ∈ cubeInterior Q) :
    f x ≤ (if x ∈ nearInterior Q l then f x else 0) +
      ∑ k ∈ Ico l m, if x ∈ interiorShell Q k then f x else 0 := by
  classical
  have hnn : 0 ≤ ∑ k ∈ Ico l m, if x ∈ interiorShell Q k then f x else 0 :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hf x]
  by_cases hN : x ∈ cubeLayer Q (3 ^ l)
  · rw [if_pos (show x ∈ nearInterior Q l from Finset.mem_filter.mpr ⟨hx, hN⟩)]
    linarith
  · have hxm : x ∈ cubeLayer Q (3 ^ m) := by
      rw [← hsize, cubeLayer_size_eq_vertices Q hd]
      exact mem_vertices_of_mem_cubeInterior hx
    have hlm : l < m := by
      by_contra hc
      exact hN (cubeLayer_mono Q (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)) hxm)
    have hex : ∃ k, l ≤ k ∧ x ∈ cubeLayer Q (3 ^ (k + 1)) :=
      ⟨m - 1, by omega, by rw [show m - 1 + 1 = m by omega]; exact hxm⟩
    have hk := Nat.find_spec hex
    have hkm : Nat.find hex < m := by
      have := Nat.find_min' hex ⟨(by omega : l ≤ m - 1),
        (by rw [show m - 1 + 1 = m by omega]; exact hxm : x ∈ cubeLayer Q (3 ^ (m - 1 + 1)))⟩
      omega
    have hnot : x ∉ cubeLayer Q (3 ^ Nat.find hex) := by
      rcases eq_or_lt_of_le hk.1 with heq | hlt
      · rw [← heq]
        exact hN
      · intro hmem
        have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        apply hmin
        refine ⟨by omega, ?_⟩
        rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
        exact hmem
    have hT : x ∈ interiorShell Q (Nat.find hex) :=
      Finset.mem_filter.mpr ⟨hx, hk.2, hnot⟩
    have hterm : f x ≤ ∑ k ∈ Ico l m, if x ∈ interiorShell Q k then f x else 0 := by
      have hmem : Nat.find hex ∈ Ico l m := Finset.mem_Ico.mpr ⟨hk.1, hkm⟩
      have := Finset.single_le_sum (f := fun k => if x ∈ interiorShell Q k then f x else 0)
        (fun k _ => by split_ifs <;> simp [hf x]) hmem
      simpa only [if_pos hT] using this
    have h0 : 0 ≤ (if x ∈ nearInterior Q l then f x else 0) := by split_ifs <;> simp [hf x]
    linarith

private theorem nine_pow_eq (n : ℕ) : (9 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem twentySeven_pow_eq (n : ℕ) : (27 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 3 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem eightyOne_pow_eq (n : ℕ) : (81 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 4 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem geom_third_sum_le (l m : ℕ) :
    ∑ k ∈ Ico l m, ((1 : ℝ) / 3) ^ k ≤ 3 / 2 * ((1 : ℝ) / 3) ^ l := by
  have h := geom_sum_Ico_le_of_lt_one (x := (1 : ℝ) / 3) (m := l) (n := m) (by norm_num)
    (by norm_num)
  calc ∑ k ∈ Ico l m, ((1 : ℝ) / 3) ^ k ≤ ((1 : ℝ) / 3) ^ l / (1 - 1 / 3) := h
    _ = 3 / 2 * ((1 : ℝ) / 3) ^ l := by ring

/-- **Energy of the difference.** -/
theorem sum_sq_sub_le_of_shell_bounds (Q : IntegerCube d) (hd : 0 < d) {m l : ℕ}
    (hsize : Q.size = 3 ^ m) {u w : Vertex d → ℝ}
    (hu : ∀ x ∈ cubeInterior Q, condLaplacian (constCond fun _ => (1 : ℝ)) u x = 0)
    (hw : ∀ x ∈ Q.vertices, x ∉ cubeInterior Q → w x = u x) {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∑ x ∈ nearInterior Q l, latticeSecondDifference w x ^ 2 ≤ A)
    (hB : ∀ k, l ≤ k → k < m →
      ∑ x ∈ interiorShell Q k, latticeSecondDifference w x ^ 2 ≤ B * ((1 : ℝ) / 81) ^ k) :
    ∑ x ∈ Q.vertices, (u x - w x) ^ 2 ≤
      2 * (9 : ℝ) ^ m * (4 * (9 : ℝ) ^ l * A + 96 * B * ((1 : ℝ) / 9) ^ l) := by
  classical
  set e := interiorDifference Q u w with he
  set Λ := latticeSecondDifference w with hΛ
  set D := ∑ y ∈ Q.vertices, ∑ j : Fin d, (e (y + unit j) - e y) ^ 2 with hD
  have he0 : ∀ x, x ∉ cubeInterior Q → e x = 0 := fun x hx => interiorDifference_eq_zero u w hx
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlayer : ∀ R : ℕ, ∑ x ∈ cubeLayer Q R, e x ^ 2 ≤ 2 * (R : ℝ) ^ 2 * D :=
    fun R => sum_sq_cubeLayer_le Q R e he0
  have hDeq : D = ∑ x ∈ cubeInterior Q, e x * Λ x := sum_grad_sq_interiorDifference_eq Q hu hw
  -- the near part
  have hε : (0 : ℝ) < 1 / (8 * (9 : ℝ) ^ l) := by positivity
  have hnear : ∑ x ∈ nearInterior Q l, |e x * Λ x| ≤ D / 4 + 2 * (9 : ℝ) ^ l * A := by
    have h1 : ∑ x ∈ nearInterior Q l, |e x * Λ x| ≤ ∑ x ∈ nearInterior Q l,
        (1 / (8 * (9 : ℝ) ^ l) * e x ^ 2 + Λ x ^ 2 / (4 * (1 / (8 * (9 : ℝ) ^ l)))) :=
      Finset.sum_le_sum fun x _ => abs_mul_le_young hε _ _
    have h2 : ∑ x ∈ nearInterior Q l, e x ^ 2 ≤ 2 * (9 : ℝ) ^ l * D := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
        fun x _ _ => sq_nonneg (e x)).trans ?_
      refine (hlayer (3 ^ l)).trans (le_of_eq ?_)
      push_cast
      rw [nine_pow_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1
    have h9 : (0 : ℝ) < (9 : ℝ) ^ l := by positivity
    have e1 : 1 / (8 * (9 : ℝ) ^ l) * (2 * (9 : ℝ) ^ l * D) = D / 4 := by
      field_simp
      ring
    have e2 : (∑ x ∈ nearInterior Q l, Λ x ^ 2) / (4 * (1 / (8 * (9 : ℝ) ^ l))) =
        2 * (9 : ℝ) ^ l * ∑ x ∈ nearInterior Q l, Λ x ^ 2 := by
      field_simp
      ring
    calc ∑ x ∈ nearInterior Q l, |e x * Λ x|
        ≤ 1 / (8 * (9 : ℝ) ^ l) * ∑ x ∈ nearInterior Q l, e x ^ 2 +
          (∑ x ∈ nearInterior Q l, Λ x ^ 2) / (4 * (1 / (8 * (9 : ℝ) ^ l))) := h1
      _ ≤ 1 / (8 * (9 : ℝ) ^ l) * (2 * (9 : ℝ) ^ l * D) +
          2 * (9 : ℝ) ^ l * A := by
          rw [e2]
          exact add_le_add (mul_le_mul_of_nonneg_left h2 hε.le)
            (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = D / 4 + 2 * (9 : ℝ) ^ l * A := by rw [e1]
  -- the shells
  have hshell : ∀ k, l ≤ k → k < m → ∑ x ∈ interiorShell Q k, |e x * Λ x| ≤
      (1 : ℝ) / 8 * ((3 : ℝ) ^ l * ((1 : ℝ) / 3) ^ k) * D +
        36 * B * (((1 : ℝ) / 3) ^ l * ((1 : ℝ) / 3) ^ k) := by
    intro k hlk hkm
    have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h3l : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
    set ε : ℝ := (3 : ℝ) ^ l / (144 * (27 : ℝ) ^ k) with hεdef
    have hεpos : 0 < ε := by positivity
    have h1 : ∑ x ∈ interiorShell Q k, |e x * Λ x| ≤
        ε * ∑ x ∈ interiorShell Q k, e x ^ 2 + (∑ x ∈ interiorShell Q k, Λ x ^ 2) / (4 * ε) := by
      refine (Finset.sum_le_sum fun x _ => abs_mul_le_young hεpos (e x) (Λ x)).trans
        (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have h2 : ∑ x ∈ interiorShell Q k, e x ^ 2 ≤ 18 * (9 : ℝ) ^ k * D := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2.1) fun x _ _ => sq_nonneg (e x)).trans ?_
      refine (hlayer (3 ^ (k + 1))).trans (le_of_eq ?_)
      push_cast
      rw [nine_pow_eq, pow_succ]
      ring
    have h4 := hB k hlk hkm
    have e1 : ε * (18 * (9 : ℝ) ^ k * D) =
        (1 : ℝ) / 8 * ((3 : ℝ) ^ l * ((1 : ℝ) / 3) ^ k) * D := by
      rw [hεdef, twentySeven_pow_eq, nine_pow_eq, one_div_pow]
      field_simp
      ring
    have e2 : B * ((1 : ℝ) / 81) ^ k / (4 * ε) =
        36 * B * (((1 : ℝ) / 3) ^ l * ((1 : ℝ) / 3) ^ k) := by
      rw [hεdef, one_div_pow, one_div_pow, one_div_pow, eightyOne_pow_eq, twentySeven_pow_eq]
      field_simp
      ring
    calc ∑ x ∈ interiorShell Q k, |e x * Λ x|
        ≤ ε * ∑ x ∈ interiorShell Q k, e x ^ 2 +
          (∑ x ∈ interiorShell Q k, Λ x ^ 2) / (4 * ε) := h1
      _ ≤ ε * (18 * (9 : ℝ) ^ k * D) + B * ((1 : ℝ) / 81) ^ k / (4 * ε) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hεpos.le)
            (div_le_div_of_nonneg_right h4 (by positivity))
      _ = _ := by rw [e1, e2]
  -- the cover of the interior
  have hcover : D ≤ ∑ x ∈ nearInterior Q l, |e x * Λ x| +
      ∑ k ∈ Ico l m, ∑ x ∈ interiorShell Q k, |e x * Λ x| := by
    rw [hDeq]
    calc ∑ x ∈ cubeInterior Q, e x * Λ x ≤ ∑ x ∈ cubeInterior Q, |e x * Λ x| :=
          Finset.sum_le_sum fun x _ => le_abs_self _
      _ ≤ ∑ x ∈ cubeInterior Q, ((if x ∈ nearInterior Q l then |e x * Λ x| else 0) +
            ∑ k ∈ Ico l m, if x ∈ interiorShell Q k then |e x * Λ x| else 0) :=
          Finset.sum_le_sum fun x hx => pointwise_shell_cover Q hd hsize
            (fun y => |e y * Λ y|) (fun y => abs_nonneg _) hx
      _ = ∑ x ∈ nearInterior Q l, |e x * Λ x| +
            ∑ k ∈ Ico l m, ∑ x ∈ interiorShell Q k, |e x * Λ x| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm (s := cubeInterior Q)]
          congr 1
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x
            simp only [nearInterior, Finset.mem_filter]
            constructor
            · rintro ⟨hx, h⟩
              exact h
            · intro h
              exact ⟨h.1, h⟩
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x
            simp only [interiorShell, Finset.mem_filter]
            constructor
            · rintro ⟨hx, h⟩
              exact h
            · intro h
              exact ⟨h.1, h⟩
  have hshells : ∑ k ∈ Ico l m, ∑ x ∈ interiorShell Q k, |e x * Λ x| ≤
      3 / 16 * D + 54 * B * ((1 : ℝ) / 9) ^ l := by
    have hgeom := geom_third_sum_le l m
    calc ∑ k ∈ Ico l m, ∑ x ∈ interiorShell Q k, |e x * Λ x|
        ≤ ∑ k ∈ Ico l m, ((1 : ℝ) / 8 * ((3 : ℝ) ^ l * ((1 : ℝ) / 3) ^ k) * D +
            36 * B * (((1 : ℝ) / 3) ^ l * ((1 : ℝ) / 3) ^ k)) :=
          Finset.sum_le_sum fun k hk =>
            hshell k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      _ = (1 : ℝ) / 8 * (3 : ℝ) ^ l * D * ∑ k ∈ Ico l m, ((1 : ℝ) / 3) ^ k +
            36 * B * ((1 : ℝ) / 3) ^ l * ∑ k ∈ Ico l m, ((1 : ℝ) / 3) ^ k := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (1 : ℝ) / 8 * (3 : ℝ) ^ l * D * (3 / 2 * ((1 : ℝ) / 3) ^ l) +
            36 * B * ((1 : ℝ) / 3) ^ l * (3 / 2 * ((1 : ℝ) / 3) ^ l) :=
          add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity))
            (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = 3 / 16 * D + 54 * B * ((1 : ℝ) / 9) ^ l := by
          rw [show ((1 : ℝ) / 9) ^ l = ((1 : ℝ) / 3) ^ l * ((1 : ℝ) / 3) ^ l by
            rw [← mul_pow]; norm_num]
          have h3 : (3 : ℝ) ^ l * ((1 : ℝ) / 3) ^ l = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination (3 / 16 * D) * h3
  have hDbound : D ≤ 4 * (9 : ℝ) ^ l * A + 96 * B * ((1 : ℝ) / 9) ^ l := by
    have := hcover.trans (add_le_add hnear hshells)
    have hA0 : 0 ≤ A := (Finset.sum_nonneg fun x _ => sq_nonneg (Λ x)).trans hA
    have h9A : 0 ≤ (9 : ℝ) ^ l * A := mul_nonneg (by positivity) hA0
    linarith [this, h9A]
  -- the sum over the cube
  have hall : ∑ x ∈ Q.vertices, (u x - w x) ^ 2 = ∑ x ∈ cubeLayer Q (3 ^ m), e x ^ 2 := by
    rw [← hsize, cubeLayer_size_eq_vertices Q hd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [he, interiorDifference_eq_of_mem hw hx]
  rw [hall]
  calc ∑ x ∈ cubeLayer Q (3 ^ m), e x ^ 2 ≤ 2 * ((3 ^ m : ℕ) : ℝ) ^ 2 * D := hlayer (3 ^ m)
    _ = 2 * (9 : ℝ) ^ m * D := by
        push_cast
        rw [← pow_mul, mul_comm m 2, pow_mul]
        norm_num
    _ ≤ 2 * (9 : ℝ) ^ m * (4 * (9 : ℝ) ^ l * A + 96 * B * ((1 : ℝ) / 9) ^ l) :=
        mul_le_mul_of_nonneg_left hDbound (by positivity)

end Rigidity.Dirichlet
