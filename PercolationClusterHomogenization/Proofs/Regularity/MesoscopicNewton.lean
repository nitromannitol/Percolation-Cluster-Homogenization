import PercolationClusterHomogenization.Proofs.Regularity.MesoscopicExcessTransfer
import PercolationClusterHomogenization.Proofs.Regularity.GeneralMesoscopicTwoMain
import PercolationClusterHomogenization.Proofs.Regularity.CoarseNewtonTop
import PercolationClusterHomogenization.Proofs.Regularity.CoarseningOrderZero
import PercolationClusterHomogenization.Proofs.Regularity.LatticeNewtonKIteration

/-!
# All-order cluster excess decay for the lattice Newton polynomial spaces

Apply the lattice iteration at a fixed interior radius. Order-zero decay controls
both coarsening errors, while the partition moments control the outer excess.
-/

namespace Rigidity.Proofs.Regularity

open Finset LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External

variable {d : ℕ}

/-- The deterministic transfer underlying the higher-order mesoscopic estimate. -/
theorem exists_mesoscopicLatticeNewtonDecay_of_power [NeZero d] (k : ℕ) {A α K K₀ K₁ K₂ L β : ℝ}
    (hA : 2 ≤ A) (hα : 0 < α) (hα₁ : α ≤ 1) (hαβ : α ≤ β) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L) :
    ∃ Z C' : ℝ, 1 ≤ Z ∧ 0 < C' ∧ ∀ {ω : Configuration d}
      (hP : PartitionEvent ω) (h : HasUniqueInfiniteOpenComponent ω)
      {X R S : ℝ} (u : uniqueInfiniteComponent h → ℝ),
      let C := uniqueInfiniteComponent h
      let D₀ (r : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)
      let Dk (r : ℝ) := ⨅ w : clusterLatticeNewtonHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
      1 ≤ X → IsHarmonicInBall C R u → CubeHarmonicApproximationAtPower C A α K X β →
      (∀ r : ℝ, X ≤ r → r ≤ R / 2 → D₀ r ≤ K₀ * (r / R) * D₀ R) →
      0 ≤ S → Real.sqrt d * S ≤ R / 4 →
      (∀ y : Vertex d, dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding 0) < R →
        (3 : ℝ) ^ (partitionCube ω y).scale ≤ S) →
      (∑ y ∈ latticeBallPointsD 0 R, (3 : ℝ) ^ (partitionCube ω y).scale ≤ K₁ * R ^ d) →
      (∑ y ∈ latticeBallPointsD 0 R, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ d ≤ K₂ * R ^ d) →
      (∀ (c : (Fin d →₀ ℕ) → ℝ) (a : ℝ),
        (∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0) →
        ∀ y z : Vertex d, (∀ i, |(y i : ℝ)| ≤ R) → (∀ i, |(z i : ℝ)| ≤ R) →
          |latticeNewtonSum k c y - latticeNewtonSum k c z| ≤
            (L / R * clusterBallVolumeL2 C R (fun x => latticeNewtonSum k c x.val - a)) *
              ∑ i, |(y i : ℝ) - (z i : ℝ)|) →
      ∀ r : ℝ, Z * X ≤ r → r ≤ R / 2 →
        Dk r ≤ C' * ((r / R) ^ (k + 1) * Dk R + r ^ (1 - α) * (D₀ R / R)) := by
  obtain ⟨Xlat, J, hXlat, hJ, hIter⟩ := armstrongDario_lemma_7_2_latticeNewtonHarmonic d k hA hα
  let M : ℝ := 5 ^ d
  let q := 8 * A ^ 2
  let V := max (meanValueScale d) (max (6 * Real.sqrt d) 3)
  let Z := max (A * q * Xlat) (max (q * V) (max J 1))
  let b := meanValueConst d * (2 * Real.sqrt d) ^ d * q ^ d
  let H := b * (Real.sqrt K₂ + d * K₁ * L)
  let N := K * K₀ * A
  let B := b * (d * K₁) * L + coarseTopConstD d * (K * K₀ * (A + 1))
  let Z' := N + K * K₀
  let C' := M * J * q ^ (k + 1) * H + (N + M * J * q ^ (k + 1) * B + M * J * Z') +
    Real.sqrt ((2 * q) ^ d) * (2 * q) ^ (k + 1) + 1
  have hA₁ : 1 ≤ A := by linarith
  have hA₀ : 0 < A := by linarith
  have hq₀ : 0 < q := by dsimp [q]; positivity
  have hq₁ : 1 ≤ q := by dsimp [q]; nlinarith only [hA₁, sq_nonneg (A - 1)]
  have hZ : 1 ≤ Z := (le_max_right J 1).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hV : 3 ≤ V := (le_max_right _ _).trans (le_max_right _ _)
  have hb : 0 ≤ b := by dsimp [b]; have := meanValueConst_nonneg d; positivity
  have hB : 0 ≤ B := by dsimp [B]; have := coarseTopConstD_nonneg d; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨Z, C', hZ, hC', ?_⟩
  intro ω hP h X R S u
  dsimp only
  intro hX hu happ hzero hS₀ hS hsize hm₁ hm₂ hLip r hr hrR
  let C := uniqueInfiniteComponent h
  let U : latticeComponent d → ℝ := fun x => partitionCoarse C u x.val
  let D₀ (s : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C s (u - fun _ => a)
  let Dk (s : ℝ) := ⨅ w : clusterLatticeNewtonHarmonicPoly C k, clusterBallVolumeL2 C s (u - w)
  let G := D₀ R / R
  let P := latticeNewtonHarmonicPoly d k
  let F := componentBallSeminorm (latticeComponent d) 0
  let T := R / q
  let X' := max X Xlat
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hX' : X ≤ X' := le_max_left _ _
  have hX'X : X' ≤ Xlat * X := max_le (le_mul_of_one_le_left hX₀ hXlat)
    (le_mul_of_one_le_right (zero_le_one.trans hXlat) hX)
  have hZr : Z ≤ r := (le_mul_of_one_le_right (zero_le_one.trans hZ) hX).trans hr
  have hr₁ := hZ.trans hZr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hrR' : r ≤ R := by linarith
  have hR₁ := hr₁.trans hrR'
  have hR₀ := zero_lt_one.trans_le hR₁
  have hT₀ : 0 < T := by dsimp [T]; positivity
  have hRT : R / T = q := by dsimp [T]; field_simp
  have hTR : T ≤ R := by dsimp [T]; exact div_le_self hR₀.le hq₁
  have hV_T : V ≤ T := by
    have hqV : q * V ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
    exact (le_div_iff₀ hq₀).2 (by linarith only [hqV.trans (hZr.trans hrR')])
  have hAX'T : A * X' ≤ T := by
    apply (le_div_iff₀ hq₀).2
    have hz₀ : A * q * Xlat ≤ Z := le_max_left _ _
    have hz := mul_le_mul_of_nonneg_right hz₀ hX₀
    have hb := mul_le_mul_of_nonneg_left hX'X (show 0 ≤ A * q by positivity)
    nlinarith only [hz.trans (hr.trans hrR'), hb]
  have hAXT : A * X ≤ T := (mul_le_mul_of_nonneg_left hX' hA₀.le).trans hAX'T
  have hX_T : X ≤ T := (le_mul_of_one_le_left hX₀ hA₁).trans hAXT
  have hAq : 2 * A ≤ q := by
    dsimp [q]
    nlinarith only [hA, sq_nonneg (A - 1)]
  have hTbig : T ≤ R / (2 * A) := div_le_div_of_nonneg_left hR₀.le (by positivity) hAq
  have hTh : T ≤ R / 2 := hTbig.trans (div_le_div_of_nonneg_left hR₀.le (by norm_num) (by linarith))
  have h4T : 4 * T ≤ R / (2 * A ^ 2) := le_of_eq (by
    dsimp only [T, q]
    field_simp
    ring)
  have h4T' : 4 * T ≤ R / 2 := h4T.trans
    (div_le_div_of_nonneg_left hR₀.le (by norm_num) (by nlinarith only [hA, sq_nonneg (A - 1)]))
  have hRbig : 2 * A ^ 2 * X ≤ R := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A ^ 2)).1
      ((hX_T.trans (by linarith : T ≤ 4 * T)).trans h4T)
    linarith only [this]
  have hG : 0 ≤ G := div_nonneg (clusterBallVolumeL2_iInf_nonneg C R u) hR₀.le
  have hDk : 0 ≤ Dk R := le_ciInf fun _ => Real.sqrt_nonneg _
  obtain ⟨hosc, hclose, hdist⟩ := coarsening_le_of_orderZeroDecay_of_power C hA hK hX hRbig happ u hu hzero
  have htopOsc : ballExcess F (clusterConstants (latticeComponent d)) T U / T ≤ N * G := by
    apply (div_le_iff₀ hT₀).2
    exact (hosc T hX_T hTbig).trans_eq (by dsimp only [N]; ring)
  let E := K / T * D₀ T
  have hE : 0 ≤ E := mul_nonneg (div_nonneg hK hT₀.le) (clusterBallVolumeL2_iInf_nonneg C T u)
  have hEG : E ≤ K * K₀ * G := by
    calc
      _ ≤ K / T * (K₀ * (T / R) * D₀ R) :=
        mul_le_mul_of_nonneg_left (hzero T hX_T hTh) (by positivity)
      _ = _ := by dsimp only [G]; field_simp
  have htop := latticeNewtonExcess_le_of_coarsening k hP h u hR₁
    ((le_max_left _ _).trans hV_T) ((le_max_left _ _).trans ((le_max_right _ _).trans hV_T))
    (hV.trans hV_T) h4T' hS₀ hS hK₁ hK₂ hL hsize hm₁ hm₂ hLip
  have htopDist : ballDist F (latticeHarmonicClass 0 (4 * T)) (4 * T) U ≤
      R ^ (1 - α) * (K * K₀ * (A + 1) * G) := by
    have h4Tdiv : 4 * T ≤ R / (2 * A) / A := h4T.trans_eq (by field_simp)
    exact (hdist (4 * T) (hX_T.trans (by linarith)) h4Tdiv).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
        (by positivity))
  have htop' : ballExcess F P T U ≤ H * Dk R + B * R ^ (1 - α) * G := by
    dsimp only at htop
    rw [hRT] at htop
    have hcoef : L / R ≤ L := div_le_self hL hR₁
    have hb' : b * (Real.sqrt K₂ + d * K₁ * (L / R)) ≤ H :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoef (by positivity))) hb
    have h₁ := mul_le_mul_of_nonneg_right hb' hDk
    have h₂ := mul_le_mul_of_nonneg_left htopDist (coarseTopConstD_nonneg d)
    have h₃ := le_mul_of_one_le_right (show 0 ≤ b * (d * K₁) * L * G by positivity)
      (Real.one_le_rpow hR₁ (by linarith : 0 ≤ 1 - α))
    change ballExcess F P T U ≤ b * (d * K₁) * (L / R) * D₀ R +
      b * (Real.sqrt K₂ + d * K₁ * (L / R)) * Dk R +
        coarseTopConstD d * ballDist F (latticeHarmonicClass 0 (4 * T)) (4 * T) U at htop
    rw [show b * (d * K₁) * (L / R) * D₀ R = b * (d * K₁) * L * G by dsimp only [G]; ring] at htop
    dsimp only [B]
    linarith only [htop, h₁, h₂, h₃]
  by_cases hrT : r ≤ T / 2
  · obtain ⟨happT, -, -⟩ := happ T hAXT u (hu.of_le hTR)
    have hX'T : X' ≤ T / A := (le_div_iff₀ hA₀).2 (by linarith only [hAX'T])
    have hAqOne : 1 ≤ A * q := hq₁.trans (le_mul_of_one_le_left hq₀.le hA₁)
    have hXlatZ : Xlat ≤ Z := (le_mul_of_one_le_left (zero_le_one.trans hXlat) hAqOne).trans
      (le_max_left _ _)
    have hX'r : X' ≤ r := (hX'X.trans (mul_le_mul_of_nonneg_right hXlatZ hX₀)).trans hr
    have hJr : J ≤ r := ((le_max_left J 1).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hZr
    have hl := hIter T X' E U (le_max_right _ _) hX'T hE (happT.mono_scale hX')
      r (max_le hX'r hJr) hrT
    have hrX : X ≤ r := hX'.trans hX'r
    have hclose' := hclose r hrX (le_trans (by linarith : r ≤ T) hTbig)
    have hcloseRate : clusterBallVolumeL2 C r (u - fun x => partitionCoarse C u x.val) ≤
        N * (r ^ (1 - α) * G) := by
      refine hclose'.trans ?_
      have hrate := Real.rpow_le_rpow_of_exponent_le hr₁ (show 1 - β ≤ 1 - α by linarith)
      have h := mul_le_mul_of_nonneg_left hrate (mul_nonneg hN hG)
      change N * G * r ^ (1 - β) ≤ N * (r ^ (1 - α) * G)
      exact h.trans_eq (by ring)
    have hstep := clusterExcess_latticeNewton_le C k u (partitionCoarse C u) hr₁
    have hU : ballExcess F (clusterConstants (latticeComponent d)) T U / T + E / r ≤ Z' * G := by
      have h := (div_le_self hE hr₁).trans hEG
      dsimp only [Z']
      linarith only [htopOsc, h]
    have hbound := clusterExcess_le_of_coarsened_decay_of_rate k hα.le hr₁ hrR' hT₀ hRT hG
      hJ.le hB htop' hl hU hcloseRate (show 0 ≤ M by positivity) hstep
    calc
      _ ≤ _ := hbound
      _ ≤ _ := by
        rw [mul_add C']
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [C']
          linarith only [show 0 ≤ (N + M * J * q ^ (k + 1) * B + M * J * Z') by
            dsimp [Z']; positivity, show 0 ≤ Real.sqrt ((2 * q) ^ d) * (2 * q) ^ (k + 1) by positivity]
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp only [C']
          linarith only [show 0 ≤ M * J * q ^ (k + 1) * H by positivity,
            show 0 ≤ Real.sqrt ((2 * q) ^ d) * (2 * q) ^ (k + 1) by positivity]
  · have hratio : R / r ≤ 2 * q := by
      rw [div_le_iff₀ hr₀]
      have he : R = q * T := by dsimp [T]; field_simp
      rw [he]
      nlinarith only [show T < 2 * r by linarith, hq₀]
    have hmono := iInf_clusterBallVolumeL2_le_of_leD C hr₀ hrR' u (fun w : clusterLatticeNewtonHarmonicPoly C k => w.val)
    rw [zero_add] at hmono
    have hmult := Real.sqrt_le_sqrt (pow_le_pow_left₀ (div_nonneg hR₀.le hr₀.le) hratio d)
    have hb : 1 ≤ (2 * q) ^ (k + 1) * (r / R) ^ (k + 1) := by
      rw [← mul_pow]
      apply one_le_pow₀
      rw [← mul_div_assoc, le_div_iff₀ hR₀, one_mul]
      exact (div_le_iff₀ hr₀).1 hratio
    calc
      _ ≤ Real.sqrt ((R / r) ^ d) * Dk R := hmono
      _ ≤ Real.sqrt ((2 * q) ^ d) * Dk R := mul_le_mul_of_nonneg_right hmult hDk
      _ ≤ (Real.sqrt ((2 * q) ^ d) * Dk R) * ((2 * q) ^ (k + 1) * (r / R) ^ (k + 1)) :=
        le_mul_of_one_le_right (by positivity) hb
      _ = (Real.sqrt ((2 * q) ^ d) * (2 * q) ^ (k + 1)) * ((r / R) ^ (k + 1) * Dk R) := by ring
      _ ≤ _ := by
        have hac : Real.sqrt ((2 * q) ^ d) * (2 * q) ^ (k + 1) ≤ C' := by
          dsimp only [C']
          linarith only [show 0 ≤ M * J * q ^ (k + 1) * H by positivity,
            show 0 ≤ (N + M * J * q ^ (k + 1) * B + M * J * Z') by dsimp [Z']; positivity]
        exact (mul_le_mul_of_nonneg_right hac (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (show 0 ≤ r ^ (1 - α) * G by positivity)) hC'.le)

/-- The deterministic transfer underlying the higher-order mesoscopic estimate. -/
theorem exists_mesoscopicLatticeNewtonDecay [NeZero d] (k : ℕ) {A α K K₀ K₁ K₂ L : ℝ}
    (hA : 2 ≤ A) (hα : 0 < α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL : 0 ≤ L) :
    ∃ Z C' : ℝ, 1 ≤ Z ∧ 0 < C' ∧ ∀ {ω : Configuration d}
      (hP : PartitionEvent ω) (h : HasUniqueInfiniteOpenComponent ω)
      {X R S : ℝ} (u : uniqueInfiniteComponent h → ℝ),
      let C := uniqueInfiniteComponent h
      let D₀ (r : ℝ) := ⨅ a : ℝ, clusterBallVolumeL2 C r (u - fun _ => a)
      let Dk (r : ℝ) := ⨅ w : clusterLatticeNewtonHarmonicPoly C k, clusterBallVolumeL2 C r (u - w)
      1 ≤ X → IsHarmonicInBall C R u → CubeHarmonicApproximationAt C A α K X →
      (∀ r : ℝ, X ≤ r → r ≤ R / 2 → D₀ r ≤ K₀ * (r / R) * D₀ R) →
      0 ≤ S → Real.sqrt d * S ≤ R / 4 →
      (∀ y : Vertex d, dist (latticeEuclideanEmbedding y) (latticeEuclideanEmbedding 0) < R →
        (3 : ℝ) ^ (partitionCube ω y).scale ≤ S) →
      (∑ y ∈ latticeBallPointsD 0 R, (3 : ℝ) ^ (partitionCube ω y).scale ≤ K₁ * R ^ d) →
      (∑ y ∈ latticeBallPointsD 0 R, ((3 : ℝ) ^ (partitionCube ω y).scale) ^ d ≤ K₂ * R ^ d) →
      (∀ (c : (Fin d →₀ ℕ) → ℝ) (a : ℝ),
        (∀ x, latticeLaplacian (latticeNewtonSum k c) x = 0) →
        ∀ y z : Vertex d, (∀ i, |(y i : ℝ)| ≤ R) → (∀ i, |(z i : ℝ)| ≤ R) →
          |latticeNewtonSum k c y - latticeNewtonSum k c z| ≤
            (L / R * clusterBallVolumeL2 C R (fun x => latticeNewtonSum k c x.val - a)) *
              ∑ i, |(y i : ℝ) - (z i : ℝ)|) →
      ∀ r : ℝ, Z * X ≤ r → r ≤ R / 2 →
        Dk r ≤ C' * ((r / R) ^ (k + 1) * Dk R + r ^ (1 - α) * (D₀ R / R)) := by
  obtain ⟨Z, C, hZ, hC, h⟩ :=
    exists_mesoscopicLatticeNewtonDecay_of_power (d := d) k hA hα hα₁ hα₁ hK hK₀ hK₁ hK₂ hL
  refine ⟨Z, C, hZ, hC, ?_⟩
  intro ω hP hinf X R S u
  dsimp only
  intro hX hu happ
  exact h hP hinf u hX hu happ.power_one

end Rigidity.Proofs.Regularity
