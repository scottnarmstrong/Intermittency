module

public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Points.Similarity.OneScale
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Points.Similarity.Absorption
import ScalarMultifractal.Points.Similarity.OneScaleLower

/-!
# Refined similarity for one function and one measure

Source: `sections/08-points.tex:50-56` (Steps 4 and 5 of the proof of Proposition 8.1). If a continuous function and a
finite measure satisfy the two cell inequalities (e.pt.cell) at all scales `-l` with `l ≥ N/2`, then the averages at
the scale `-N` of the gradients and of the increments are comparable with `3^{γqN}` times that of the masses, up to a
power of `N + 3` and the error `3^{-3N/8} m(D)^q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The averages of the masses in the notation of the cell averages of a measure. -/
theorem cellDensityAvg_eq_massAvg (m : Measure (Vec d)) {q : ℝ} (hq : 0 < q) {N : ℕ} (h : -(N : ℤ) ≤ -2) :
    cellDensityAvg m q hq 0 (-2) (-(N : ℤ)) h = massAvg m q N :=
  cellDensityAvg_eq_sum m hq h

/-- The averages of the masses of a finite measure are finite. -/
theorem massAvg_ne_top (m : Measure (Vec d)) [IsFiniteMeasure m] {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 2 ≤ N) :
    massAvg m q N ≠ ⊤ := by
  refine ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun z _ ↦ ENNReal.rpow_ne_top_of_nonneg hq.le
    (ENNReal.div_ne_top (measure_ne_top _ _) (volume_cube_pos _ _).ne')) (card_ne_zero hN)

/-- The absorption, in the notation of the lower bounds: `E₀` is the average of the masses at the scale `-N₀`. -/
private theorem absorb {q A C γ L X e : ℝ} {N N₀ k : ℕ} (hq : 0 < q) (hA : 0 ≤ A) (hC : 0 < C) (hX : 0 < X)
    (h1 : C * 9 ^ d * ((A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q *
        (C * (A * ((N₀ : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N₀) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q) ≤ 1 / 2)
    (h2 : (3 : ℝ) ^ (γ * q * N) * (2 * (C * (A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q *
        (3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2))))) ≤ X ^ L)
    (h3 : (3 : ℝ) ^ (γ * q * N) * (3 * (C * (3 : ℝ) ^ (-((1 - q) * N₀)))) ≤ X ^ L * e)
    {E E₀ Y Mq : ℝ≥0∞} (hE : E ≤ E₀) (ht : E₀ ≠ ⊤)
    (h : E₀ ≤ ENNReal.ofReal (A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q * (ENNReal.ofReal C *
        (ENNReal.ofReal ((3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))) * Y +
          ENNReal.ofReal (C * (A * ((N₀ : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N₀) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q *
            (9 ^ d * E₀ + ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N₀))) * Mq))) +
          ENNReal.ofReal (C * (3 : ℝ) ^ (-((1 - q) * N₀))) * Mq) :
    ENNReal.ofReal ((3 : ℝ) ^ (γ * q * N)) * E ≤ ENNReal.ofReal (X ^ L) * (Y + ENNReal.ofReal e * Mq) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le] at h
  set T : ℝ := (A * ((N₀ : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * N₀))) ^ q
  set b : ℝ := (C * (A * ((N₀ : ℝ) + k + 3) ^ 24 * (3 : ℝ) ^ (γ * N₀) * (3 : ℝ) ^ (-(k : ℝ)))) ^ q
  set a : ℝ := (3 : ℝ) ^ (2 * ((d : ℝ) * (k + 2)))
  set bd : ℝ := C * (3 : ℝ) ^ (-((1 - q) * N₀))
  set g : ℝ := (3 : ℝ) ^ (γ * q * N)
  have hT : 0 ≤ T := by positivity
  have hb : 0 ≤ b := by positivity
  have ha : 0 ≤ a := by positivity
  have hg : 0 ≤ g := by positivity
  have hbd0 : 0 ≤ bd := by positivity
  clear_value T b a bd g
  have h9 : (9 : ℝ≥0∞) ^ d = ENNReal.ofReal (9 ^ d) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hc : ENNReal.ofReal C * 9 ^ d * (ENNReal.ofReal T * ENNReal.ofReal b) ≤ 1 / 2 := by
    rw [h9, ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hD : (1 : ℝ≥0∞) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  have key := le_of_absorb ht hD hc h
  calc ENNReal.ofReal g * E ≤ ENNReal.ofReal g * (2 * (ENNReal.ofReal C * ENNReal.ofReal T * ENNReal.ofReal a) * Y +
        3 * (ENNReal.ofReal bd * Mq)) := by gcongr; exact hE.trans key
    _ = ENNReal.ofReal (g * (2 * (C * T * a))) * Y + ENNReal.ofReal (g * (3 * bd)) * Mq := by
        rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (by positivity : 0 ≤ C * T),
          ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hg, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (X ^ L) * Y + ENNReal.ofReal (X ^ L * e) * Mq := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- **Refined similarity for one function and one measure.** -/
theorem exists_one_realization (d : ℕ) [NeZero d] {q A : ℝ} (hq : 0 < q) (hq2 : q ≤ 1 / 2) (hA : 0 ≤ A) :
    ∃ (L : ℝ) (N₁ : ℕ), 0 ≤ L ∧ 2 ≤ N₁ ∧ ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 / 4 → ∀ {u : Vec d → ℝ}, Continuous u →
    ∀ (m : Measure (Vec d)) [IsFiniteMeasure m], (∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) →
    ∀ N : ℕ, N₁ ≤ N →
      (∀ l : ℕ, N ≤ 2 * l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      (∀ l : ℕ, N ≤ 2 * l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2) ⊆ cube 0 0 →
        m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (-(γ * l))) * ENNReal.ofReal
            (cubeOscillation (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ) + 2)) (-(l : ℤ) + 2) u) ^ (2 : ℝ)) →
      gradAvg u q N ≤ ENNReal.ofReal (((N : ℝ) + 3) ^ L) * (ENNReal.ofReal ((3 : ℝ) ^ (γ * q * N)) * massAvg m q N) ∧
      pairAvg u (2 * q) N ≤ ENNReal.ofReal (((N : ℝ) + 3) ^ L) * (ENNReal.ofReal ((3 : ℝ) ^ (γ * q * N)) * massAvg m q N +
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * (N : ℝ)))) * m Set.univ ^ q) ∧
      ENNReal.ofReal ((3 : ℝ) ^ (γ * q * N)) * massAvg m q N ≤ ENNReal.ofReal (((N : ℝ) + 3) ^ L) *
        (gradAvg u q N + ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * (N : ℝ)))) * m Set.univ ^ q) ∧
      ENNReal.ofReal ((3 : ℝ) ^ (γ * q * N)) * massAvg m q N ≤ ENNReal.ofReal (((N : ℝ) + 3) ^ L) *
        (pairAvg u (2 * q) N + ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * (N : ℝ)))) * m Set.univ ^ q) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_pairAvg_le d
  obtain ⟨C₂, hC₂, H₂⟩ := exists_massAvg_le_pair d hq hq2
  obtain ⟨C₃, hC₃, H₃⟩ := exists_massAvg_le_grad d hq hq2
  obtain ⟨L₂, N₂, hL₂, K₂⟩ := exists_absorption d hq hq2 hA hC₂
  obtain ⟨L₃, N₃, hL₃, K₃⟩ := exists_absorption d hq hq2 hA hC₃
  set c : ℝ := max (A ^ q) (2 * ((C₁ * A) ^ q * max (9 ^ d) C₁)) with hc
  set L : ℝ := max (24 * q + 1) (max L₂ L₃) with hL
  have hL0 : 0 ≤ L := le_max_of_le_left (by positivity)
  refine ⟨L, max 6 (max ⌈c⌉₊ (max N₂ N₃)), hL0, le_max_of_le_left (by norm_num),
    fun {γ} hγ hγ4 {u} hu m _ hfr N hN h1 h2 ↦ ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN6, hNc, hN2, hN3⟩ := hN
  set X : ℝ := (N : ℝ) + 3 with hX
  have hN0 := Nat.cast_nonneg (α := ℝ) N
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXc : c ≤ X := (Nat.le_ceil _).trans (by rw [hX]; exact_mod_cast (by omega : ⌈c⌉₊ ≤ N + 3))
  set g : ℝ := (3 : ℝ) ^ (γ * q * N) with hg
  have hg0 : 0 < g := by positivity
  set e : ℝ := (3 : ℝ) ^ (-(3 / 8 * (N : ℝ))) with he
  have he0 : 0 < e := by positivity
  have hpoly {L' : ℝ} (h : L' ≤ L) : X ^ L' ≤ X ^ L := Real.rpow_le_rpow_of_exponent_le hX1 h
  have hcL : c * X ^ (24 * q) ≤ X ^ L := by
    refine le_trans ?_ (hpoly (le_max_left _ _))
    rw [Real.rpow_add hX0, Real.rpow_one, mul_comm]
    gcongr
  have hpow {B : ℝ} (hB : 0 ≤ B) : (B * X ^ 24 * (3 : ℝ) ^ (γ * N)) ^ q = B ^ q * X ^ (24 * q) * g := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hB (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hX0.le, ← Real.rpow_mul (by norm_num), hg]
    congr 2
    ring
  have hge : g * (3 : ℝ) ^ (-((1 - q) * N)) ≤ e := by
    rw [hg, ← Real.rpow_add (by norm_num), he]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h3 : γ * q ≤ 1 / 8 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 hN0
    have h5 := mul_le_mul_of_nonneg_right hq2 hN0
    linarith
  have hEt := massAvg_ne_top m hq (by omega : 2 ≤ N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (gradAvg_le hq (by omega) (h1 N (by omega))).trans ?_
    rw [← hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, hpow hA, ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
    exact le_trans (by gcongr; exact le_max_left _ _) hcL
  · refine (H₁ hu hfr hA hγ hγ4 hq hq2 (by omega) fun l hl ↦ h1 l (by omega)).trans ?_
    rw [← hX, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      show C₁ * (A * X ^ 24 * (3 : ℝ) ^ (γ * N)) = C₁ * A * X ^ 24 * (3 : ℝ) ^ (γ * N) by ring, hpow (by positivity)]
    set Mq := m Set.univ ^ q
    set E := massAvg m q N
    set W : ℝ := max (9 ^ d) C₁ with hW
    have hW0 : 0 ≤ W := le_max_of_le_right hC₁.le
    calc 2 * (ENNReal.ofReal ((C₁ * A) ^ q * X ^ (24 * q) * g) *
          (9 ^ d * E + ENNReal.ofReal (C₁ * (3 : ℝ) ^ (-((1 - q) * N))) * Mq))
        = ENNReal.ofReal (2 * (C₁ * A) ^ q * X ^ (24 * q)) * (ENNReal.ofReal g * (ENNReal.ofReal (9 ^ d) * E) +
            ENNReal.ofReal (g * (C₁ * (3 : ℝ) ^ (-((1 - q) * N)))) * Mq) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (C₁ * A) ^ q * X ^ (24 * q)), ENNReal.ofReal_mul hg0.le (q := C₁ * _),
            mul_assoc (2 : ℝ), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
          ring
      _ ≤ ENNReal.ofReal (2 * (C₁ * A) ^ q * X ^ (24 * q)) * (ENNReal.ofReal g * (ENNReal.ofReal W * E) +
            ENNReal.ofReal (W * e) * Mq) := by
          have hWe : g * (C₁ * (3 : ℝ) ^ (-((1 - q) * N))) ≤ W * e := by
            calc g * (C₁ * (3 : ℝ) ^ (-((1 - q) * N))) = C₁ * (g * (3 : ℝ) ^ (-((1 - q) * N))) := by ring
              _ ≤ W * e := by gcongr; exact le_max_right _ _
          refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
            (le_max_left _ _)) le_rfl)) (mul_le_mul' (ENNReal.ofReal_le_ofReal hWe) le_rfl))
      _ = ENNReal.ofReal (2 * ((C₁ * A) ^ q * W) * X ^ (24 * q)) * (ENNReal.ofReal g * E + ENNReal.ofReal e * Mq) := by
          rw [show 2 * ((C₁ * A) ^ q * W) * X ^ (24 * q) = 2 * (C₁ * A) ^ q * X ^ (24 * q) * W by ring,
            ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (C₁ * A) ^ q * X ^ (24 * q)), ENNReal.ofReal_mul hW0]
          ring
      _ ≤ _ := by
          gcongr
          exact le_trans (by gcongr; exact le_max_right _ _) hcL
  · obtain ⟨k, hk, hK⟩ := K₃ N hN3
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ + k = N := ⟨N - k, by omega⟩
    obtain ⟨a1, a2, a3⟩ := hK hγ hγ4 N₀ (by omega) (by omega)
    have h := H₃ hu hfr hA hγ hγ4 (N := N₀) (by omega) k (fun l hl ↦ h1 l (by omega)) (h2 N₀ (by omega))
    rw [hN₀] at h
    have hmono : massAvg m q N ≤ massAvg m q N₀ := by
      rw [← cellDensityAvg_eq_massAvg m hq (by omega : -(N : ℤ) ≤ -2),
        ← cellDensityAvg_eq_massAvg m hq (by omega : -(N₀ : ℤ) ≤ -2)]
      exact Dimension.Upper.cellDensityAvg_le_of_le hfr hq (by linarith) 0 (by omega) (by omega)
    exact absorb hq hA hC₃ hX0 a1 (a2.trans (hpoly ((le_max_right _ _).trans (le_max_right _ _))))
      (a3.trans (mul_le_mul_of_nonneg_right (hpoly ((le_max_right _ _).trans (le_max_right _ _))) he0.le))
      hmono (massAvg_ne_top m hq (by omega)) h
  · obtain ⟨k, hk, hK⟩ := K₂ N hN2
    obtain ⟨a1, a2, a3⟩ := hK hγ hγ4 N le_rfl (by omega)
    have h := H₂ hu hfr hA hγ hγ4 (N := N) (by omega) k (fun l hl ↦ h1 l (by omega)) (h2 N (by omega))
    exact absorb hq hA hC₂ hX0 a1 (a2.trans (hpoly ((le_max_left _ _).trans (le_max_right _ _))))
      (a3.trans (mul_le_mul_of_nonneg_right (hpoly ((le_max_left _ _).trans (le_max_right _ _))) he0.le))
      le_rfl hEt (h.trans le_self_add)

end ScalarMultifractal.Points
