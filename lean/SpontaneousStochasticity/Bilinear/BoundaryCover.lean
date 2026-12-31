module

public import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-! # The outer tile cover of the boundary layer

Closed outer tiles cover the layer pointwise. Their open interiors give
the same cover almost everywhere, as needed for the energy integrals.
-/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Set
open scoped ENNReal

private theorem openCube_ae_eq_closedBall {d : ℕ} (z : Vec d) {s : ℝ} (hs : 0 < s) :
    openCube z s =ᵐ[volume] Metric.closedBall z (s / 2) := by
  have h := Real.volume_pi_closedBall z (half_pos hs).le
  rw [show 2 * (s / 2) = s by ring] at h
  have hQ : MeasurableSet (openCube z s) :=
    (Classical.openCube_eq_supBall z hs).symm ▸ Metric.isOpen_ball.measurableSet
  refine ae_eq_of_subset_of_measure_ge ?_ ?_ hQ.nullMeasurableSet ?_
  · rw [Classical.openCube_eq_supBall z hs]
    exact Metric.ball_subset_closedBall
  · rw [h, Classical.volume_openCube_side z hs, Fintype.card_fin]
  · rw [h]
    exact ENNReal.ofReal_ne_top

/-- In dimension d + 1, the layer of thickness w is covered almost
everywhere by 2 (d + 1) N^d outer tiles of side s. This is used
with s = 3^(n + 3) and w = 3^(n + 2) at sections/06-rate.tex:365. -/
theorem bilinear_boundary_cover (d N : ℕ) [NeZero N] {s w : ℝ}
    (hs : 0 < s) (hw : w < s) :
    let R := (N : ℝ) * s
    let Q := openCube (0 : Vec (d + 1)) R
    let H := Q \ openCube 0 (R - 2 * w)
    let I := Fin (d + 1) × Bool × (Fin d → Fin N)
    ∃ y : I → Vec (d + 1), (∀ j, y j ∈ Q) ∧
      (∀ᵐ x ∂volume, x ∈ H → ∃ j, x ∈ openCube (y j) s) := by
  intro R Q H I
  let first : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let last : Fin N := ⟨N - 1, by have := first.isLt; omega⟩
  let face (b : Bool) : Fin N := if b then last else first
  let center (k : Fin (d + 1) → Fin N) : Vec (d + 1) :=
    fun i => s * ((k i : ℕ) + (1 / 2 : ℝ)) - R / 2
  let y (j : I) := center (j.1.insertNth (face j.2.1) j.2.2)
  have hcenter (k : Fin (d + 1) → Fin N) : center k ∈ Q := by
    intro i _
    have hlo : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
    have hhi : ((k i : ℕ) : ℝ) + 1 ≤ N := by
      exact_mod_cast Nat.succ_le_of_lt (k i).isLt
    change 0 - R / 2 < center k i ∧ center k i < 0 + R / 2
    change 0 - R / 2 < s * ((k i : ℕ) + (1 / 2 : ℝ)) - R / 2 ∧
      s * ((k i : ℕ) + (1 / 2 : ℝ)) - R / 2 < 0 + R / 2
    have h₁ := mul_pos hs (show 0 < (k i : ℕ) + (1 / 2 : ℝ) by linarith only [hlo])
    have h₂ := mul_lt_mul_of_pos_left
      (show (k i : ℕ) + (1 / 2 : ℝ) < N by linarith only [hhi]) hs
    have hR : R = s * (N : ℝ) := mul_comm _ _
    exact ⟨by linarith only [h₁], by linarith only [h₂, hR]⟩
  refine ⟨y, fun j => hcenter _, ?_⟩
  filter_upwards [ae_all_iff.2 fun j : I => (openCube_ae_eq_closedBall (y j) hs).symm]
    with x hx jx
  have hxc (i : Fin (d + 1)) : 0 - R / 2 < x i ∧ x i < 0 + R / 2 :=
    jx.1 i (mem_univ i)
  let q (i : Fin (d + 1)) := (x i + R / 2) / s
  have hq₀ (i : Fin (d + 1)) : 0 ≤ q i := by
    apply div_nonneg _ hs.le
    linarith only [(hxc i).1]
  have hqN (i : Fin (d + 1)) : q i < N := by
    apply (div_lt_iff₀ hs).2
    change x i + R / 2 < R
    linarith only [(hxc i).2]
  let k (i : Fin (d + 1)) : Fin N := ⟨⌊q i⌋₊, (Nat.floor_lt (hq₀ i)).2 (hqN i)⟩
  have hi : ∃ i : Fin (d + 1), x i ≤ 0 - (R - 2 * w) / 2 ∨
      0 + (R - 2 * w) / 2 ≤ x i := by
    by_contra! h
    exact jx.2 fun i _ => ⟨(h i).1, (h i).2⟩
  obtain ⟨i, hi⟩ := hi
  have hks : ∃ b : Bool, k i = face b := by
    rcases hi with hlo | hhi
    · refine ⟨false, Fin.ext ?_⟩
      have hq : q i < 1 := (div_lt_iff₀ hs).2 (by linarith only [hlo, hw])
      exact Nat.lt_one_iff.mp ((Nat.floor_lt_one (hq₀ i)).2 hq)
    · refine ⟨true, Fin.ext ?_⟩
      have hq : ((N : ℝ) - 1) ≤ q i := by
        apply (le_div_iff₀ hs).2
        dsimp only [q, R] at *
        linarith only [hhi, hw]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne N)), Nat.cast_one]
      rw [← hcast] at hq
      have hl := Nat.le_floor hq
      change ⌊q i⌋₊ = N - 1
      have hlt := (k i).isLt
      change ⌊q i⌋₊ < N at hlt
      omega
  obtain ⟨b, hb⟩ := hks
  let j : I := (i, b, fun l => k (i.succAbove l))
  have hj : y j = center k := by
    change center (i.insertNth (face b) (fun l => k (i.succAbove l))) = center k
    congr 1
    exact Fin.insertNth_eq_iff.2 ⟨hb.symm, rfl⟩
  refine ⟨j, (hx j).mp ?_⟩
  rw [hj, Metric.mem_closedBall, dist_pi_le_iff (half_pos hs).le]
  intro l
  change |x l - (s * ((k l : ℕ) + (1 / 2 : ℝ)) - R / 2)| ≤ s / 2
  have hfloor := Nat.floor_le (hq₀ l)
  have hsucc := Nat.lt_floor_add_one (q l)
  change ((⌊q l⌋₊ : ℕ) : ℝ) ≤ (x l + R / 2) / s at hfloor
  change (x l + R / 2) / s < ((⌊q l⌋₊ : ℕ) : ℝ) + 1 at hsucc
  have h₁ := (le_div_iff₀ hs).mp hfloor
  have h₂ := (div_lt_iff₀ hs).mp hsucc
  change ((k l : ℕ) : ℝ) * s ≤ x l + R / 2 at h₁
  change x l + R / 2 < (((k l : ℕ) : ℝ) + 1) * s at h₂
  exact abs_le.2 ⟨by linarith only [h₁], by linarith only [h₂]⟩

end SpontaneousStochasticity.Bilinear
