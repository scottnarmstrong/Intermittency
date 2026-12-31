module

public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Cells.Far
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Genealogy.Split.Start.Geom
import LagrangianIntermittency.PathLaw.Triple.Window

/-! # Triadic geometry for the lower-bound resampling

`sections/05-lower.tex:26–30`. The radii are in the sup norm; the range-dependence distance is in
the Euclidean norm.
-/

public section

open Homogenization AnomalousScaling IntermittentField
open LagrangianIntermittency.PathLaw

namespace QuenchedIntermittency

variable {d : ℕ}

private theorem qilowB_pow_shift (l j : ℤ) :
    (3 : ℝ) ^ (l + j) = 3 ^ l * 3 ^ j :=
  zpow_add₀ three_ne_zero _ _

/-- A lattice point at a finer scale lies in the open cube of its rounded ancestor.
The triadic ratio is odd, so a lattice point cannot be on a face. -/
theorem qilowB_lattice_mem_ancestor {a b : ℤ} (hab : a ≤ b) (z : Fin d → ℤ) :
    latticePt a z ∈ cube (latticePt b (cellOf b (latticePt a z))) b := by
  let x := latticePt a z
  have H := llpath1_norm_sub_cell_le b x
  rw [mem_cube_iff_norm_sub_lt]
  have hpos : (0 : ℝ) < 3 ^ a := zpow_pos three_pos _
  let k := (b - a).toNat
  have hs : (3 : ℝ) ^ b = 3 ^ a * (3 : ℕ) ^ k := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), ← qilowB_pow_shift]
    congr 1
    omega
  change ‖x - latticePt b (cellOf b x)‖ < _
  refine (pi_norm_lt_iff (by positivity)).2 fun i ↦ ?_
  have hi := (norm_le_pi_norm (x - latticePt b (cellOf b x)) i).trans H
  refine lt_of_le_of_ne hi fun heq ↦ ?_
  let m : ℤ := z i - (3 : ℤ) ^ k * cellOf b x i
  have hx : (x - latticePt b (cellOf b x)) i = 3 ^ a * (m : ℝ) := by
    simp only [x, Pi.sub_apply, latticePt, Pi.smul_apply, smul_eq_mul, hs, m]
    push_cast
    ring
  rw [Real.norm_eq_abs, hx, abs_mul, abs_of_pos hpos, hs, mul_div_assoc,
    mul_right_inj' hpos.ne'] at heq
  have heq' : |(m : ℝ)| = (3 : ℝ) ^ k / 2 := by exact heq
  have hhR : 2 * |(m : ℝ)| = (3 : ℝ) ^ k := by linarith only [heq']
  have hh : (2 * |m| : ℤ) = (3 : ℤ) ^ k := by exact_mod_cast hhR
  have ho : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  obtain ⟨q, hq⟩ := ho
  omega

/-- The window centered at a rounded finer-scale point is contained in the
closed window at any strictly coarser scale. -/
theorem qilowB_window_nested (x : Vec d) {a b : ℤ} (hab : a < b) :
    closure (cube (latticePt a (cellOf a x)) (a + 2)) ⊆
      closure (cube (latticePt b (cellOf b x)) (b + 2)) := by
  rw [Dimension.closure_cube_eq, Dimension.closure_cube_eq]
  let xa := latticePt a (cellOf a x)
  let xb := latticePt b (cellOf b x)
  have hc := norm_sub_le_norm_sub_add_norm_sub xa x xb
  rw [norm_sub_rev xa x] at hc
  have h₁ := llpath1_norm_sub_cell_le a x
  have h₂ := llpath1_norm_sub_cell_le b x
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_eq_norm, qilowB_pow_shift a 2, qilowB_pow_shift b 2]
  norm_num
  have h₃ : (3 : ℝ) ^ a * 3 ≤ 3 ^ b := by
    rw [← zpow_add_one₀ three_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith only [hc, h₁, h₂, h₃, zpow_pos (three_pos : (0 : ℝ) < 3) a]

/-- At one step of the path, the replacement cube is separated from the
preceding closed window, and its enlarged cube and the enlarged far
cubes lie in the positions required for the energy and locality estimates. -/
theorem qilowB_replacement_geometry (x : Vec d) (a l : ℤ) (jd : ℕ)
    (hj : 1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2)
    (hgap : a + 2 + jd + 2 ≤ l - 16) :
    let za := cellOf a x
    let zQ := cellOf l x
    let uJ := cellOf (l - 5) x
    let xa := latticePt a za
    let xQ := latticePt l zQ
    let xJ := latticePt (l - 5) uJ
    let xs := latticePt (a + 2) (cellOf (a + 2) xa)
    let i := a + 2 + (jd : ℤ)
    (∀ y ∉ cube xs i, ∀ v ∈ closure (cube xa (a + 2)),
      Real.sqrt d * (3 : ℝ) ^ (a + 2) ≤ Book.Ch02.vecNorm (y - v)) ∧
    xs ∈ cube xQ (l + 1) ∧ closure (cube xs (i + 2)) ⊆ cube xQ (l + 2) ∧
    xJ ∈ cube xQ l ∧
    (∀ u ∈ lowFarIndex l zQ uJ,
      closure (cube (latticePt (l - 5) u) (l - 1)) ⊆
        cube xQ (l + 2) \ closure (cube xs (i + 2))) := by
  intro za zQ uJ xa xQ xJ xs i
  have hpow {m n : ℤ} (h : m ≤ n) : (3 : ℝ) ^ m ≤ 3 ^ n :=
    zpow_le_zpow_right₀ (by norm_num) h
  have ha := llpath1_norm_sub_cell_le a x
  have hq := llpath1_norm_sub_cell_le l x
  have hJ := llpath1_norm_sub_cell_le (l - 5) x
  have hs : ‖xa - xs‖ ≤ (3 : ℝ) ^ (a + 2) / 2 := llpath1_norm_sub_cell_le (a + 2) xa
  have hsmall : i + 2 ≤ l - 5 := by dsimp only [i]; omega
  have hgap' : a + 2 ≤ l - 5 := by omega
  have hsc : ‖xs - x‖ ≤ (3 : ℝ) ^ (a + 2) := by
    have h := norm_sub_le_norm_sub_add_norm_sub xs xa x
    rw [norm_sub_rev xs xa, norm_sub_rev xa x] at h
    linarith only [h, hs, ha, hpow (show a ≤ a + 2 by omega)]
  have hsJ : ‖xs - xJ‖ ≤ 3 / 2 * (3 : ℝ) ^ (l - 5) := by
    have h := norm_sub_le_norm_sub_add_norm_sub xs x xJ
    linarith only [h, hsc, hJ, hpow hgap']
  have hsQ : ‖xs - xQ‖ ≤ (3 : ℝ) ^ l := by
    have h := norm_sub_le_norm_sub_add_norm_sub xs x xQ
    have hp : (3 : ℝ) ^ (a + 2) * 3 ≤ 3 ^ l := by
      rw [← zpow_add_one₀ three_ne_zero]
      exact hpow (by omega)
    linarith only [h, hsc, hq, hp, zpow_pos (three_pos : (0 : ℝ) < 3) l]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy v hv
    rw [mem_cube_iff_norm_sub_lt, not_lt] at hy
    rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hv
    have e₁ := norm_sub_le_norm_sub_add_norm_sub y v xs
    have e₂ := norm_sub_le_norm_sub_add_norm_sub v xa xs
    have hmargin := mul_le_mul_of_nonneg_right hj (zpow_pos (three_pos : (0 : ℝ) < 3) (a + 2)).le
    rw [show (3 : ℝ) ^ i = 3 ^ (a + 2) * 3 ^ (jd : ℤ) from qilowB_pow_shift _ _] at hy
    exact (show Real.sqrt d * (3 : ℝ) ^ (a + 2) ≤ ‖y - v‖ by
      linarith only [e₁, e₂, hmargin, hv, hs, hy]).trans
      (norm_le_vecNorm _)
  · rw [mem_cube_iff_norm_sub_lt, qilowB_pow_shift l 1, zpow_one]
    linarith only [hsQ, zpow_pos (three_pos : (0 : ℝ) < 3) l]
  · intro y hy
    rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hy
    rw [mem_cube_iff_norm_sub_lt, qilowB_pow_shift l 2]
    norm_num
    have e := norm_sub_le_norm_sub_add_norm_sub y xs xQ
    linarith only [hy, e, hsQ, hpow (hsmall.trans (show l - 5 ≤ l by omega)), zpow_pos (three_pos : (0 : ℝ) < 3) l]
  · have h := qilowB_lattice_mem_ancestor (show l - 5 ≤ l by omega) uJ
    rwa [gnsplit_cellOf_cellOf (show l - 5 ≤ l by omega) x] at h
  · intro u hu y hy
    let yK := latticePt (l - 5) u
    have hy' : ‖y - yK‖ ≤ (3 : ℝ) ^ (l - 1) / 2 := by
      rwa [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hy
    refine ⟨?_, ?_⟩
    · have hK := mem_cube_iff_norm_sub_lt.1 hu.1
      have e := norm_sub_le_norm_sub_add_norm_sub y yK xQ
      rw [mem_cube_iff_norm_sub_lt, qilowB_pow_shift l 2]
      norm_num
      linarith only [hy', hK, e, hpow (show l - 1 ≤ l by omega), zpow_pos (three_pos : (0 : ℝ) < 3) l]
    · intro hyU
      rw [Dimension.closure_cube_eq, Metric.mem_closedBall, dist_eq_norm] at hyU
      obtain ⟨j, hj⟩ := hu.2
      have hj' : (46 : ℝ) ≤ |(u j : ℝ) - uJ j| := by exact_mod_cast hj
      have hsep : 46 * (3 : ℝ) ^ (l - 5) ≤ ‖yK - xJ‖ := by
        have h := norm_le_pi_norm (yK - xJ) j
        rw [Real.norm_eq_abs] at h
        have e : (yK - xJ) j = 3 ^ (l - 5) * ((u j : ℝ) - uJ j) := by
          simp only [yK, xJ, uJ, latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
        have hp : (0 : ℝ) ≤ 3 ^ (l - 5) := by positivity
        rw [e, abs_mul, abs_of_nonneg hp] at h
        rw [mul_comm 46]
        exact (mul_le_mul_of_nonneg_left hj' hp).trans h
      have e₁ := norm_sub_le_norm_sub_add_norm_sub yK y xJ
      rw [norm_sub_rev yK y] at e₁
      have e₂ := norm_sub_le_norm_sub_add_norm_sub y xs xJ
      rw [show l - 1 = l - 5 + 4 by omega, qilowB_pow_shift] at hy'
      norm_num at hy'
      linarith only [hsep, e₁, e₂, hy', hyU, hsJ, hpow hsmall, zpow_pos (three_pos : (0 : ℝ) < 3) (l - 5)]

end QuenchedIntermittency
