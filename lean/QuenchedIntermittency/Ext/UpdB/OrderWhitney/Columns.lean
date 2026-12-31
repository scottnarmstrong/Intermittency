module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Prelim.Defs.Response

/-!
# The columns of the block Whitney estimate

Step 5c of Section 11 (`sections/12-order.tex:153–172`). Besides the column `Z_ι` of AZ (`countZS`) the step
uses the responses of the cubes of `𝒲_{ι,a}` at the cutoffs `b ∈ (a - L_h, a - 2]` (the middle column `Z^m_ι`)
and `b ≤ a - L_h` (the homogenized column `Z^h_ι`). Both are `whitneyResponseColumn`, for two choices of the
range `J a` of the cutoffs.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The column `∑_{j < i} 3^{-s(i-j)} max_{Q ∈ 𝒲_{i,j}} J(Q)` (here `j = i - 1 - n`) of the Whitney
families of centre `x` without marked scales, where `J j y` belongs to the cube of side `3^j` about `y`. -/
@[expose] noncomputable def whitneyColumn (s Cd : ℝ) (x : Vec d) (J : ℤ → Vec d → ℝ≥0∞) (i : ℤ) :
    ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
    ⨆ y ∈ whitneyCentres Cd ∅ x i (i - 1 - n), J (i - 1 - n) y

/-- Each cube of the column is controlled by the column. -/
theorem le_whitneyColumn (s : ℝ) {Cd : ℝ} {x : Vec d} (J : ℤ → Vec d → ℝ≥0∞) {i j : ℤ} (hj : j < i)
    {y : Vec d} (hy : y ∈ whitneyCentres Cd ∅ x i j) :
    J j y ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * ((i : ℝ) - j))) * whitneyColumn s Cd x J i := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 - j by lia)
  obtain rfl : j = i - 1 - n := by lia
  have h1 := ENNReal.le_tsum (f := fun n : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
    ⨆ y ∈ whitneyCentres Cd ∅ x i (i - 1 - n), J (i - 1 - n) y) n
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add three_pos]
  rw [show s * ((i : ℝ) - ((i - 1 - n : ℤ) : ℝ)) + -(s * ((n : ℝ) + 1)) = 0 by
    push_cast; ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact le_iSup₂ (f := fun y (_ : y ∈ whitneyCentres Cd ∅ x i (i - 1 - n)) ↦ J (i - 1 - n) y) y hy

/-- `∑_{a < ι} 3^{-s(ι-a)} max_{Q ∈ 𝒲_{ι,a}} sup_{b ∈ J a} 𝔍(Q; a_b, σ̄_b)`. The middle column `Z^m_ι`
of the source is the case `J a = (a - L_h, a - 2]`, and `ε_h Z^h_ι` is the case `J a = (-∞, a - L_h]`. -/
@[expose] noncomputable def whitneyResponseColumn (s Cd ν : ℝ) (σbar : ℤ → ℝ) (J : ℤ → Set ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (ι : ℤ) : ℝ≥0∞ :=
  whitneyColumn s Cd x (fun a y ↦ ⨆ b ∈ J a,
    ENNReal.ofReal (coarseJ (cube y a) (fun z ↦ coeffField ν b ω z) (σbar b))) ι

/-- `∑_{ι ≤ r} 3^{-s(r-ι)} Z_ι` (here `ι = r - n`); AZ's `countXiS` is the case `Z = countZS`. -/
@[expose] noncomputable def whitneyColumnSum (s : ℝ) (Z : ℤ → ℝ≥0∞) (r : ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * (n : ℝ)))) * Z (r - n)

theorem whitneyColumnSum_mono (s : ℝ) {Z Z' : ℤ → ℝ≥0∞} (h : ∀ ι, Z ι ≤ Z' ι) (r : ℤ) :
    whitneyColumnSum s Z r ≤ whitneyColumnSum s Z' r :=
  ENNReal.tsum_le_tsum fun _ ↦ mul_le_mul_right (h _) _

/-- The response of a cube of `𝒲_{ι,a}`, `ι ≤ r`, at a cutoff `b ∈ J a` is at most
`3^{s(r-a)}` times the sum of the columns up to `r`. -/
theorem ofReal_coarseJ_le_whitneyColumnSum (s : ℝ) {Cd : ℝ} (hCd : 100 ≤ Cd) (ν : ℝ)
    (σbar : ℤ → ℝ) (J : ℤ → Set ℤ) (ω : ℤ → ShellField d) (x : Vec d) {ι r a b : ℤ} (hι : ι ≤ r)
    {y : Vec d} (hy : y ∈ whitneyCentres Cd ∅ x ι a) (hb : b ∈ J a) :
    ENNReal.ofReal (coarseJ (cube y a) (fun z ↦ coeffField ν b ω z) (σbar b)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s * ((r : ℝ) - a))) *
        whitneyColumnSum s (whitneyResponseColumn s Cd ν σbar J ω x) r := by
  have ha := add_five_le_of_mem_whitneyCentres hCd hy
  obtain ⟨p, rfl⟩ := Int.le.dest hι
  have hq : ENNReal.ofReal (coarseJ (cube y a) (fun z ↦ coeffField ν b ω z) (σbar b)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s * ((ι : ℝ) - a))) * whitneyResponseColumn s Cd ν σbar J ω x ι :=
    (le_iSup₂ (f := fun b (_ : b ∈ J a) ↦
      ENNReal.ofReal (coarseJ (cube y a) (fun z ↦ coeffField ν b ω z) (σbar b))) b hb).trans
      (le_whitneyColumn s (fun a y ↦ ⨆ b ∈ J a, ENNReal.ofReal
        (coarseJ (cube y a) (fun z ↦ coeffField ν b ω z) (σbar b))) (by lia) hy)
  have hp : ENNReal.ofReal ((3 : ℝ) ^ (-(s * (p : ℝ)))) *
      whitneyResponseColumn s Cd ν σbar J ω x (ι + p - p) ≤
        whitneyColumnSum s (whitneyResponseColumn s Cd ν σbar J ω x) (ι + p) :=
    ENNReal.le_tsum (f := fun n : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(s * (n : ℝ)))) *
      whitneyResponseColumn s Cd ν σbar J ω x (ι + p - n)) p
  rw [add_sub_cancel_right] at hp
  refine (hq.trans_eq ?_).trans (mul_le_mul_right hp _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add three_pos]
  push_cast
  congr 3
  ring

end QuenchedIntermittency
