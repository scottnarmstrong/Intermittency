module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Split.Main.Scales
import IntermittentField.Heights.Profile
import LagrangianIntermittency.Frozen.log_dissipation_moment_sub_le
import LagrangianIntermittency.Similarity.Moments.Err
import LagrangianIntermittency.Similarity.Moments.Renorm
import LagrangianIntermittency.Similarity.Moments.Sigma
import ScalarMultifractal.Typical.Height.Gradient
import ScalarMultifractal.Typical.Height.Holder

/-! # The energy moments of one direction (Proposition 10.8, Steps 2, 5 and 6)

Source: `sections/10b-heights.tex:69,75,77`. At positive viscosity, for `3/4 ≤ q ≤ 5/4` and a unit vector `ξ`,
`log E (D_Q/σ̄_m)^q = c_d q (q - 1) H + O(1 + H/h)`: Theorem 3.9 of *Lagrangian intermittency* for `q ≥ 1`, the
comparison with the mean gradient and the oscillation for `q < 1`, and a crude bound at bounded heights. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

/-- `A_d(2q) - q = c_d q (q - 1)`. -/
theorem growthExponent_two_mul_sub (d : ℕ) (q : ℝ) :
    growthExponent d (2 * q) - q = 2 / ((d : ℝ) + 2) * (q * (q - 1)) := by
  unfold growthExponent
  field_simp
  ring

/-- For orders in `(0, 1]` the moment of a nonnegative cell average is at most one plus its mean. -/
private theorem lintegral_cellAvg_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (I : Set (Fin d → ℤ)) [Fintype I] [Nonempty I] {f : I → Ω → ℝ} (hf : ∀ y ω, 0 ≤ f y ω) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω ^ q) ∂P ≤ 1 + ∫⁻ ω, ENNReal.ofReal (cellAvg I fun y ↦ f y ω) ∂P := by
  have hc : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos (α := I)
  have h1 (ω : Ω) : (cellAvg I fun y ↦ f y ω ^ q) ≤ 1 + cellAvg I fun y ↦ f y ω := by
    refine (gndesc_cellAvg_mono I.toFinite (g := fun y ↦ 1 + f y ω) fun y ↦ ?_).trans_eq ?_
    · rcases le_total (f y ω) 1 with h | h
      · exact (Real.rpow_le_one (hf y ω) h hq).trans (by linarith [hf y ω])
      · exact (Real.rpow_le_self_of_one_le h hq1).trans (by linarith)
    · simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card] at hc ⊢
      rw [add_div, div_self hc.ne']
  calc _ ≤ ∫⁻ ω, (1 + ENNReal.ofReal (cellAvg I fun y ↦ f y ω)) ∂P := lintegral_mono fun ω ↦
        (ENNReal.ofReal_le_ofReal (h1 ω)).trans (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_add_le)
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

variable {d : ℕ}

/-- The factor `(σ̄_n/σ̄_m)^q` is `exp (-q H + O(1))`. -/
private theorem ratio_rpow_mem {a b H q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h : |Real.log (b / a) - H| ≤ 1) :
    Real.exp (-(q * H) - 1) ≤ (a / b) ^ q ∧ (a / b) ^ q ≤ Real.exp (-(q * H) + 1) := by
  rw [Real.rpow_def_of_pos (div_pos ha hb), ← inv_div b a, Real.log_inv]
  rw [abs_le] at h
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith

/-- The orders `q ≥ 1`: Theorem 3.9 of *Lagrangian intermittency*. -/
private theorem exists_moment_ge_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ q : ℝ, 1 ≤ q → q ≤ 5 / 4 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m : ℤ, n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      let H := height M.nu γ cstar m n
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure) ∈
        Set.Icc (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H - C * (1 + H / blockLength κ γ))))
          (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H + C * (1 + H / blockLength κ γ)))) := by
  obtain ⟨c, hc, -, H1, -⟩ := log_dissipation_moment_sub_le d hd cstar hcstar κ hκ
  obtain ⟨γ₁, C, hγ₁, hC, H1⟩ := H1 1
  obtain ⟨γ₂, hγ₂, -, H2⟩ := exists_threshold hκ.1 1 (5 / 2) hc
  refine ⟨2 * C + 1, min γ₁ γ₂, by positivity, by positivity,
    fun γ hγ hle M hM hrot q hq hqP ξ hξ n m hnm hρ ↦ ?_⟩
  obtain ⟨hh, -, hord⟩ := H2 γ hγ (hle.trans (min_le_right _ _))
  intro H
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  obtain ⟨-, h0, ht, hlog⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot n m hnm hρ ξ hξ q hq
    ((hqP.trans (by norm_num)).trans hord)
  refine mem_Icc_of_abs_log_le h0 ht ?_
  rw [show 2 / ((d : ℝ) + 2) * (q * (q - 1)) * H = 2 * q * (q - 1) / (d + 2) * H by ring]
  refine hlog.trans ?_
  change C * (q + q ^ 2 * H / blockLength κ γ) ≤ _
  have hHh : 0 ≤ H / blockLength κ γ := by positivity
  have h1 : q + q ^ 2 * H / blockLength κ γ ≤ 2 * (1 + H / blockLength κ γ) := by
    rw [mul_div_assoc]
    have : q ^ 2 ≤ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right this hHh]
  calc _ ≤ C * (2 * (1 + H / blockLength κ γ)) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ _ := by linarith

/-- **The moments of one direction.** For `3/4 ≤ q ≤ 5/4` and `ϱ_{n+2} ≤ 1`. -/
theorem exists_direction_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ q : ℝ, 3 / 4 ≤ q → q ≤ 5 / 4 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m : ℤ, n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 →
      let H := height M.nu γ cstar m n
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          (dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m) ^ q) ∂M.P.toMeasure) ∈
        Set.Icc (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H - C * (1 + H / blockLength κ γ))))
          (ENNReal.ofReal (Real.exp (2 / ((d : ℝ) + 2) * (q * (q - 1)) * H + C * (1 + H / blockLength κ γ)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H1⟩ := exists_moment_ge_one d hd cstar hcstar κ hκ
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := exists_lower_moment d hd cstar hcstar κ hκ
  obtain ⟨kb, C₃, γ₃, hC₃, hγ₃, H3⟩ := exists_upper_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₄, hγ₄, hγ₄', H4⟩ := limomA_sigma d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, -, H5⟩ := exists_threshold hκ.1 1 1 one_pos
  set C : ℝ := C₁ + C₂ + C₃ + 2 * (kb + 6) + 2 with hCdef
  refine ⟨C, min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))), by positivity, by positivity,
    fun γ hγ hle M hM hrot q hq hqP ξ hξ n m hnm hρ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hle2, hle3, hle4, hle5⟩ := hle
  obtain ⟨hh, -, -⟩ := H5 γ hγ hle5
  intro H
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  set h : ℝ := (blockLength κ γ : ℝ)
  have hHh : 0 ≤ H / h := by positivity
  have hX : 1 ≤ 1 + H / h := by linarith
  have mono {A B : ℝ} (hB : B ≤ C) {x : ℝ} (hx : x ≤ A + B * (1 + H / h)) : x ≤ A + C * (1 + H / h) :=
    hx.trans (by linarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ 1 + H / h)])
  have hkb : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
  rcases le_or_gt 1 q with hq1 | hq1
  · refine Set.Icc_subset_Icc ?_ ?_ (H1 γ hγ hle1 M hM hrot q hq1 hqP ξ hξ n m hnm hρ) <;>
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    · linarith [mono (A := 0) (B := C₁) (by linarith) le_rfl]
    · exact mono (by linarith) le_rfl
  have hq0 : 0 < q := by linarith
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  obtain ⟨hr1, hr2⟩ := ratio_rpow_mem hσn hσm hq0.le hq1.le ((H4 γ hγ hle4 M hM hrot).1 n m hnm)
  have hA := growthExponent_two_mul_sub d q
  have hren := limomA_renorm M (n := n) (m := m) ξ hσn hσm q
  constructor
  · rw [hren]
    refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal hr1) (H2 γ hγ hle2 M hM hrot q hq hq1.le ξ hξ n m hnm hρ))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [← hA]
    change _ ≤ -(q * H) - 1 + (growthExponent d (2 * q) * H - C₂ * (1 + H / h))
    linarith [mono (A := 0) (B := C₂ + 1) (by linarith) le_rfl]
  · rcases le_or_gt (n + kb + 6) m with hlong | hshort
    · rw [hren]
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hr2)
        (H3 γ hγ hle3 M hM hrot q hq hq1.le ξ hξ n m hlong hρ)).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [← hA]
      change -(q * H) + 1 + (growthExponent d (2 * q) * H + C₃ * (1 + H / h)) ≤ _
      linarith [mono (A := 0) (B := C₃ + 1) (by linarith) le_rfl]
    · have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
      have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
      have h1 := lintegral_cellAvg_rpow_le M.P.toMeasure (cellIndex d n (m - 2))
        (f := fun y ω ↦ dissipation M m (cube (latticePt n y) n) ξ ω / sigmaBar M m)
        (fun y ω ↦ div_nonneg (compare_average_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hσm.le)
        hq0.le hq1.le
      have h2 := (H1 γ hγ hle1 M hM hrot 1 le_rfl (by norm_num) ξ hξ n m hnm hρ).2
      simp only [Real.rpow_one, sub_self, mul_zero, zero_mul, zero_add] at h2
      refine h1.trans ((add_le_add le_rfl h2).trans ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hHb : H ≤ 2 * (kb + 6) := by
        have h3 := (height_sub_mem (ν := M.nu) hγ hcstar.1 (m := m) (by omega : n ≤ m - 2) le_rfl).2
        rw [Corollaries.LLN.height_sub_two, sub_zero] at h3
        have h4 : (((m - 2 : ℤ) : ℝ) - n) ≤ kb + 6 := by
          have : ((m : ℤ) : ℝ) < n + kb + 6 := by exact_mod_cast hshort
          push_cast
          linarith
        have h5 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
        have h6 : 0 ≤ (((m - 2 : ℤ) : ℝ) - n) := by
          rw [sub_nonneg]; exact_mod_cast (by omega : n ≤ m - 2)
        calc H ≤ γ * (((m - 2 : ℤ) : ℝ) - n) * Real.log 3 := h3
          _ ≤ 1 * (kb + 6) * 2 := by gcongr; linarith
          _ = _ := by ring
      have hexp : 1 + Real.exp (C₁ * (1 + H / h)) ≤ Real.exp (C₁ * (1 + H / h) + 1) := by
        rw [Real.exp_add]
        have h7 : 1 ≤ Real.exp (C₁ * (1 + H / h)) := Real.one_le_exp (by positivity)
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      refine hexp.trans (Real.exp_le_exp.2 ?_)
      have hcd : -H ≤ 2 / ((d : ℝ) + 2) * (q * (q - 1)) * H := by
        have h8 : -1 ≤ 2 / ((d : ℝ) + 2) * (q * (q - 1)) := by
          have h9 : 2 / ((d : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d]
          have h10 : q * (1 - q) ≤ 1 := by nlinarith
          have h11 := mul_le_mul h9 h10 (mul_nonneg hq0.le (by linarith)) zero_le_one
          linarith
        linarith [mul_le_mul_of_nonneg_right h8 hH0]
      linarith [mono (A := 0) (B := C₁ + 1 + 2 * (kb + 6)) (by linarith) le_rfl,
        mul_nonneg (show (0 : ℝ) ≤ 2 * (kb + 6) + 1 by positivity) hHh]

end ScalarMultifractal.Typical.Height
