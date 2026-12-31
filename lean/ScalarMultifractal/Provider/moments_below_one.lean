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
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Inviscid.Limit.Dict
import ScalarMultifractal.OrderOne.Below.Growth
import ScalarMultifractal.OrderOne.Clock.Growth
import ScalarMultifractal.OrderOne.Inviscid.Transfer
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# Proposition 6.3 of *The multifractal structure*: moments of orders below one

Source: `sections/06-pressure.tex:60-73`. The bounds at positive viscosity are `Below.exists_log_structureFn_bounds`, the
validity clauses `Validity.exists_structureFn_valid`; the bounds at `ν = 0` are the limit `ν ↓ 0` at `m = 0`, `n = -N`. For
the positive rate the lower bound is used at a fixed `t = t(d, p)`, and `γ` is taken so small that the block length absorbs
the error.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- A sequence in `(0, ∞)` whose logarithm grows at least linearly has a positive lower logarithmic rate. -/
private theorem lowerLogRate_pos {x : ℕ → ℝ≥0∞} (hx : ∀ k, 0 < x k ∧ x k < ⊤) {a b : ℝ} (ha : 0 < a)
    (h : ∀ k : ℕ, a * k - b ≤ Real.log (x k).toReal) : 0 < lowerLogRate x := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : 0 < a / (2 * Real.log 3) := by positivity
  refine (EReal.coe_pos.2 hc).trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (a + b) / a)] with k hk
  rw [ENNReal.log_pos_real (hx k).1.ne' (hx k).2.ne, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ ha] at hk
  rw [show a / (2 * Real.log 3) * (((k : ℝ) + 2) * Real.log 3) = a * (k + 2) / 2 by field_simp]
  linarith only [hk, h k]

/-- The coefficient of the lower bound at `t = (p(d+2) - 1)/(2(d+2))` is at least `t/2`. -/
private theorem half_le_coeff {d : ℕ} {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (h : t = (p * (d + 2) - 1) / (2 * (d + 2))) :
    t / 2 ≤ growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2)) := by
  have hd : (0 : ℝ) < d + 2 := by positivity
  have h1 : growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2)) =
      t - t * (1 - p) / (2 * (d + 2)) := by
    rw [show t * (1 - p) / (2 * ((d : ℝ) + 2)) = (1 - p) / (2 * (d + 2)) * t by ring]
    nth_rw 2 [h]
    unfold growthExponent
    ring
  have h2 : t * (1 - p) / (2 * ((d : ℝ) + 2)) ≤ t * 1 / (2 * 1) := by
    gcongr
    · linarith only [hp]
    · linarith only [Nat.cast_nonneg (α := ℝ) d]
  rw [h1]
  linarith only [h2]

/-- Proposition 6.3 of *The multifractal structure* (orders below one). -/
theorem moments_below_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ0 : ℝ, 0 < C ∧ 0 < γ0 ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        let h : ℝ := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let lower : ℝ → ℝ := fun H ↦
          (growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2))) * H -
            C * (1 + (1 - p) / t) * (Real.sqrt γ + H / h)
        let upper : ℝ → ℝ := fun H ↦ p * growthExponent d 1 * H + C * p * (Real.sqrt γ + H / h)
        let X : (m n : ℤ) → n + 2 ≤ m → (ℤ → ShellField d) → ℝ≥0∞ := fun m n hl ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p)
        let X0 : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
        (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ (m : ℤ) (hm : n + 2 ≤ m),
          AEMeasurable (X m n hm) M.P.toMeasure ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          lower (height M.nu γ cstar m n) ≤ Real.log (structureFn M e' p m n hm).toReal ∧
          Real.log (structureFn M e' p m n hm).toReal ≤ upper (height M.nu γ cstar m n)) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (X0 N) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
          lower (γ * (N - 2) * Real.log 3) ≤ Real.log (inviscidStructureFn M e' p N hN).toReal ∧
          Real.log (inviscidStructureFn M e' p N hN).toReal ≤ upper (γ * (N - 2) * Real.log 3)) ∧
      ∀ p : ℝ, 1 / (d + 2) < p → p < 1 → ∃ γp : ℝ, 0 < γp ∧ γp ≤ γ0 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γp →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          0 < lowerLogRate (fun k : ℕ ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, hB⟩ := OrderOne.Below.exists_log_structureFn_bounds d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hT⟩ := OrderOne.Validity.exists_tendsto_log_structureFn d hd cstar hcstar
  -- the bounds at `ν = 0`
  have hI (γ : ℝ) (hγ : 0 < γ) (hle : γ ≤ min γ₁ (min γ₂ γ₃)) (M : ABKModel d) (hM : IsShellModel M γ cstar)
      (hrot : IsRotationInvariant M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
      (e' : Vec d) (he : Book.Ch02.vecNorm e' = 1) (N : ℤ) (hN : 2 ≤ N) :
      (growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2))) * (γ * (N - 2) * Real.log 3) -
          C * (1 + (1 - p) / t) * (Real.sqrt γ + γ * (N - 2) * Real.log 3 / blockLength κ γ) ≤
        Real.log (inviscidStructureFn M e' p N hN).toReal ∧
      Real.log (inviscidStructureFn M e' p N hN).toReal ≤
        p * growthExponent d 1 * (γ * (N - 2) * Real.log 3) +
          C * p * (Real.sqrt γ + γ * (N - 2) * Real.log 3 / blockLength κ γ) := by
    obtain ⟨hle₁, -, hle₃⟩ : γ ≤ γ₁ ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ := by simpa only [le_min_iff] using hle
    have := ivlim_neBot
    have hS := hT γ hγ hle₃ M hM hrot e' he p hp 0 (-N) (by omega)
    simp only [zero_sub, neg_neg] at hS
    have hH := OrderOne.Inviscid.tendsto_height_nu γ cstar (m := 0) (l := -N) (by omega)
    simp only [Int.cast_zero, Int.cast_neg, zero_sub, neg_neg] at hH
    have hb := (exjmain_eventually_molecular γ cstar (-N + 2) one_pos).mono fun ν hν ↦
      hB γ hγ hle₁ { M with nu := ν.1, nu_pos := ν.2 } hM hrot p hp hp1 t ht ht1 e' he (-N) hν 0 (by omega)
    have hE := (hH.div_const (blockLength κ γ : ℝ)).const_add (Real.sqrt γ)
    exact ⟨le_of_tendsto_of_tendsto ((hH.const_mul _).sub (hE.const_mul _)) hS (hb.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto hS ((hH.const_mul _).add (hE.const_mul _)) (hb.mono fun _ h ↦ h.2)⟩
  refine ⟨C, min γ₁ (min γ₂ γ₃), hC, lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_, fun p hpd hp1 ↦ ?_⟩
  · intro γ hγ hle h M hM hrot p hp hp1 t ht ht1 e' he lower upper X X0
    obtain ⟨hle₁, hle₂, -⟩ : γ ≤ γ₁ ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ := by simpa only [le_min_iff] using hle
    obtain ⟨hV, hV0⟩ := hV γ hγ hle₂ M hM hrot e' he p hp
    refine ⟨fun n hρ m hm ↦ ?_, fun N hN ↦ ?_⟩
    · obtain ⟨hX, h0, htop⟩ := hV m n hm
      exact ⟨hX, h0, htop, hB γ hγ hle₁ M hM hrot p hp hp1 t ht ht1 e' he n hρ m hm⟩
    · obtain ⟨hX, h0, htop⟩ := hV0 N hN
      exact ⟨hX, h0, htop, hI γ hγ hle M hM hrot p hp hp1 t ht ht1 e' he N hN⟩
  · have hd2 : (0 : ℝ) < d + 2 := by positivity
    have hp : 0 < p := (by positivity : (0 : ℝ) < 1 / (d + 2)).trans hpd
    rw [div_lt_iff₀ hd2] at hpd
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (p * (d + 2) - 1) / (2 * (d + 2)) := ⟨_, rfl⟩
    have ht : 0 < t := htdef ▸ div_pos (by linarith only [hpd]) (by positivity)
    have ht1 : t ≤ 1 := by
      rw [htdef, div_le_one (by positivity)]
      have := mul_le_mul_of_nonneg_right hp1.le hd2.le
      linarith only [this, hd2]
    have hK : 0 < C * (1 + (1 - p) / t) :=
      mul_pos hC (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by linarith only [hp1]) ht.le))
    generalize hKdef : C * (1 + (1 - p) / t) = K at hK
    -- the block length absorbs the error
    obtain ⟨_, _, _, _, -, -, -, -, -, -, hmol⟩ :=
      OrderOne.Clock.exists_structureFn_growth d hd cstar hcstar κ hκ
    obtain ⟨γ₄, hγ₄, -, hmol⟩ := hmol (4 * K / t) (by positivity)
    refine ⟨min γ₄ (min γ₁ (min γ₂ γ₃)), lt_min hγ₄ (lt_min hγ₁ (lt_min hγ₂ hγ₃)), min_le_right _ _,
      fun γ hγ hle M hM hrot e' he ↦ ?_⟩
    have hle' := hle.trans (min_le_right _ _)
    have hh := (hmol γ hγ (hle.trans (min_le_left _ _))).1
    have hh₀ : (0 : ℝ) < blockLength κ γ := (by positivity : 0 < 4 * K / t).trans_le hh
    have hKh : K / blockLength κ γ ≤ t / 4 := by
      rw [div_le_iff₀ ht] at hh
      rw [div_le_iff₀ hh₀]
      linarith only [hh]
    have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
    refine lowerLogRate_pos (a := t / 4 * (γ * Real.log 3)) (b := K * Real.sqrt γ)
      (fun k ↦ ((hV γ hγ (hle'.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hrot e' he p hp).2
        ((k : ℤ) + 2) (by omega)).2) (by positivity) fun k ↦ ?_
    refine le_trans ?_ (hI γ hγ hle' M hM hrot p hp hp1 t ht ht1 e' he ((k : ℤ) + 2) (by omega)).1
    rw [hKdef]
    push_cast
    rw [add_sub_cancel_right]
    have hG : 0 ≤ γ * k * Real.log 3 := by positivity
    have h1 := mul_le_mul_of_nonneg_right (half_le_coeff (d := d) hp ht htdef) hG
    have h2 := mul_le_mul_of_nonneg_right hKh hG
    rw [show K / (blockLength κ γ : ℝ) * (γ * k * Real.log 3) =
      K * (γ * k * Real.log 3 / blockLength κ γ) by ring] at h2
    linarith only [h1, h2]

end

end ScalarMultifractal.Provider
