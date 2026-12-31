module

public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Ext.Window.ResidueOrder
import QuenchedIntermittency.Moments.Scales.Near.Average
import QuenchedIntermittency.Moments.Scales.Near.Oscillation
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.structureFn_almost_monotone
import Mathlib.Algebra.Order.Archimedean.Basic

import QuenchedIntermittency.Ext.Window.OrderRestriction

/-! # Near-scale comparison and almost monotonicity of the structure functions

Lemma 5.5(b), (c), `sections/03-moments.tex:123–140`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- Two outer scales at most one block apart have comparable structure functions.
This is Lemma 5.5(b). -/
theorem qiscaleB_near_of_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (u : Vec d), vecNorm u = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ s s' : ℤ, ∀ (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s'), |s - s'| ≤ blockLength κ γ →
      ENNReal.ofReal (C ^ (-p)) * structureFn M e p s' n hs' ≤ structureFn M e p s n hs ∧
      structureFn M e p s n hs ≤ ENNReal.ofReal (C ^ p) * structureFn M e p s' n hs' := by
  let : NeZero d := ⟨by omega⟩
  classical
  have hJ : ∃ j : ℕ, 4 ≤ j ∧ 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * (1 + (rhoC d + 4) * Real.sqrt d))
      (show (1 : ℝ) < 3 by norm_num)
    refine ⟨max 4 j, le_max_left .., ?_⟩
    have := hj.le.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (le_max_right 4 j))
    linarith
  let jd := Nat.find hJ
  have hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 := (Nat.find_spec hJ).2
  obtain ⟨W, hW, cw, hcw, HW⟩ := qiscaleB_window_average_of_growth d hd hcstar hκ hjd
  obtain ⟨kb, hkb, cx, γx, D, Hx, hcx, -, hγx, hD, hHx, HX⟩ := qiscaleB_osc_moment_of_one_le d hd hcstar hκ
  obtain ⟨ca, γa, _, Ha, hca, -, hγa, -, -, hHa, HA⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  let c := min cw (min cx ca)
  let A : ℝ := d
  let C := 2 * A * W * D
  have hc : 0 < c := lt_min hcw.1 (lt_min hcx hca)
  have hcW : c ≤ cw := min_le_left ..
  have hcX : c ≤ cx := (min_le_right ..).trans (min_le_left ..)
  have hcA : c ≤ ca := (min_le_right ..).trans (min_le_right ..)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA : 1 ≤ A := by
    change (1 : ℝ) ≤ d
    exact_mod_cast (show 1 ≤ d by omega)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hA) hW) hD
  refine ⟨c, C, hc, hcW.trans hcw.2, hC, fun R hR ↦ ?_⟩
  obtain ⟨γw, hγw, HW⟩ := HW c ⟨hc, hcW⟩ R hR
  let H : ℝ := max (max Hx Ha * (1 + max R 1)) ((max (jd + kb + 10) 32 : ℕ) : ℝ)
  obtain ⟨δ, hδ, -, Hδ⟩ :=
    Range.exists_block_length_threshold hκ.1 H zero_lt_one 0 zero_lt_one
  refine ⟨min γw (min γx (min γa δ)), ⟨lt_min hγw.1 (lt_min hγx (lt_min hγa hδ)),
    (min_le_left ..).trans hγw.2⟩, ?_⟩
  intro γ p hr M hM hrot hrd n hmol hGrowth e he
  let h : ℤ := blockLength κ γ
  have hh₀ : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hδ' := ((min_le_right γw _).trans ((min_le_right γx _).trans (min_le_right γa δ)))
  have hh : H ≤ (h : ℝ) := by
    have ht := (Hδ γ hr.1 (hr.2.1.trans hδ') h.toNat (Int.toNat_of_nonneg hh₀)).1
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg hh₀] at ht
  have hhbig : (jd : ℤ) + kb + 10 ≤ h := by
    have ht : ((max (jd + kb + 10) 32 : ℕ) : ℝ) ≤ h := (le_max_right _ _).trans hh
    have ht' : (max (jd + kb + 10) 32 : ℤ) ≤ h := by exact_mod_cast ht
    omega
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show (1 : ℤ) ≤ h by omega)
  have hmol' : molecularRatio M.nu γ cstar (n + 2) ≤ R :=
    hmol.trans (div_le_self hR hh1)
  have hH (u : ℝ) (hu : u ≤ max Hx Ha) (hu₀ : 0 ≤ u) : u * (1 + R) ≤ (h : ℝ) :=
    (show u * (1 + R) ≤ max Hx Ha * (1 + max R 1) by gcongr; exact le_max_left ..).trans
      ((le_max_left _ _).trans hh)
  have hγw' : γ ≤ γw := hr.2.1.trans (min_le_left ..)
  have hγx' : γ ≤ γx := hr.2.1.trans ((min_le_right ..).trans (min_le_left ..))
  have hγa'' : γ ≤ γa := hr.2.1.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hp := hr.2.2.1
  have hp₀ : 0 ≤ p := by linarith
  have hbase := Real.rpow_nonneg (mul_nonneg hr.1.le (zero_le_one.trans hh1)) (-(1 / 2 : ℝ))
  have hXmax := hr.2.2.2.trans (mul_le_mul_of_nonneg_right hcX hbase)
  have hAmax := hr.2.2.2.trans (mul_le_mul_of_nonneg_right hcA hbase)
  have hsmono (s m : ℤ) (hs : n + 2 ≤ s) (hsm : s ≤ m) (hdvd : h ∣ m - s) :
      structureFn M e p s n hs ≤ 2 * structureFn M e p m n (hs.trans hsm) := by
    by_cases hp₂ : 2 ≤ p
    · obtain ⟨-, HA, hExp⟩ := HA R hR γ hr.1 hγa'' (hH Ha (le_max_right ..) (zero_le_one.trans hHa))
        M hM hrot n hmol' p hp₂ hAmax e he
      exact (HA m s hs hsm (Or.inl hdvd)).trans (mul_le_mul' ((ENNReal.ofReal_le_ofReal hExp.le).trans (by norm_num)) le_rfl)
    · have hhh : 0 < blockLength κ γ := by exact_mod_cast (show (0 : ℝ) < h by linarith)
      have h := qwindow_same_residue_le_of_growth M hrot (zero_lt_one.trans_le hp)
        (hM.1.symm ▸ hhh) he (hGrowth (lt_of_not_ge hp₂) e he) hs hsm (hM.1.symm ▸ hdvd)
      simpa only [ENNReal.ofReal_ofNat] using h
  have hupper (s s' : ℤ) (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s') (hss : |s - s'| ≤ h) :
      structureFn M e p s n hs ≤ ENNReal.ofReal (C ^ p) * structureFn M e p s' n hs' := by
    let m := s + 2 * h
    let j := s' + jd + 5
    have hgap : h ≤ m - s' ∧ m - s' ≤ 3 * h := by
      obtain ⟨hl, hu⟩ := abs_le.mp hss
      constructor <;> dsimp [m] <;> omega
    have hm : n + 2 ≤ m := by dsimp [m]; omega
    have hw := HW ⟨hr.1, hγw', hp, hr.2.2.2⟩ M hM hrot hrd n hmol hGrowth e he m s' hs'
      (by omega) e he
    have hx := HX R hR γ hr.1 hγx' (hH Hx (le_max_left ..) (by linarith)) M hM hrot e he
      n m j (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [j]; omega) hmol' p hp hXmax
    have hmain := hw.trans (mul_le_mul' le_rfl hx)
    let X : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω) e) ^ p) ∂M.P.toMeasure
    change X ≤ _ at hmain
    let B (y : cellIndex d n (m - 2)) := cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2)
    let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ matrixFrobeniusNorm (B y ω) ^ p) ∂M.P.toMeasure
    have hmat (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
        cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω = B y ω := by
      have hh := cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2) ω
      simpa only [TwoLevel.latticePt_zero] using hh
    have hSm : structureFn M e p m n hm ≤ ENNReal.ofReal (A ^ p) * X := by
      have hcoef {q : ℝ} (hqp : q ≤ p) :
          ENNReal.ofReal (A ^ q) ≤ ENNReal.ofReal (A ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hA hqp)
      by_cases hp₂ : 2 ≤ p
      · have hcols := columns_signedPerm_moment_bounds hd hcstar M hM hrot hm hp₂ e he
        have hZX : ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * Z ≤ X := by
          simpa only [X, hmat] using hcols.1
        have hcancel : ENNReal.ofReal (A ^ (p / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) = 1 := by
          dsimp only [A]
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hdpos,
            show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
        exact hcols.2.2.2.trans ((by
          simpa only [← mul_assoc, hcancel, one_mul] using
            mul_le_mul' (le_refl (ENNReal.ofReal (A ^ (p / 2)))) hZX :
            Z ≤ ENNReal.ofReal (A ^ (p / 2)) * X).trans
          (mul_le_mul' (hcoef (by linarith)) le_rfl))
      · have hcols := columns_signedPerm_moment_bounds_le_two hd hcstar M hM hrot hm hp (le_of_not_ge hp₂) e he
        have hZX : ENNReal.ofReal ((d : ℝ)⁻¹) * Z ≤ X := by
          simpa only [X, hmat] using hcols.1
        have hcancel : ENNReal.ofReal (A ^ (1 : ℝ)) * ENNReal.ofReal ((d : ℝ)⁻¹) = 1 := by
          rw [Real.rpow_one, ← ENNReal.ofReal_mul (zero_le_one.trans hA)]
          dsimp only [A]
          rw [mul_inv_cancel₀ hdpos.ne', ENNReal.ofReal_one]
        exact hcols.2.2.2.trans ((by
          simpa only [← mul_assoc, hcancel, one_mul] using
            mul_le_mul' (le_refl (ENNReal.ofReal (A ^ (1 : ℝ)))) hZX :
            Z ≤ ENNReal.ofReal (A ^ (1 : ℝ)) * X).trans (mul_le_mul' (hcoef hp) le_rfl))
    have hsm := hsmono s m hs (show s ≤ m by dsimp [m]; omega)
      ⟨2, by dsimp [m]; ring⟩
    have htwo : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal ((Real.rpow_one 2).ge.trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two hp))
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * structureFn M e p m n hm :=
        hsm.trans (mul_le_mul' htwo le_rfl)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (A ^ p) *
          ((ENNReal.ofReal (W ^ p) * structureFn M e p s' n hs') * ENNReal.ofReal (D ^ p))) :=
        mul_le_mul' le_rfl (hSm.trans (mul_le_mul' le_rfl hmain))
      _ = _ := by
        dsimp only [C]
        simp only [Real.mul_rpow (by positivity : 0 ≤ 2 * A * W) (zero_le_one.trans hD),
          Real.mul_rpow (by positivity : 0 ≤ 2 * A) (zero_le_one.trans hW),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hA)]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ac_rfl
  intro s s' hs hs' hss
  refine ⟨?_, hupper s s' hs hs' hss⟩
  have hRev := hupper s' s hs' hs (by simpa only [abs_sub_comm] using hss)
  have hcancel : ENNReal.ofReal (C ^ (-p)) * ENNReal.ofReal (C ^ p) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hC) _),
      ← Real.rpow_add (by linarith : 0 < C), neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  simpa only [← mul_assoc, hcancel, one_mul] using
    mul_le_mul' (le_refl (ENNReal.ofReal (C ^ (-p)))) hRev

/-- Two outer scales at most one block apart have comparable structure functions.
This is Lemma 5.5(b). -/
theorem qiscaleB_near (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ s s' : ℤ, ∀ (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s'), |s - s'| ≤ blockLength κ γ →
      ENNReal.ofReal (C ^ (-p)) * structureFn M e p s' n hs' ≤ structureFn M e p s n hs ∧
      structureFn M e p s n hs ≤ ENNReal.ofReal (C ^ p) * structureFn M e p s' n hs' := by
  refine qwindow_restrict_near_order (qiscaleB_near_of_growth d hd hcstar hκ) ?_
  intro _ _ _ _ hp G M hM hrot hrd n hmol
  exact G M hM hrot hrd n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

/-- Almost monotonicity between arbitrary ordered outer scales, Lemma 5.5(c). -/
theorem qiscaleB_monotone_of_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    (p < 2 → ∀ (u : Vec d), vecNorm u = 1 →
      ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r 2 b) →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ s₁ s₂ : ℤ, ∀ (h₁ : n + 2 ≤ s₁) (h₂ : s₁ ≤ s₂),
      structureFn M e p s₁ n h₁ ≤ 2 * ENNReal.ofReal (C ^ p) * structureFn M e p s₂ n (h₁.trans h₂) := by
  obtain ⟨cb, C, hcb, hcb', hC, HB⟩ := qiscaleB_near_of_growth d hd hcstar hκ
  obtain ⟨ca, γa, _, H, hca, -, hγa, -, -, hH, HA⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  refine ⟨min cb ca, C, lt_min hcb hca, (min_le_left ..).trans hcb', hC, fun R hR ↦ ?_⟩
  obtain ⟨γb, hγb, HB⟩ := HB R hR
  obtain ⟨δ, hδ, -, Hδ⟩ := Range.exists_block_length_threshold hκ.1 (H * (1 + R)) zero_lt_one 0 zero_lt_one
  refine ⟨min γb (min γa δ), ⟨lt_min hγb.1 (lt_min hγa hδ), (min_le_left ..).trans hγb.2⟩, ?_⟩
  intro γ p hr M hM hrot hrd n hmol hGrowth e he s₁ s₂ h₁ h₂
  let h : ℤ := blockLength κ γ
  have hh₀ : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have ht := (Hδ γ hr.1 (hr.2.1.trans ((min_le_right ..).trans (min_le_right ..)))
    h.toNat (Int.toNat_of_nonneg hh₀)).1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hh₀] at ht
  have hh : (1 : ℝ) ≤ h := (one_le_mul_of_one_le_of_one_le hH (by linarith)).trans ht
  have hhZ : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have hmol' : molecularRatio M.nu γ cstar (n + 2) ≤ R := hmol.trans (div_le_self hR hh)
  have hfac := Real.rpow_nonneg (mul_nonneg hr.1.le (zero_le_one.trans hh)) (-(1 / 2 : ℝ))
  have hpA := hr.2.2.2.trans (mul_le_mul_of_nonneg_right (min_le_right cb ca) hfac)
  have hpB := hr.2.2.2.trans (mul_le_mul_of_nonneg_right (min_le_left cb ca) hfac)
  let s := s₁ + ((s₂ - s₁) / h) * h
  have hs₁ : s₁ ≤ s := le_add_of_nonneg_right (mul_nonneg (Int.ediv_nonneg (sub_nonneg.mpr h₂) hh₀) hh₀)
  have hdiff : s₂ - s = (s₂ - s₁) % h := by
    have ht := Int.emod_add_mul_ediv (s₂ - s₁) h
    dsimp [s]
    rw [mul_comm ((s₂ - s₁) / h) h]
    omega
  have hs₂ : s ≤ s₂ := sub_nonneg.mp (hdiff.symm ▸ Int.emod_nonneg _ hhZ.ne')
  have hs : |s - s₂| ≤ h := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs₂), hdiff]
    exact (Int.emod_lt_of_pos _ hhZ).le
  have hdvd : h ∣ s - s₁ := by
    refine ⟨(s₂ - s₁) / h, ?_⟩
    dsimp [s]
    rw [add_sub_cancel_left, mul_comm]
  have hB := (HB ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2.1, hpB⟩ M hM hrot hrd n hmol hGrowth e he
    s s₂ (h₁.trans hs₁) (h₁.trans h₂) hs).2
  have hA : structureFn M e p s₁ n h₁ ≤ 2 * structureFn M e p s n (h₁.trans hs₁) := by
    by_cases hp₂ : 2 ≤ p
    · obtain ⟨-, HA, hExpo⟩ := HA R hR γ hr.1 (hr.2.1.trans ((min_le_right ..).trans (min_le_left ..)))
        ht M hM hrot n hmol' p hp₂ hpA e he
      exact (HA s s₁ h₁ hs₁ (Or.inl hdvd)).trans
        (mul_le_mul' ((ENNReal.ofReal_le_ofReal hExpo.le).trans (by norm_num)) le_rfl)
    · have h := qwindow_same_residue_le_of_growth M hrot (zero_lt_one.trans_le hr.2.2.1)
        (hM.1.symm ▸ hhZ) he (hGrowth (lt_of_not_ge hp₂) e he) h₁ hs₁ (hM.1.symm ▸ hdvd)
      simpa only [ENNReal.ofReal_ofNat] using h
  exact hA.trans ((mul_le_mul' le_rfl hB).trans_eq (mul_assoc _ _ _).symm)

/-- Almost monotonicity between arbitrary ordered outer scales, Lemma 5.5(c). -/
theorem qiscaleB_monotone (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ Cmol ≥ (0 : ℝ),
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ s₁ s₂ : ℤ, ∀ (h₁ : n + 2 ≤ s₁) (h₂ : s₁ ≤ s₂),
      structureFn M e p s₁ n h₁ ≤ 2 * ENNReal.ofReal (C ^ p) * structureFn M e p s₂ n (h₁.trans h₂) := by
  refine qwindow_restrict_near_order (qiscaleB_monotone_of_growth d hd hcstar hκ) ?_
  intro _ _ _ _ hp G M hM hrot hrd n hmol
  exact G M hM hrot hrd n hmol (fun h ↦ (not_lt_of_ge hp h).elim)

end QuenchedIntermittency.Moments
