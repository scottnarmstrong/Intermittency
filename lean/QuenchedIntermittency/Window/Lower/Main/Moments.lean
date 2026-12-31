module

public import QuenchedIntermittency.Window.Lower.Main.Law
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
import AnomalousScaling.Prelim.Pullback.Haar
import IntermittentField.Block.Objects.Scales
import QuenchedIntermittency.Window.Lower.Main.Exceptions
import QuenchedIntermittency.Moments.Second.Main
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Corollaries.Wedge.CellAvg
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.structureFn_almost_monotone

/-! # Moments of the local spatial averages in Proposition 6.3

The common mean and the second moment of `Z_v` in `sections/04-window.tex:84`.
The second-moment input is the existential-`cflat` form of Theorem 5.6.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Window

private theorem qiwinlowB_directional_mean_of_frobenius {d : ℕ} [NeZero d] (M : ABKModel d)
    {n m : ℤ} (hm : n + 2 ≤ m) (p : ℝ) (e' ζ : Vec d) (r : ℝ≥0∞) :
    let B (y : cellIndex d n (m - 2)) := cellMatrix M.nu_pos hm (z := 0) (z' := y)
      (by simpa only [sub_zero] using y.2)
    let Z := ∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦ Book.Ch02.matrixFrobeniusNorm (B y ω) ^ p)
      ∂M.P.toMeasure
    r * Z ≤ (∫⁻ ω, ENNReal.ofReal (cellAvg _ fun y ↦
      Book.Ch02.vecNorm (matVecMul (B y ω) ζ) ^ p) ∂M.P.toMeasure) →
    structureFn M e' p m n hm ≤ Z →
    r * structureFn M e' p m n hm ≤
      ∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hm ζ ω) ∂M.P.toMeasure := by
  intro B Z hmean hdir
  have heq (ω : ℤ → ShellField d) (i : cellIndex d n (m - 2)) :
      B i ω = cubeMatrix M.nu_pos m 0 (cube (latticePt n i) n) ω := by
    simpa only [B, TwoLevel.latticePt_zero] using
      (cubeMatrix_eq_cellMatrix M.nu_pos hm (z := 0) (z' := i)
        (by simpa only [sub_zero] using i.2) ω).symm
  exact (mul_le_mul_right hdir r).trans (by simpa only [heq, spatialAvg] using hmean)

/-- The normalized directional first moment in the local window at orders between one and two.
The same bound holds at every lattice translate of the window. -/
theorem qiwinlowB_local_first_moment_le_two (d : ℕ) (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {n lp : ℤ} (hn : n ≤ lp) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (e' ζ : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (hζ : Book.Ch02.vecNorm ζ = 1)
    (z : Fin d → ℤ) :
    haveI := neZero_of_model M
    ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ)) * structureFn M e' p (lp + 2) n (by omega) ≤
      ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p
        (cube (latticePt lp z) lp) ω ζ) ∂M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  have hm : n + 2 ≤ lp + 2 := by omega
  have hmean := (columns_signedPerm_moment_bounds_le_two hd hcstar M hM hR hm hp hp₂ ζ hζ).1
  have hdir := (columns_signedPerm_moment_bounds_le_two hd hcstar M hM hR hm hp hp₂ e' he').2.2.2
  have hZ := qiwinlowB_identDistrib_local d hd cstar γ hcstar M hM hR hn z
    (zero_le_one.trans hp) ζ
  have hlaw := (hZ.comp measurable_id.ennreal_ofReal).lintegral_eq
  simp only [Function.comp_apply, id_eq] at hlaw
  rw [hlaw]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hcoef : (d : ℝ) ^ (-2 : ℝ) ≤ (d : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl).trans
    (qiwinlowB_directional_mean_of_frobenius M hm p e' ζ _ hmean hdir)

/-- Transferring Theorem 5.6 to each translated local average gives the common mean and
the uniform first- and second-moment bounds used for (B_2) and (B_3). -/
theorem qiwinlowB_local_moments_of_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      (p < 2 → ∀ (u : Vec d), Book.Ch02.vecNorm u = 1 →
        ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r 2 b) →
      ∀ (lp : ℤ) (hn : n ≤ lp) (e' ζ : Vec d), Book.Ch02.vecNorm e' = 1 → Book.Ch02.vecNorm ζ = 1 →
      let S := (structureFn M e' p (lp + 2) n (by omega)).toReal
      let a := ∫ ω, spatialAvg M p (lp + 2) n (by omega) ζ ω ∂M.P.toMeasure
      let Z := fun z ω ↦ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p
        (cube (latticePt lp z) lp) ω ζ
      let q := if p < 2 then 2 else p / 2
      0 < S ∧ (d : ℝ) ^ (-q) * S ≤ a ∧
      (∀ z : Fin d → ℤ, MemLp (Z z) 2 M.P.toMeasure ∧
        (∫ ω, Z z ω ∂M.P.toMeasure) = a ∧
        (∫ ω, (Z z ω) ^ 2 ∂M.P.toMeasure) ≤ C ^ p * S ^ 2) ∧
      ∀ l : ℤ, lp ≤ l - 5 → 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat →
        ∀ zQ uJ : Fin d → ℤ,
          let V := qiwinlowA_points l lp zQ uJ
          M.P.toMeasure {ω | cellAvg V (fun z ↦ Z z ω) < a / 2} ≤
            ENNReal.ofReal (4 * ((d : ℝ) ^ (2 * q) * C ^ p) / V.ncard) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, cflat, hC, hcflat, hcflat1, H⟩ := qisecond_second_moment_of_growth d hd cstar hcstar κ hκ
  obtain ⟨c', γ', _, Hstar, hc', hc'1, hγ', hγ'1, _, hHstar, H'⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  refine ⟨C, min cflat c', hC, lt_min hcflat hc', (min_le_left _ _).trans hcflat1, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨γflat, hγflat, H⟩ := H Cmol hCmol
  obtain ⟨δ, hδ, _, Hδ⟩ :=
    Range.exists_block_length_threshold hκ.1 (Hstar * (1 + Cmol)) zero_lt_one 0 zero_lt_one
  refine ⟨min γflat (min γ' δ), lt_min hγflat (lt_min hγ' hδ),
    (min_le_right _ _).trans ((min_le_left _ _).trans hγ'1), ?_⟩
  intro γ hγ hγmax M hM hR p hp hpmax n hρ hGrowth lp hn e' ζ he' hζ S a Z q
  let h := blockLength κ γ
  have hh0 : 0 ≤ h := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hhcast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg hh0
  have hh : Hstar * (1 + Cmol) ≤ (h : ℝ) := by
    have hh' := (Hδ γ hγ (hγmax.trans ((min_le_right _ _).trans (min_le_right _ _))) h.toNat hhcast).1
    exact (by exact_mod_cast hhcast : (h.toNat : ℝ) = (h : ℝ)) ▸ hh'
  have hh1 : (1 : ℝ) ≤ h := (one_le_mul_of_one_le_of_one_le hHstar (by linarith)).trans hh
  have hρ' := hρ.trans (div_le_self hCmol hh1)
  have hpmax₁ : p ≤ cflat * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hpmax.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hpmax₂ : p ≤ c' * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hpmax.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hm : n + 2 ≤ lp + 2 := by omega
  let X := spatialAvg M p (lp + 2) n hm ζ
  let T := structureFn M e' p (lp + 2) n hm
  have hp₀ := zero_lt_one.trans_le hp
  have hTfin : 0 < T ∧ T < ⊤ := by
    by_cases h₂ : p < 2
    · have hhh : 0 < blockLength κ γ := by exact_mod_cast (show (0 : ℝ) < h by linarith)
      obtain ⟨r, b, _, hb, _, _⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) (n := n) (m := lp + 2) (hM.1.symm ▸ hhh)
        (by simpa using hm)
      have hg := hGrowth h₂ e' he' r b b b le_rfl le_rfl
      change 0 < structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r b) ∧
        structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r b) < ⊤ ∧ _ at hg
      rw [← hb, structureFunction_eq_cellAvg_of_pos M hR hm he' he' hp₀] at hg
      exact ⟨hg.1, hg.2.1⟩
    · exact (H' Cmol hCmol γ hγ (hγmax.trans ((min_le_right _ _).trans
        (min_le_left _ _))) hh M hM hR n hρ' p (le_of_not_gt h₂) hpmax₂ e' he').1 (lp + 2) hm
  obtain ⟨hT, hTtop⟩ := hTfin
  have hX (z : Fin d → ℤ) := qiwinlowB_identDistrib_local d hd cstar γ hcstar M hM hR hn z (p := p) (by linarith) ζ
  have hXm : AEMeasurable X M.P.toMeasure := (hX 0).aemeasurable_snd
  have hX0 (ω : ℤ → ShellField d) : 0 ≤ X ω :=
    Corollaries.Wedge.wedge_cellAvg_nonneg fun _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have hX2 : (∫⁻ ω, ENNReal.ofReal (X ω) ^ 2 ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * T ^ 2 :=
    H γ hγ (hγmax.trans (min_le_left _ _)) M hM hR p hp hpmax₁ n hρ hGrowth (lp + 2) hm e' ζ he' hζ
  have hbound : ENNReal.ofReal (C ^ p) * T ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hTtop.ne)
  have hXi : Integrable (fun ω ↦ (X ω) ^ 2) M.P.toMeasure := by
    refine ⟨(hXm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (X ω))).2 ?_⟩
    simp_rw [ENNReal.ofReal_pow (hX0 _)]
    exact hX2.trans_lt hbound.lt_top
  have hLp := (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2 hXi
  have hfirst : ENNReal.ofReal ((d : ℝ) ^ (-q)) * T ≤ ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure := by
    by_cases h₂ : p < 2
    · have h := qiwinlowB_local_first_moment_le_two d hd hcstar M hM hR hn hp h₂.le e' ζ he' hζ 0
      have hlaw := ((hX 0).comp measurable_id.ennreal_ofReal).lintegral_eq
      simp only [Function.comp_apply, id_eq] at hlaw
      rw [hlaw] at h
      simpa only [q, h₂, ite_true, T, X] using h
    · have hmean := (columns_signedPerm_moment_bounds hd hcstar M hM hR hm (le_of_not_gt h₂) ζ hζ).1
      have hdir := (columns_signedPerm_moment_bounds hd hcstar M hM hR hm (le_of_not_gt h₂) e' he').2.2.2
      simpa only [q, h₂, ite_false, neg_div] using
        qiwinlowB_directional_mean_of_frobenius M hm p e' ζ _ hmean hdir
  have hS0 : 0 < S := ENNReal.toReal_pos hT.ne' hTtop.ne
  have ha : (d : ℝ) ^ (-q) * S ≤ a := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hLp.integrable (by norm_num))
      (Filter.Eventually.of_forall hX0)] at hfirst
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfirst
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ENNReal.toReal_ofReal (integral_nonneg hX0)] using hh
  have hzmom (z : Fin d → ℤ) : MemLp (Z z) 2 M.P.toMeasure ∧
      (∫ ω, Z z ω ∂M.P.toMeasure) = a ∧
      (∫ ω, (Z z ω) ^ 2 ∂M.P.toMeasure) ≤ C ^ p * S ^ 2 := by
    have hZ := hX z
    refine ⟨hZ.memLp_iff.2 hLp, hZ.integral_eq, ?_⟩
    have he := (hZ.comp (measurable_id.pow_const 2)).integral_eq
    change (∫ ω, (Z z ω) ^ 2 ∂M.P.toMeasure) = ∫ ω, (X ω) ^ 2 ∂M.P.toMeasure at he
    rw [he, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (X ω))
      hXi.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_pow (hX0 _)]
    have hh := ENNReal.toReal_mono hbound hX2
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
      ENNReal.toReal_pow] using hh
  refine ⟨hS0, ha, hzmom, ?_⟩
  classical
  intro l hl hbig zQ uJ V
  have hVfin : V.Finite := qiwinlowA_points_finite hl zQ uJ
  let : Fintype V := hVfin.fintype
  have hV0 : 0 < V.ncard := by
    exact_mod_cast (mul_pos (qiwinlowA_density_pos d)
      (pow_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) _) d)).trans_le
        (qiwinlowA_points_card hd hl hbig zQ uJ)
  let : Nonempty V := Set.nonempty_coe_sort.2 ((Set.ncard_pos hVfin).1 hV0)
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ : 0 < a := (mul_pos (Real.rpow_pos_of_pos hd0 _) hS0).trans_le ha
  have htail := qiwinlowB_prob_average_lt_half hμ
    (fun z : V ↦ (hzmom z).1) (fun z ↦ (hzmom z).2.1) (fun z ↦ (hzmom z).2.2)
    (fun _ _ hne ↦ (qiwinlowB_iIndepFun_local M hM hn zQ uJ (p := p) (by linarith) ζ).indepFun hne)
  have heq : Fintype.card V = Nat.card V := Nat.card_eq_fintype_card.symm
  rw [heq] at htail
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Nat.card_coe_set_eq]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (d : ℝ) ^ (-q) * S) ha 2
  rw [mul_pow, ← Real.rpow_mul_natCast hd0.le, show -q * ((2 : ℕ) : ℝ) = -(2 * q) by push_cast; ring,
    Real.rpow_neg hd0.le] at hsq
  have hprod : S ^ 2 ≤ (d : ℝ) ^ (2 * q) * a ^ 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)] at hsq
    simpa only [mul_comm] using hsq
  have hN0 : (0 : ℝ) < V.ncard := Nat.cast_pos.mpr hV0
  rw [div_le_div_iff₀ (mul_pos hN0 (sq_pos_of_pos hμ)) hN0, ← mul_assoc 4 (C ^ p) (S ^ 2)]
  calc
    _ ≤ 4 * C ^ p * ((d : ℝ) ^ (2 * q) * a ^ 2) * V.ncard :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) hN0.le
    _ = _ := by ring

/-- Transferring Theorem 5.6 to each translated local average gives the common mean and
the uniform first- and second-moment bounds used for (B_2) and (B_3). -/
theorem qiwinlowB_local_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (lp : ℤ) (hn : n ≤ lp) (e' ζ : Vec d), Book.Ch02.vecNorm e' = 1 → Book.Ch02.vecNorm ζ = 1 →
      let S := (structureFn M e' p (lp + 2) n (by omega)).toReal
      let a := ∫ ω, spatialAvg M p (lp + 2) n (by omega) ζ ω ∂M.P.toMeasure
      let Z := fun z ω ↦ lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p
        (cube (latticePt lp z) lp) ω ζ
      0 < S ∧ (d : ℝ) ^ (-p / 2) * S ≤ a ∧
      (∀ z : Fin d → ℤ, MemLp (Z z) 2 M.P.toMeasure ∧
        (∫ ω, Z z ω ∂M.P.toMeasure) = a ∧
        (∫ ω, (Z z ω) ^ 2 ∂M.P.toMeasure) ≤ C ^ p * S ^ 2) ∧
      ∀ l : ℤ, lp ≤ l - 5 → 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - lp).toNat →
        ∀ zQ uJ : Fin d → ℤ,
          let V := qiwinlowA_points l lp zQ uJ
          M.P.toMeasure {ω | cellAvg V (fun z ↦ Z z ω) < a / 2} ≤
            ENNReal.ofReal (4 * ((d : ℝ) * C) ^ p / V.ncard) := by
  obtain ⟨C, c, hC, hc, hc', H⟩ := qiwinlowB_local_moments_of_growth d hd cstar hcstar κ hκ
  refine ⟨C, c, hC, hc, hc', fun R hR ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀', H⟩ := H R hR
  refine ⟨γ₀, hγ₀, hγ₀', fun γ hγ hγmax M hM hrot p hp hpmax n hmol lp hn e' ζ he' hζ ↦ ?_⟩
  have G := H γ hγ hγmax M hM hrot p (one_le_two.trans hp) hpmax n hmol
    (fun h ↦ (not_lt_of_ge hp h).elim) lp hn e' ζ he' hζ
  simpa only [not_lt_of_ge hp, ite_false, neg_div, show 2 * (p / 2) = p by ring,
    Real.mul_rpow (Nat.cast_nonneg d) (zero_le_one.trans hC)] using G

end QuenchedIntermittency.Window
