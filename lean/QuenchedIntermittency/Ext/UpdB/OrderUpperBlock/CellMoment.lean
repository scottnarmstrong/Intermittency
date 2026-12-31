module

public import AnomalousScaling.Root.Moments.Centre
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Ext.Upd.Excess.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.CellError
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterMoment
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Root.Defs.Sigma

/-! # Uniform moments of the cell factors

Step 5e of Section 11 (`sections/12-order.tex:225–226`): `E[(Z₁ Z₂²)^q] ≤ C^q` for
`1 ≤ q ≤ (C γ)⁻¹`. The factors of the cells `Q` and `T_{n+2}` are centred for the cutoff `m`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

/-- `Z₁ Z₂²` for the cell `z + □_n` and the cutoff `m`. -/
@[expose] noncomputable def cellFactor {d : ℕ} [NeZero d] (M : ABKModel d) (z : Vec d) (n m : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  (1 + homogErrorS (1 / 32) 1 z n
      (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z n m ω) (sigmaBar M n)) *
    (1 + homogErrorS (1 / 32) 1 z (n + 2)
      (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z (n + 2) m ω)
        (sigmaBar M (n + 2))) ^ 2

private theorem lintegral_nine_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {G : Ω → ℝ≥0∞} (hG : Measurable G) {K D q : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hq : 1 ≤ q) (hZ₀ : ∀ ω, 0 ≤ Z ω) (hZ : ∀ᵐ ω ∂μ, ENNReal.ofReal (Z ω) ≤ ENNReal.ofReal K * G ω ^ 9)
    (hmom : eLpNorm G (ENNReal.ofReal (9 * q)) μ ≤ ENNReal.ofReal D) :
    ∫⁻ ω, ENNReal.ofReal (Z ω ^ q) ∂μ ≤ ENNReal.ofReal ((K * D ^ 9) ^ q) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have h9 : 0 < 9 * q := by positivity
  have hpow : ∫⁻ ω, G ω ^ (9 * q) ∂μ ≤ ENNReal.ofReal D ^ (9 * q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 h9).ne' ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable, ENNReal.toReal_ofReal h9.le] at hmom
    simp only [enorm_eq_self] at hmom
    have h := ENNReal.rpow_le_rpow hmom h9.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel h9.ne', ENNReal.rpow_one] at h
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Z ω ^ q) ≤ ENNReal.ofReal K ^ q * G ω ^ (9 * q) := by
    filter_upwards [hZ] with ω hω
    rw [← ENNReal.ofReal_rpow_of_nonneg (hZ₀ ω) hq₀.le]
    refine (ENNReal.rpow_le_rpow hω hq₀.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ← ENNReal.rpow_natCast_mul]
    norm_num
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul _ (hG.pow_const _)]
  refine (mul_le_mul_right hpow _).trans_eq ?_
  rw [Real.mul_rpow hK (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg hK _),
    ENNReal.ofReal_rpow_of_nonneg hK hq₀.le, ENNReal.ofReal_rpow_of_nonneg hD h9.le,
    ← Real.rpow_natCast_mul hD]
  norm_num

private theorem prefactor_le {A B C a b : ℝ} {o o' : ℝ≥0∞} (hC : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ho : o ≠ ∞) (ho' : o' ≠ ∞) (hB₀ : 0 ≤ B) (hA : A ≤ C * (1 + a + o.toReal) ^ 3)
    (hB : B ≤ C * (1 + b + o'.toReal) ^ 3) :
    ENNReal.ofReal (A * B ^ 2) ≤ ENNReal.ofReal (C ^ 3) *
      (1 + ENNReal.ofReal a + ENNReal.ofReal b + o + o') ^ 9 := by
  have hr : 0 ≤ o.toReal := ENNReal.toReal_nonneg
  have hr' : 0 ≤ o'.toReal := ENNReal.toReal_nonneg
  have hC₀ := zero_le_one.trans hC
  have key (c s : ℝ) : c * s ^ 3 * (c * s ^ 3) ^ 2 = c ^ 3 * s ^ 9 := by ring
  let S := 1 + a + b + o.toReal + o'.toReal
  have hS : 0 ≤ S := by positivity
  have e : 1 + ENNReal.ofReal a + ENNReal.ofReal b + o + o' = ENNReal.ofReal S := by
    dsimp only [S]
    rw [ENNReal.ofReal_add (by positivity) hr', ENNReal.ofReal_add (by positivity) hr,
      ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_add zero_le_one ha,
      ENNReal.ofReal_toReal ho, ENNReal.ofReal_toReal ho', ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_pow hS, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA' : A ≤ C * S ^ 3 := hA.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by dsimp only [S]; linarith only [hb, hr']) 3) hC₀)
  have hB' : B ≤ C * S ^ 3 := hB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by dsimp only [S]; linarith only [ha, hr]) 3) hC₀)
  calc A * B ^ 2 ≤ (C * S ^ 3) * (C * S ^ 3) ^ 2 :=
        mul_le_mul hA' (pow_le_pow_left₀ hB₀ hB' 2) (sq_nonneg B) (by positivity)
    _ = C ^ 3 * S ^ 9 := key C S

/-- **`12-order.tex:225–226`.** The factor `Z₁ Z₂²` is measurable and at least one, and
`E[(Z₁ Z₂²)^q] ≤ C^q` for `1 ≤ q ≤ (C γ)⁻¹`, uniformly in the cell and the cutoff. -/
theorem exists_cellFactor_moment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (z : Vec d) (n m : ℤ), n + 2 ≤ m →
          Measurable (cellFactor M z n m) ∧ (∀ ω, 1 ≤ cellFactor M z n m ω) ∧
            ∀ q : ℝ, 1 ≤ q → q ≤ (C * γ)⁻¹ →
              ∫⁻ ω, ENNReal.ofReal (cellFactor M z n m ω ^ q) ∂M.P.toMeasure ≤
                ENNReal.ofReal (C ^ q) := by
  obtain ⟨Cq, γ₁, hγ₁, hcell⟩ := qAnnB_cellPrefactor_moments d hd hcstar
  obtain ⟨C₁, hC₁, herr⟩ := exists_cellError_le d hd (c := 2 * (Real.sqrt cstar)⁻¹) (by positivity)
  obtain ⟨_, γ₂, -, hγ₂, hroot⟩ := sigmaBar_root_bounds d hcstar
  obtain ⟨C₂, γ₃, hC₂, hγ₃, hE⟩ := FirstOrder.foMatching_eLpNorm_le d cstar hcstar
  obtain ⟨C₃, hC₃, ho⟩ := exists_eLpNorm_outerColumn_le
  have hC₂₀ := zero_le_one.trans hC₂
  have hC₃₀ := zero_le_one.trans hC₃
  let D := 1 + 64 * C₂ + 2 * C₃
  have hD : 1 ≤ D := by
    have : 0 ≤ 64 * C₂ + 2 * C₃ := by positivity
    dsimp only [D]
    linarith only [this]
  let C := max (C₁ ^ 3 * D ^ 9) (9 * C₂)
  have hC : 1 ≤ C := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC₁) (one_le_pow₀ hD)).trans
    (le_max_left _ _)
  refine ⟨C, min (min γ₁ γ₂) (min γ₃ (1 / 256)), hC, by positivity, ?_⟩
  intro γ M hM hrot hγ z n m hnm
  obtain ⟨h₁₂, h₃₄⟩ := le_min_iff.1 hγ
  obtain ⟨hγ₁', hγ₂'⟩ := le_min_iff.1 h₁₂
  obtain ⟨hγ₃', hγ₄'⟩ := le_min_iff.1 h₃₄
  obtain ⟨hmeas, hone, -⟩ := hcell γ M hM hrot hγ₁' z n m hnm
  refine ⟨hmeas, hone, fun q hq hqγ ↦ ?_⟩
  have hMγ : M.gamma = γ := hM.1
  have hγ0 : 0 < γ := hMγ ▸ M.shellPrefix.gamma_pos
  have hC₀ := zero_lt_one.trans_le hC
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hCq : C * (q * γ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hqγ (show 0 ≤ C * γ by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at this
    linarith only [this]
  have h9q : 9 * C₂ * (q * γ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hCq
  have hroot9 : Real.sqrt (9 * q * γ) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have := mul_le_mul_of_nonneg_right hC₂ (show 0 ≤ 9 * (q * γ) by positivity)
    linarith only [this, h9q]
  let E (i : ℤ) (ω : ℤ → ShellField d) : ℝ :=
    homogErrorS (1 / 32) 1 z i (coeffField M.nu i ω).toFun (sigmaBar M i)
  let G (ω : ℤ → ShellField d) : ℝ≥0∞ := 1 + ENNReal.ofReal (E n ω) + ENNReal.ofReal (E (n + 2) ω) +
    outerColumn γ ω z n + outerColumn γ ω z (n + 2)
  let p := ENNReal.ofReal (9 * q)
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.2 (by linarith only [hq])
  have hσ (i : ℤ) : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have hE₀ (i : ℤ) (ω : ℤ → ShellField d) : 0 ≤ E i ω := homogErrorS_nonneg (by norm_num) ..
  have hEm (i : ℤ) : Measurable (E i) :=
    FirstOrder.foMeasurable_homogErrorS M i z i (by norm_num) (hσ i)
  have hom (i : ℤ) := measurable_outerColumn γ z i
  have hEp (i : ℤ) : eLpNorm (fun ω ↦ ENNReal.ofReal (E i ω)) p M.P.toMeasure ≤
      ENNReal.ofReal (32 * C₂) := by
    have h₁ : eLpNorm (fun ω ↦ ENNReal.ofReal (E i ω)) p M.P.toMeasure ≤
        eLpNorm (E i) p M.P.toMeasure :=
      eLpNorm_mono_enorm (hEm i).ennreal_ofReal.aestronglyMeasurable fun ω ↦ by
        rw [enorm_eq_self, Real.enorm_of_nonneg (hE₀ i ω)]
    refine h₁.trans ((hE γ M hM hrot hγ₃' i z (1 / 32) (by linarith only [hγ₄']) (by norm_num)
      (9 * q) (by linarith only [hq]) ?_).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← one_div, le_div_iff₀ (by positivity)]
      linarith only [h9q]
    · have := mul_le_mul_of_nonneg_left hroot9 (show 0 ≤ 32 * C₂ by positivity)
      norm_num
      linarith only [this]
  have hop (i : ℤ) : eLpNorm (fun ω ↦ outerColumn γ ω z i) p M.P.toMeasure ≤
      ENNReal.ofReal C₃ := by
    have h := ho d M z i (9 * q) (by linarith only [hq])
    rw [hMγ] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC₃₀ hroot9))
  have hGm : Measurable G := (((measurable_const.add (hEm n).ennreal_ofReal).add
    (hEm (n + 2)).ennreal_ofReal).add (hom n)).add (hom (n + 2))
  have hGp : eLpNorm G p M.P.toMeasure ≤ ENNReal.ofReal D := by
    have h1 : eLpNorm (fun _ : ℤ → ShellField d ↦ (1 : ℝ≥0∞)) p M.P.toMeasure ≤
        ENNReal.ofReal 1 := by
      rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne _), measure_univ,
        ENNReal.one_rpow, mul_one, enorm_eq_self, ENNReal.ofReal_one]
    have e : ENNReal.ofReal D = ENNReal.ofReal 1 + ENNReal.ofReal (32 * C₂) +
        ENNReal.ofReal (32 * C₂) + ENNReal.ofReal C₃ + ENNReal.ofReal C₃ := by
      rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
      · congr 1
        dsimp only [D]
        ring
      all_goals positivity
    rw [e]
    refine (eLpNorm_add_le hp).trans
      (add_le_add ?_ (hop _))
    refine (eLpNorm_add_le hp).trans
      (add_le_add ?_ (hop _))
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ (hEp _))
    exact (eLpNorm_add_le hp).trans (add_le_add h1 (hEp _))
  have hfin (i : ℤ) : ∀ᵐ ω ∂M.P.toMeasure, outerColumn γ ω z i ≠ ∞ :=
    hMγ ▸ ae_outerColumn_ne_top M z i
  have hZ : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (cellFactor M z n m ω) ≤
      ENNReal.ofReal (C₁ ^ 3) * G ω ^ 9 := by
    filter_upwards [hfin n, hfin (n + 2), Cutoff.ae_lowerTailGood M] with ω h₁ h₂ hω
    have hle (i : ℤ) (hi : i ≤ m) (hf : outerColumn γ ω z i ≠ ∞) := herr M ω hω z i m hi
      ((hroot M hM.2.1 (hMγ.trans_le hγ₂') i i le_rfl).1) (by rwa [hMγ])
    have k₁ := hle n (by omega) h₁
    have k₂ := hle (n + 2) hnm h₂
    rw [hMγ] at k₁ k₂
    exact prefactor_le hC₁ (hE₀ n ω) (hE₀ (n + 2) ω) h₁ h₂ (zero_le_one.trans
      (le_add_of_nonneg_right (homogErrorS_nonneg (by norm_num) ..))) k₁ k₂
  exact (lintegral_nine_le hGm (by positivity) (by positivity) hq
    (fun ω ↦ zero_le_one.trans (hone ω)) hZ hGp).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (le_max_left _ _) hq₀.le))

end QuenchedIntermittency.OrderBlock
