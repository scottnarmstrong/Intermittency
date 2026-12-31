module

public import SpontaneousStochasticity.Bilinear.InteriorSample
public import SpontaneousStochasticity.Bilinear.CellAmplifier
import SpontaneousStochasticity.Bilinear.CellPairing
import SpontaneousStochasticity.Bilinear.UpperShellDivergence
import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import SpontaneousStochasticity.Pairing.Law
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The measurable interior-cell majorant -/

public section

namespace SpontaneousStochasticity.Bilinear

open ABKHomogenization Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open CutoffRegularity Homogenization MeasureTheory Pairing PairingScaling Resolvent Set
open scoped ENNReal

/-- The absolute contribution of each interior cell has a measurable
majorant whose integral is bounded by the local pairing fourth moment
times the cell volume and the inverse squared cell scale. -/
theorem bilinear_cell_majorant (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar Creg : ℝ) (hcs : 0 < cstar)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ) (lam : Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (ν : Ioi (0 : ℝ)) (n : ℤ) (z : Vec d),
            let a := (3 : ℝ) ^ n
            let R := (3 : ℝ) ^ M
            let Q := openCube (0 : Vec d) R
            let W := openCube z ((3 : ℝ) ^ (n + 2))
            let Qz := openCube z a
            let s := (effectiveDiffusivity P hP n ν : ℝ)
            let hg := And.intro hγ (hsmall.trans hcap)
            let Z := fun (j : ShellSequence d) (f : ScalarL2 Q) =>
              killedResolventOnSamples hg j 0 R ν.property lam.property.le f
            n + 2 ≤ (M : ℤ) → W ⊆ Q →
            ∀ (f g : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) → MemLp g ∞ (volume.restrict Q) →
              ∀ (χ : Vec d → ℝ) (K : ℝ), 0 ≤ K →
                ContDiff ℝ 1 χ → HasCompactSupport χ → tsupport χ ⊆ Qz →
                pairingTestSize n χ ≤ ENNReal.ofReal K →
                ∃ Y : ShellSequence d → ℝ≥0∞, Measurable Y ∧
                  (∀ᵐ j ∂P.toMeasure, ENNReal.ofReal
                    |∫ x in Qz, χ x * ((ν : ℝ) * inner ℝ
                      (ZeroTraceSobolev.gradient (Z j f) x)
                      (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g) x))| ≤ Y j) ∧
                  (∫⁻ j, Y j ∂P.toMeasure) ≤
                    ENNReal.ofReal (C * K * (volume Qz).toReal * a⁻¹ ^ 2 *
                      lpNorm f ∞ (volume.restrict Q) * lpNorm g ∞ (volume.restrict Q)) *
                      (ENNReal.ofReal s * localPairingFourthMoment hP Creg n ν) := by
  classical
  have hCreg : 1 ≤ Creg := by obtain ⟨_, _, _, _, _, hCreg, _⟩ := hreg; exact hCreg
  have hc : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨kC, C1, gS, hgS, hScap, hS⟩ := bilinear_interior_sample d hd cstar Creg hcs hreg
  obtain ⟨gA, CA, hgA, _, hCA, hA⟩ := bilinear_cell_amplifier_moment d cstar Creg hcs hc
  let t := (4 * Creg)⁻¹
  have ht : 0 < t := by dsimp only [t]; positivity
  let g0 := min (min gS gA) (t ^ 2)
  have hgl := (min_le_left (min gS gA) (t ^ 2)).trans (min_le_left gS gA)
  refine ⟨g0, lt_min (lt_min hgS hgA) (sq_pos_of_pos ht), hgl.trans hScap, ?_⟩
  intro γ hγ hsmall M lam
  have hsmallS := hsmall.trans hgl
  have hsmallA := (hsmall.trans (min_le_left _ _)).trans (min_le_right gS gA)
  have hγlt : γ < 1 := (hsmallS.trans hScap).trans_lt (by norm_num)
  let β := Creg * Real.sqrt γ
  have hβ : 0 ≤ β := mul_nonneg hc.le (Real.sqrt_nonneg _)
  have hβ' : β < 1 / 2 := by
    have h := Real.sqrt_le_sqrt (hsmall.trans (min_le_right (min gS gA) (t ^ 2)))
    rw [Real.sqrt_sq ht.le] at h
    have he : Creg * t = 1 / 4 := by dsimp only [t]; field_simp
    exact ((mul_le_mul_of_nonneg_left h hc.le).trans_eq he).trans_lt (by norm_num)
  obtain ⟨CS, hCS, hsample⟩ := hS γ hγ hsmallS M lam
  refine ⟨CA * CS ^ 2, by positivity, ?_⟩
  intro P hP ν n z a R Q W Qz s hg Z hn hw f g hf hg' χ K hK hχ hcχ hsub htest
  obtain ⟨hXm, hXt, hae⟩ := hsample P hP ν n z hn hw
  let X := literalCutoffDepth hP ν C1 (1 - β) kC (n + 2) z
  let H := bilinear_shell_factor (γ := γ) n z s
  let T (j : ShellSequence d) := ENNReal.ofReal ((3 : ℝ) ^ (β * (X j : ℝ)))
  let Y₀ (j : ShellSequence d) := localPairingRandomScore hP Creg n ν z j * ((1 + H j) * T j) ^ 2
  obtain ⟨hYm, hY⟩ := hA γ hγ hsmallA hβ' P hP n z ν X hXm hXt
  let F₀ := lpNorm f ∞ (volume.restrict Q)
  let G₀ := lpNorm g ∞ (volume.restrict Q)
  let L := CS ^ 2 * K * (volume Qz).toReal * a⁻¹ ^ 2 * F₀ * G₀
  let Y (j : ShellSequence d) := ENNReal.ofReal (L * s) * Y₀ j
  have hs : 0 < s := (effectiveDiffusivity P hP n ν).property
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hF₀ : 0 ≤ F₀ := lpNorm_nonneg
  have hG₀ : 0 ≤ G₀ := lpNorm_nonneg
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨Y, measurable_const.mul hYm, ?_, ?_⟩
  · filter_upwards [hae] with j hj
    obtain ⟨hj, hp⟩ := hj
    let jreg : OmegaReg d γ := ⟨j, hj⟩
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    obtain ⟨u, F, hu, huc, hFc, huf, hNu⟩ := hp false f hf
    obtain ⟨v, G, hv, hvc, hGc, hvg, hNv⟩ := hp true g hg'
    have hNu' := hNu.trans_lt ENNReal.ofReal_lt_top
    have hNv' := hNv.trans_lt ENNReal.ofReal_lt_top
    have hc₀ := bilinear_cell_pairing hP Creg hβ hβ' ν n z jreg u v F G χ huc hvc hFc hGc
      (by simpa only [Bool.false_eq_true, ite_false, one_smul] using huf)
      (by simpa only [ite_true, neg_one_smul] using hvg)
      hχ hcχ hsub hNu' hNv'
    have hQU : Qz ⊆ U := by
      change openCube z ((3 : ℝ) ^ n) ⊆ openCube z ((3 : ℝ) ^ (n + 1))
      rw [Classical.openCube_eq_supBall _ ha, Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.ball_subset_ball
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
    have hμ := ae_mono (Measure.restrict_mono hQU (le_refl volume))
    have he : (∫ x in Qz, χ x * ((ν : ℝ) * inner ℝ
        (ZeroTraceSobolev.gradient (Z j f) x)
        (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g) x))) =
        ν.1 * (∫ x in Qz, χ x * vecDot (u.grad x) (v.grad x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu.filter_mono hμ, hv.filter_mono hμ] with x hx hx'
      simp only [Bool.false_eq_true, ite_false, ite_true] at hx hx'
      rw [hx, hx']
      simp only [PiLp.inner_apply, Real.inner_apply, vecDot, Function.comp_apply]
      ring
    let K₀ := CS * (1 + (upperShellSize jreg n z).toReal / s) * (T j).toReal * a⁻¹
    have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
    have hT (j : ShellSequence d) : (T j).toReal = (3 : ℝ) ^ (β * (X j : ℝ)) :=
      ENNReal.toReal_ofReal (by positivity)
    have hnorm1 : (holderPairNorm n β s U u.toFun F).toReal ≤ K₀ * F₀ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNu
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      simpa only [K₀, hT] using h
    have hnorm2 : (holderPairNorm n β s U v.toFun G).toReal ≤ K₀ * G₀ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNv
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      simpa only [K₀, hT] using h
    have htest' : (pairingTestSize n χ).toReal ≤ K := by
      simpa only [ENNReal.toReal_ofReal hK] using ENNReal.toReal_mono ENNReal.ofReal_ne_top htest
    rw [he]
    have hprod :
        (pairingTestSize n χ).toReal * (volume Qz).toReal * s *
            (localPairingRandomScore hP Creg n ν z j).toReal *
            (holderPairNorm n β s U u.toFun F).toReal * (holderPairNorm n β s U v.toFun G).toReal ≤
          K * (volume Qz).toReal * s * (localPairingRandomScore hP Creg n ν z j).toReal *
            (K₀ * F₀) * (K₀ * G₀) := by
      gcongr
    refine (ENNReal.ofReal_le_ofReal (hc₀.trans hprod)).trans_eq ?_
    · have hH : (H j).toReal = (upperShellSize jreg n z).toReal / s := by
        simp only [H, bilinear_shell_factor, dite_eq_left hj, jreg, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), div_eq_mul_inv]
      have hHfin : H j ≠ ⊤ := by
        change (if hj : j ∈ OmegaReg d γ then upperShellSize ⟨j, hj⟩ n z *
          ENNReal.ofReal s⁻¹ else 0) ≠ ⊤
        rw [dite_eq_left hj]
        exact ENNReal.mul_ne_top (bilinear_upper_shell_divergence_bounds hγlt jreg n z).1.ne ENNReal.ofReal_ne_top
      have hRfin := (localPairingRandomScore_lt_top hP Creg hβ hβ' n ν z j).ne
      have hHrepr : H j = ENNReal.ofReal ((upperShellSize jreg n z).toReal / s) :=
        (ENNReal.ofReal_toReal hHfin).symm.trans (congrArg ENNReal.ofReal hH)
      dsimp only [Y, Y₀]
      rw [hHrepr, show T j = ENNReal.ofReal ((3 : ℝ) ^ (β * (X j : ℝ))) from rfl,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
      conv_rhs => rw [← ENNReal.ofReal_toReal hRfin]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg hL hs.le)]
      congr 1
      dsimp only [L, K₀]
      rw [hT]
      ring
  · dsimp only [Y]
    rw [lintegral_const_mul _ hYm]
    refine (mul_le_mul_right hY _).trans_eq ?_
    rw [← mul_assoc, mul_right_comm (ENNReal.ofReal (L * s)), ← ENNReal.ofReal_mul (mul_nonneg hL hs.le),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    dsimp only [L]
    ring

end SpontaneousStochasticity.Bilinear
