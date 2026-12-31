module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Shell.SampleSpace
import Mathlib.Basic.Real.Pointwise
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-! # Cutoff-scale moments of a band of block shells -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff Homogenization
open Algsuperdiff.Section3.Provider.Stream Homogenization.IndependentSums MeasureTheory Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

private theorem blocksetup_cube_compact {d : ℕ} (z : Vec d) (j : ℤ) :
    IsCompact (closure (openCube z ((3 : ℝ) ^ j))) := by
  rw [Classical.closure_openCube_eq_supClosedBall z (by positivity)]
  exact isCompact_closedBall _ _

private theorem blocksetup_cube_bdd {d : ℕ} (z : Vec d) (j : ℤ)
    {f : Vec d → ℝ} (hf : Continuous f) :
    BddAbove (Set.range fun x : openCube z ((3 : ℝ) ^ j) => f x.1) :=
  ((blocksetup_cube_compact z j).image hf).bddAbove.mono
    (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, subset_closure x.2, rfl⟩)

private theorem blocksetup_cube_essSup {d : ℕ} (z : Vec d) (j : ℤ)
    {f : Vec d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    eLpNorm f ∞ (volume.restrict (openCube z ((3 : ℝ) ^ j))) =
      ENNReal.ofReal (⨆ x : openCube z ((3 : ℝ) ^ j), f x.1) := by
  let Q := openCube z ((3 : ℝ) ^ j)
  have ho : IsOpen Q := by
    rw [show Q = openCube z ((3 : ℝ) ^ j) from rfl,
      Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.isOpen_ball
  have hb := blocksetup_cube_bdd z j hf
  let : Nonempty Q := ⟨⟨z, by
    change z ∈ openCube z ((3 : ℝ) ^ j)
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.mem_ball_self (by positivity)⟩⟩
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_enorm]
  refine le_antisymm (essSup_le_of_ae_le _ ?_) ?_
  · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [Real.enorm_eq_ofReal (hn x)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hb ⟨x, hx⟩)
  · let S := essSup (fun x => ‖f x‖ₑ) (volume.restrict Q)
    by_cases hS : S = ⊤
    · change _ ≤ S
      rw [hS]
      exact le_top
    · refine (ENNReal.ofReal_le_ofReal (ciSup_le fun x => ?_)).trans_eq (ENNReal.ofReal_toReal hS)
      by_contra! hlt
      let V := {y | S.toReal < f y} ∩ Q
      have hV : IsOpen V := (isOpen_lt continuous_const hf).inter ho
      have hVQ : V ⊆ Q := Set.inter_subset_right
      have hVpos := hV.measure_pos volume ⟨x.1, hlt, x.2⟩
      have hVe : ∀ᵐ y ∂volume.restrict Q, y ∉ V := by
        filter_upwards [ENNReal.ae_le_essSup (fun y => ‖f y‖ₑ)] with y hy hyV
        rw [Real.enorm_eq_ofReal (hn y)] at hy
        exact hyV.1.not_ge (by
          simpa only [ENNReal.toReal_ofReal (hn y)] using
            ENNReal.toReal_mono hS hy)
      have hzero : (volume.restrict Q) V = 0 := by
        simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hVe
      rw [Measure.restrict_apply hV.measurableSet, Set.inter_eq_left.mpr hVQ] at hzero
      exact hVpos.ne' hzero

private theorem blocksetup_shell_band_measurable {d : ℕ} (n b : ℤ) :
    Measurable (fun ω : ShellSequence d => ShellField.sum (Finset.Ioc n b) ω) := by
  refine Shell.measurable_shellField_iff_eval.2 fun x => ?_
  change Measurable (fun ω : ShellSequence d => ∑ i ∈ Finset.Ioc n b, ω i x)
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  exact Finset.measurable_sum _ fun i _ =>
    (ShellField.measurable_eval x).comp (measurable_pi_apply i)

private theorem blocksetup_shell_band_apply {d : ℕ} (n b : ℤ) (ω : ShellSequence d) :
    (ShellField.sum (Finset.Ioc n b) ω : Vec d → Mat d) = finiteShellIncrement ω n b := by
  funext x
  rw [finiteShellIncrement_eq_sum]
  rfl

private theorem blocksetup_shell_gauge_eq {d : ℕ} (m j : ℤ)
    (z : Vec d) (σ : ℝ) (S : ShellField d) :
    forcingHolderGauge m σ (openCube z ((3 : ℝ) ^ j)) S =
      ENNReal.ofReal (σ⁻¹ *
        ((3 : ℝ) ^ m * (⨆ x : openCube z ((3 : ℝ) ^ j),
            ShellField.matrixDerivativeNorm (S.deriv x.1)) +
         (3 : ℝ) ^ (2 * m) * (⨆ x : openCube z ((3 : ℝ) ^ j),
            ShellField.matrixSecondDerivativeNorm (S.secondDeriv x.1)))) := by
  let Q := openCube z ((3 : ℝ) ^ j)
  let D := fun x => ShellField.matrixDerivativeNorm (S.deriv x)
  let E := fun x => ShellField.matrixSecondDerivativeNorm (S.secondDeriv x)
  have hD : fderiv ℝ (S : Vec d → Mat d) = S.deriv :=
    funext fun x => (S.hasFDerivAt x).fderiv
  have hE : fderiv ℝ (S.deriv : Vec d → ShellField.MatrixDerivative d) = S.secondDeriv :=
    funext fun x => (S.deriv_hasFDerivAt x).fderiv
  unfold forcingHolderGauge
  rw [hD]
  erw [hE]
  change ENNReal.ofReal σ⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ m) * eLpNorm D ∞ (volume.restrict Q) +
     ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * eLpNorm E ∞ (volume.restrict Q)) = _
  have hDe : eLpNorm D ∞ (volume.restrict Q) = ENNReal.ofReal (⨆ x : Q, D x.1) :=
    blocksetup_cube_essSup z j (ShellField.matrixDerivativeNorm_continuous.comp S.deriv.continuous)
      (fun x => ShellField.matrixDerivativeNorm_nonneg (S.deriv x))
  have hEe : eLpNorm E ∞ (volume.restrict Q) = ENNReal.ofReal (⨆ x : Q, E x.1) :=
    blocksetup_cube_essSup z j
      (ShellField.matrixSecondDerivativeNorm_continuous.comp S.secondDeriv.continuous)
      (fun x => ShellField.matrixSecondDerivativeNorm_nonneg (S.secondDeriv x))
  rw [hDe, hEe]
  have hD0 : 0 ≤ ⨆ x : Q, D x.1 :=
    Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _
  have hE0 : 0 ≤ ⨆ x : Q, E x.1 :=
    Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _
  have h3m : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
  have h32m : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * m) := by positivity
  change ENNReal.ofReal σ⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ m) * ENNReal.ofReal (⨆ x : Q, D x.1) +
     ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * ENNReal.ofReal (⨆ x : Q, E x.1)) =
    ENNReal.ofReal (σ⁻¹ * ((3 : ℝ) ^ m * (⨆ x : Q, D x.1) +
     (3 : ℝ) ^ (2 * m) * (⨆ x : Q, E x.1)))
  rw [ENNReal.ofReal_mul' (add_nonneg (mul_nonneg h3m hD0) (mul_nonneg h32m hE0)),
    ENNReal.ofReal_add (mul_nonneg h3m hD0) (mul_nonneg h32m hE0),
    ENNReal.ofReal_mul h3m, ENNReal.ofReal_mul h32m]

private theorem blocksetup_shell_gauge_measurable {d : ℕ} (m j n b : ℤ)
    (z : Vec d) (σ : ℝ) :
    Measurable (fun ω : ShellSequence d =>
      forcingHolderGauge m σ (openCube z ((3 : ℝ) ^ j)) (finiteShellIncrement ω n b)) := by
  let Q := openCube z ((3 : ℝ) ^ j)
  let : Nonempty Q := ⟨⟨z, by
    change z ∈ openCube z ((3 : ℝ) ^ j)
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.mem_ball_self (by positivity)⟩⟩
  let S (ω : ShellSequence d) := ShellField.sum (Finset.Ioc n b) ω
  have he (ω : ShellSequence d) : (S ω : Vec d → Mat d) = finiteShellIncrement ω n b :=
    blocksetup_shell_band_apply n b ω
  let D (ω : ShellSequence d) := fun x => ShellField.matrixDerivativeNorm ((S ω).deriv x)
  let E (ω : ShellSequence d) := fun x => ShellField.matrixSecondDerivativeNorm ((S ω).secondDeriv x)
  have hDc (ω : ShellSequence d) : Continuous (D ω) :=
    ShellField.matrixDerivativeNorm_continuous.comp (S ω).deriv.continuous
  have hEc (ω : ShellSequence d) : Continuous (E ω) :=
    ShellField.matrixSecondDerivativeNorm_continuous.comp (S ω).secondDeriv.continuous
  have hDm : Measurable (fun ω => ⨆ x : Q, D ω x.1) :=
    Blocks.measurable_ciSup_of_continuous (fun ω => (hDc ω).comp continuous_subtype_val)
      (fun ω => blocksetup_cube_bdd z j (hDc ω))
      (fun x => (ShellField.matrixDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_deriv x.1)).measurable.comp
          (blocksetup_shell_band_measurable n b))
  have hEm : Measurable (fun ω => ⨆ x : Q, E ω x.1) :=
    Blocks.measurable_ciSup_of_continuous (fun ω => (hEc ω).comp continuous_subtype_val)
      (fun ω => blocksetup_cube_bdd z j (hEc ω))
      (fun x => (ShellField.matrixSecondDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_secondDeriv x.1)).measurable.comp
          (blocksetup_shell_band_measurable n b))
  have hformula (ω : ShellSequence d) :
      forcingHolderGauge m σ Q (finiteShellIncrement ω n b) =
        ENNReal.ofReal (σ⁻¹ * ((3 : ℝ) ^ m * (⨆ x : Q, D ω x.1) +
           (3 : ℝ) ^ (2 * m) * (⨆ x : Q, E ω x.1))) := by
    rw [← he ω]
    exact blocksetup_shell_gauge_eq m j z σ (S ω)
  change Measurable (fun ω => forcingHolderGauge m σ Q (finiteShellIncrement ω n b))
  simp_rw [hformula]
  exact (measurable_const.mul
    ((measurable_const.mul hDm).add (measurable_const.mul hEm))).ennreal_ofReal

private theorem blocksetup_gauge_eq_normalizedSize {d : ℕ}
    (j : ℤ) (z : Vec d) {σ : ℝ} (hσ : 0 < σ) (ω : ShellSequence d) (n b : ℤ) :
    forcingHolderGauge j σ (openCube z ((3 : ℝ) ^ j)) (finiteShellIncrement ω n b) =
      ENNReal.ofReal (Blocks.blockDerivativeSize j z
        (fun x => σ⁻¹ • finiteShellIncrement ω n b x)) := by
  let S := ShellField.sum (Finset.Ioc n b) ω
  let T := ShellField.scale σ⁻¹ S
  let Q := openCube z ((3 : ℝ) ^ j)
  have he : (S : Vec d → Mat d) = finiteShellIncrement ω n b :=
    blocksetup_shell_band_apply n b ω
  have ht : (fun x => σ⁻¹ • finiteShellIncrement ω n b x) = (T : Vec d → Mat d) := by
    funext x
    rw [← he]
    exact (ShellField.scale_apply _ _ _).symm
  have hD : fderiv ℝ (T : Vec d → Mat d) = T.deriv :=
    funext fun x => (T.hasFDerivAt x).fderiv
  have hE : fderiv ℝ (T.deriv : Vec d → ShellField.MatrixDerivative d) = T.secondDeriv :=
    funext fun x => (T.deriv_hasFDerivAt x).fderiv
  rw [ht, ← he, blocksetup_shell_gauge_eq j j z σ S, Blocks.blockDerivativeSize, hD]
  erw [hE]
  change ENNReal.ofReal (σ⁻¹ *
      ((3 : ℝ) ^ j * (⨆ x : Q, ShellField.matrixDerivativeNorm (S.deriv x.1)) +
       (3 : ℝ) ^ (2 * j) * (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (S.secondDeriv x.1)))) =
    ENNReal.ofReal ((3 : ℝ) ^ j * (⨆ x : Q, ShellField.matrixDerivativeNorm (T.deriv x.1)) +
      (3 : ℝ) ^ (2 * j) * (⨆ x : Q, ShellField.matrixSecondDerivativeNorm (T.secondDeriv x.1)))
  have hσ0 := inv_nonneg.mpr hσ.le
  simp only [T, ShellField.scale_deriv, ShellField.scale_secondDeriv,
    matrixDerivativeNorm_smul_of_nonneg hσ0, matrixSecondDerivativeNorm_smul_of_nonneg hσ0,
    ← Real.mul_iSup_of_nonneg hσ0]
  congr 1
  ring

private theorem blocksetup_value_scale {d : ℕ} (Q : Set (Vec d)) {c : ℝ}
    (hc : 0 ≤ c) (f : Vec d → Mat d) :
    Blocks.skewSupNorm Q (fun x => c • f x) = c * Blocks.skewSupNorm Q f := by
  unfold Blocks.skewSupNorm
  simp only [matrixOperatorNorm_smul_real, abs_of_nonneg hc, Real.mul_iSup_of_nonneg hc]

private theorem blocksetup_shell_gauge_le {d : ℕ} (m j : ℤ) (hm : m ≤ j)
    (z : Vec d) (σ : ℝ) (F : Vec d → Mat d) :
    forcingHolderGauge m σ (openCube z ((3 : ℝ) ^ j)) F ≤
      forcingHolderGauge j σ (openCube z ((3 : ℝ) ^ j)) F := by
  unfold forcingHolderGauge
  have h₁ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm
  have h₂ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
    (show 2 * m ≤ 2 * j by omega)
  exact mul_le_mul_right (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) _)) _

/-- The shell band bounds in sections/05-contraction.tex:68–72, including
measurability and finiteness of both moments. -/
theorem contractionShellsStmt_cond : contractionShellsStmt := by
  intro d cstar _hd hcstar
  dsimp only
  intro Creg hreg K1 cH _henergy
  obtain ⟨_, _, _, _, _, hR, _⟩ := hreg
  obtain ⟨gD, CD, hgD, _, hCD, hD⟩ := Blocks.normalized_upperBlock_derivative_tail d cstar hcstar
  obtain ⟨gV, CV, hgV, _, hCV, hV⟩ := Blocks.normalized_upperBlock_value_moment d cstar hcstar
  obtain ⟨t, ht, htg, ht32, htreg, ht8⟩ :=
    exists_contractionRegime_threshold hR (lt_min hgD hgV)
  refine ⟨t, ht, ht32, htreg, ht8, ?_⟩
  intro p hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let A := gammaMomentConst 2 * Real.sqrt p * CD
  have hA : 0 < A :=
    mul_pos (mul_pos (gammaMomentConst_pos (by norm_num)) (Real.sqrt_pos.2 hp0)) hCD
  let C := max (27 * A) (CV * Real.sqrt p)
  refine ⟨C, (mul_pos (by norm_num) hA).trans_le (le_max_left _ _), ?_⟩
  intro gamma c1 hgamma hγ P hP ν m h0 _hblock a b ha hab hbh hh z j hm hj
  let U := openCube z ((3 : ℝ) ^ j)
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let k := fun ω : ShellSequence d => finiteShellIncrement ω (m + a) (m + b)
  let X := fun ω => Blocks.blockDerivativeSize j z (Blocks.normalizedUpperBlock P hP ν m b a ω)
  let H := fun ω => forcingHolderGauge m σ U (k ω)
  let S := fun ω => Blocks.skewSupNorm U (k ω)
  let q := ENNReal.ofReal p
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hq0 : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hγ0 : 0 < gamma := hγ.1
  have hb : (b : ℝ) ≤ gamma⁻¹ := (Int.cast_le.mpr hbh).trans hh
  have hDtail := hD gamma hγ.1 (hgamma.trans (htg.trans (min_le_left _ _))) P hP ν
    m a b j ha hab hb (by omega) z
  have hVbound := hV gamma hγ.1 (hgamma.trans (htg.trans (min_le_right _ _))) P hP ν
    m a b j ha hab hb hj z p hp
  have hH : Measurable H := blocksetup_shell_gauge_measurable m j (m + a) (m + b) z σ
  have hX0 (ω) : 0 ≤ X ω := by
    unfold X Blocks.blockDerivativeSize
    exact add_nonneg
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _))
      (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => ShellField.matrixSecondDerivativeNorm_nonneg _))
  have hXeq (ω) : forcingHolderGauge j σ U (k ω) = ENNReal.ofReal (X ω) :=
    blocksetup_gauge_eq_normalizedSize j z hσ ω (m + a) (m + b)
  have hXm : Measurable X := by
    have h := (blocksetup_shell_gauge_measurable j j (m + a) (m + b) z σ).ennreal_toReal
    change Measurable (fun ω => (forcingHolderGauge j σ U (k ω)).toReal) at h
    simpa only [hXeq, ENNReal.toReal_ofReal (hX0 _)] using h
  have hmD := Blocks.eLpNorm_le_of_gammaTwo hXm hX0
    (by positivity : 0 < CD * Real.sqrt gamma * (3 : ℝ) ^ (j - m - a)) hp hDtail
  have hscale : (3 : ℝ) ^ (j - m - a) ≤ 27 * (3 : ℝ) ^ (-a) := by
    calc
      _ ≤ (3 : ℝ) ^ (3 - a) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; norm_num
  have hDconst : gammaMomentConst 2 * Real.sqrt p *
      (CD * Real.sqrt gamma * (3 : ℝ) ^ (j - m - a)) ≤ C * Real.sqrt gamma * (3 : ℝ) ^ (-a) := by
    calc
      _ = A * Real.sqrt gamma * (3 : ℝ) ^ (j - m - a) := by dsimp [A]; ring
      _ ≤ A * Real.sqrt gamma * (27 * (3 : ℝ) ^ (-a)) :=
        mul_le_mul_of_nonneg_left hscale (mul_nonneg hA.le (Real.sqrt_nonneg _))
      _ = (27 * A) * Real.sqrt gamma * (3 : ℝ) ^ (-a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (by positivity)
  have hHnorm : eLpNorm H q P.toMeasure ≤ eLpNorm X q P.toMeasure := by
    apply eLpNorm_mono_enorm hH.aestronglyMeasurable
    intro ω
    change H ω ≤ ‖X ω‖ₑ
    rw [Real.enorm_eq_ofReal (hX0 ω), ← hXeq]
    exact blocksetup_shell_gauge_le m j hm z σ (k ω)
  have hVnorm : eLpNorm (fun ω => Blocks.skewSupNorm U
      (Blocks.normalizedUpperBlock P hP ν m b a ω)) q P.toMeasure =
      ENNReal.ofReal σ⁻¹ * eLpNorm S q P.toMeasure := by
    have he (ω) : Blocks.skewSupNorm U (Blocks.normalizedUpperBlock P hP ν m b a ω) =
        σ⁻¹ • S ω := blocksetup_value_scale U (inv_nonneg.mpr hσ.le) (k ω)
    simp_rw [he]
    change eLpNorm (σ⁻¹ • S) q P.toMeasure = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hσ.le)]
  rw [hVnorm] at hVbound
  have hSfinite : eLpNorm S q P.toMeasure < ⊤ := by
    by_contra! htop
    have H := hVbound.trans_lt ENNReal.ofReal_lt_top
    rw [top_unique htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hσ))] at H
    exact (lt_irrefl _ H)
  have hCval : CV * Real.sqrt (p * gamma * ((b : ℝ) - (a : ℝ))) ≤
      C * Real.sqrt (gamma * ((b - a : ℤ) : ℝ)) := by
    rw [mul_assoc, Real.sqrt_mul hp0.le, Int.cast_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hSmem : MemLp S q P.toMeasure := hSfinite
  have hn := hHnorm.trans (hmD.trans (ENNReal.ofReal_le_ofReal hDconst))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
    show q.toReal = p from ENNReal.toReal_ofReal hp0.le, one_div] at hn
  exact And.intro hH.aemeasurable
    (And.intro hn (And.intro hSmem (hVbound.trans (ENNReal.ofReal_le_ofReal hCval))))

end SpontaneousStochasticity.Blocksetup
