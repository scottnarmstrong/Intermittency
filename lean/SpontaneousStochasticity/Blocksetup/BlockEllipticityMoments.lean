module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import SpontaneousStochasticity.Blocksetup.InverseEllipticity
import SpontaneousStochasticity.Blocks.CenterTails
import SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.Composite.BlockReflection
import SpontaneousStochasticity.Ergodic.ShellStationarity
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Inverse ellipticity moments for the signed block fields -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open Interfaces.Blocksetup Interfaces.Fixed
open scoped ENNReal

private theorem blocksetup_inverse_translate {d : ℕ} (ν : {v : ℝ // 0 < v})
    (ℓ b : ℤ) (omitted flip : Finset ℤ) (σ : ℝ) (adjoint : Bool) (z : Vec d)
    (ω : ShellSequence d) :
    blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z (Blocks.retainedShellSum b omitted flip ω)
      (Blocks.retainedShellSum_skew b omitted flip ω) adjoint) =
    blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν 0
      (Blocks.retainedShellSum b omitted flip (ShellField.translateSequence z ω))
      (Blocks.retainedShellSum_skew b omitted flip (ShellField.translateSequence z ω)) false) := by
  rw [block_inverse_ellipticity_orient ν z _ _ ℓ σ adjoint]
  apply congrArg (fun h => σ * h⁻¹)
  apply lambdaSq_eq_ofAEEq
  intro Q
  apply Filter.Eventually.of_forall
  intro x
  rw [block_centeredCoeff_apply, block_centeredCoeff_apply, add_zero, Blocks.retainedShellSum_translate]

private theorem blocksetup_band_agrees {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (ω : OmegaReg d γ)
    (m a h : ℤ) (ha : 0 ≤ a) (hah : a ≤ h) (x : Vec d) :
    Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + a)) ∅ ω.1 x =
      Blocks.retainedShellSum m ∅ ∅ ω.1 x + shellIncrement ω.1 (m + a) (m + h) x := by
  have he := Blocks.neutralBlockCoefficient_eq_retained hγ 0 m h a ha hah ω x
  rw [Blocks.neutralBlockCoefficient, coefficientCutoff_apply, zero_smul, zero_add, zero_add,
    ← Blocks.retainedShellSum_eq_abk_cutoff hγ ω m x, ← shellIncrement_apply] at he
  exact he.symm

private theorem blocksetup_osc_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m a b ℓ : ℤ) {D p : ℝ}
    (hD : 0 < D) (hγ1 : γ ≤ 1)
    (hℓ : ℓ ≤ m + a + 3) (hp : 1 ≤ p)
    (htail : IsBigOWith P.toMeasure (gammaSigma 2)
      (fun ω => Blocks.blockDerivativeSize ℓ 0 (Blocks.normalizedUpperBlock P hP ν m b a ω))
      (D * Real.sqrt γ * (3 : ℝ) ^ (ℓ - m - a))) :
    let σ := effectiveDiffusivity P hP m ν
    let H := fun ω => σ.1⁻¹ * cubeOscGauge (originCube d ℓ) (shellIncrement ω (m + a) (m + b))
    eLpNorm H (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal (gammaMomentConst 2 * Real.sqrt p * (27 * D)) := by
  intro σ H
  let Q := originCube d ℓ
  have hz : cubeBasePoint Q = 0 := by
    funext i
    simp [Q, cubeBasePoint, originCube]
  have hH : Measurable H := measurable_const.mul
    ((measurable_cubeOscGauge Q).comp (measurable_shellIncrement (m + a) (m + b)))
  have hH0 (ω) : 0 ≤ H ω :=
    mul_nonneg (inv_nonneg.mpr σ.2.le) (cubeOscGauge_nonneg Q _)
  have hle (ω : ShellSequence d) : H ω ≤ Blocks.blockDerivativeSize ℓ 0
      (Blocks.normalizedUpperBlock P hP ν m b a ω) := by
    have H := Composite.composite_block_oscGauge_le Q (shellIncrement ω (m + a) (m + b)) σ
    rw [hz] at H
    exact H.trans_eq (by
      congr 1
      funext x
      rw [Blocks.normalizedUpperBlock, ShellField.scale_apply, shellIncrement_apply])
  have hscale : D * Real.sqrt γ * (3 : ℝ) ^ (ℓ - m - a) ≤ 27 * D := by
    have hpow : (3 : ℝ) ^ (ℓ - m - a) ≤ 27 := by
      have hh := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
        (show ℓ - m - a ≤ 3 by omega)
      norm_num at hh
      exact hh
    have hsqrt : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
    calc
      _ ≤ D * 1 * 27 := mul_le_mul
        (mul_le_mul_of_nonneg_left hsqrt hD.le) hpow (by positivity) (by positivity)
      _ = _ := by ring
  exact Blocks.eLpNorm_le_of_gammaTwo hH hH0 (by positivity) hp ((htail.of_le hle).mono_scale hscale)

private theorem blocksetup_half_holderTriple {p : ℝ} (hp : 0 < p) :
    (ENNReal.ofReal (2 * p)).HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
  apply Real.HolderTriple.ennrealOfReal
  exact ⟨by field_simp [hp.ne']; norm_num, by positivity, by positivity⟩

private theorem blocksetup_inverse_product_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p C M D : ℝ} (hp : 1 ≤ p) (hC : 0 < C) (hM : 0 < M) (hD : 0 < D)
    {L H : Ω → ℝ}
    (hL : eLpNorm L (ENNReal.ofReal (4 * p)) μ ≤ ENNReal.ofReal M)
    (hH : eLpNorm H (ENNReal.ofReal (4 * p)) μ ≤ ENNReal.ofReal D) :
    eLpNorm (fun ω => 6 * (1 + C * H ω * L ω) * L ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (6 * (1 + C * D * M) * M) := by
  let q := ENNReal.ofReal (2 * p)
  let r := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq1 : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hp])
  let : (ENNReal.ofReal (4 * p)).HolderTriple (ENNReal.ofReal (4 * p)) q := by
    simpa only [show (2 : ℝ) * (2 * p) = 4 * p by ring] using
      blocksetup_half_holderTriple (p := 2 * p) (by positivity)
  have hHL : eLpNorm (H • L) q μ ≤ ENNReal.ofReal (D * M) := by
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := H) (f := L)
      (p := ENNReal.ofReal (4 * p)) (q := ENNReal.ofReal (4 * p))
      (zero_lt_one.trans_le hq1)).trans ?_
    rw [ENNReal.ofReal_mul hD.le]
    exact mul_le_mul' hH hL
  have hCnorm : eLpNorm (C • (H • L)) q μ ≤ ENNReal.ofReal (C * D * M) := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC.le, mul_assoc, ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_right hHL _
  have hone : eLpNorm (fun _ : Ω => (1 : ℝ)) q μ = 1 := by
    rw [eLpNorm_const 1 (zero_lt_one.trans_le hq1).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one]
    simp
  have hS : eLpNorm ((fun _ : Ω => (1 : ℝ)) + C • (H • L)) q μ ≤
      ENNReal.ofReal (1 + C * D * M) := by
    refine (eLpNorm_add_le hq1).trans ?_
    rw [hone, ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity), ENNReal.ofReal_one]
    exact add_le_add_right hCnorm _
  have hLq : eLpNorm L q μ ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith only [hp0]))).trans hL
  let : q.HolderTriple q r := blocksetup_half_holderTriple hp0
  have hr0 : 0 < r := ENNReal.ofReal_pos.mpr hp0
  have h :=
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := (fun _ : Ω => (1 : ℝ)) + C • (H • L))
      (f := L) hr0).trans (mul_le_mul' hS hLq)
  have he : (fun ω => 6 * (1 + C * H ω * L ω) * L ω) =
      (6 : ℝ) • ((((fun _ : Ω => (1 : ℝ)) + C • (H • L))) • L) := by
    funext ω
    change _ = 6 * ((1 + C * (H ω * L ω)) * L ω)
    ring
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 6), mul_assoc,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + C * D * M)]
  exact mul_le_mul_right h _

private theorem blocksetup_retained_band_bound {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m ℓ a h : ℤ) {M D p : ℝ},
    1 ≤ p → 0 < γ → 0 ≤ a → a ≤ h → 0 < M → 0 < D →
    let σ := effectiveDiffusivity P hP m ν
    let F := fun ω => blockCenteredCoeffFamily ν 0 (Blocks.retainedShellSum m ∅ ∅ ω)
      (Blocks.retainedShellSum_skew m ∅ ∅ ω) false
    let G := fun ω => blockCenteredCoeffFamily ν 0
      (Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + a)) ∅ ω)
      (Blocks.retainedShellSum_skew (m + h) (Finset.Ioc m (m + a)) ∅ ω) false
    let L := fun ω => blockInverseEllipticity ℓ σ (F ω)
    let L' := fun ω => blockInverseEllipticity ℓ σ (G ω)
    let H := fun ω => σ.1⁻¹ * cubeOscGauge (originCube d ℓ) (shellIncrement ω (m + a) (m + h))
    eLpNorm L (ENNReal.ofReal (4 * p)) P.toMeasure ≤ ENNReal.ofReal M →
    eLpNorm H (ENNReal.ofReal (4 * p)) P.toMeasure ≤ ENNReal.ofReal D →
    eLpNorm L' (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (6 * (1 + C * D * M) * M) := by
  obtain ⟨C, hC, hsens⟩ := exists_block_inverse_ellipticity_bound hd
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP ν m ℓ a h M D p hp hγ ha hah hM hD σ F G L L' H hL hH
  let Q := originCube d ℓ
  have hm : Measurable L' :=
    block_inverse_ellipticity_measurable ν 0 ℓ (m + h) (Finset.Ioc m (m + a)) ∅ σ false
  have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
    (Model.omegaReg_measure_eq_one P hP)
  refine (eLpNorm_mono_ae_real hm.aestronglyMeasurable ?_).trans
    (blocksetup_inverse_product_norm hp hC hM hD hL hH)
  filter_upwards [hreg] with ω hω
  let A : CoeffField d := fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
  let f := shellIncrement ω (m + a) (m + h)
  have hF : ((F ω).coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] A := by
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [F]
    rw [block_centeredCoeff_apply, add_zero]
  have hG : ((G ω).coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)]
      (fun x => A x + f x) := by
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [G, A, f]
    rw [block_centeredCoeff_apply, add_zero, blocksetup_band_agrees hγ ⟨ω, hω⟩ m a h ha hah]
    exact (add_assoc _ _ _).symm
  have hn : 0 ≤ L' ω := mul_nonneg σ.2.le (inv_nonneg.mpr
    (lambdaSq_nonneg Q (G ω) (s := 1 / 4) (q := .finite 2) (by norm_num)
      (by norm_num [MultiscaleExponent.IsAdmissible])))
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (hsens ℓ σ (F ω) (G ω) A f hF hG).1

/-- All three field and scale ranges in sections/05-contraction.tex:74–78.
Conditional on `p.fixed.cutoff`(i). -/
theorem blockHolderEllipticityStmt_cond (h_fixed : fixedCutoffIStmt) :
    blockHolderEllipticityStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨by omega⟩
  dsimp only
  intro Creg hreg K1 cH _henergy
  obtain ⟨_, _, _, _, _, hR, _⟩ := hreg
  obtain ⟨gB, hgB, _, hB⟩ := block_cutoff_inverse_ellipticity_moments_cond h_fixed d cstar hcstar
  obtain ⟨gD, CD, hgD, _, hCD, hD⟩ := Blocks.normalized_upperBlock_derivative_tail d cstar hcstar
  obtain ⟨C, _hC, hS⟩ := blocksetup_retained_band_bound hd
  obtain ⟨t, ht, htg, ht32, htreg, ht8⟩ :=
    exists_contractionRegime_threshold hR (lt_min hgB hgD)
  refine ⟨t, ht, ht32, htreg, ht8, ?_⟩
  intro p hp
  have h4p : 1 ≤ 4 * p := by linarith only [hp]
  obtain ⟨M, hM, hMbound⟩ := hB (4 * p) h4p
  obtain ⟨M₀, hM₀, hM₀bound⟩ := hB p hp
  let D := gammaMomentConst 2 * Real.sqrt (4 * p) * (27 * CD)
  have hDpos : 0 < D := by
    have hg := gammaMomentConst_pos (by norm_num : (0 : ℝ) < 2)
    dsimp only [D]
    positivity
  let K := max M₀ (6 * (1 + C * D * M) * M)
  refine ⟨K, hM₀.trans_le (le_max_left _ _), ?_⟩
  intro γ hγt hγ P hP ν m c1 h0 hblock z ℓ hm b omitted flip hcase adjoint
  let h := Blocks.blockWidth c1 γ
  let σ := effectiveDiffusivity P hP m ν
  let L := fun ω => blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν z
    (Blocks.retainedShellSum b omitted flip ω) (Blocks.retainedShellSum_skew _ _ _ ω) adjoint)
  change MemLp L (ENNReal.ofReal p) P.toMeasure ∧
    eLpNorm L (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal K
  have hγB : γ ≤ gB := hγt.trans (htg.trans (min_le_left _ _))
  have hγD : γ ≤ gD := hγt.trans (htg.trans (min_le_right _ _))
  have hγ1 : γ ≤ 1 := hγt.trans (ht32.trans (by norm_num))
  obtain ⟨_, _, hc1, hh, hh0, hhquarter⟩ := hblock
  have hK0 : 1 ≤ contractionBlockK K1 Creg cH :=
    hR.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc1' : c1 ≤ 1 := hc1.trans (inv_le_one_of_one_le₀ hK0)
  have hhγ : (h : ℝ) ≤ γ⁻¹ := (Blocks.blockWidth_scale_bounds hγ.1 hγ1 hc1' h0 hh0).1
  have hband (a : ℤ) (ha : 0 ≤ a) (hah : a < h) (hℓ : ℓ ≤ m + a + 3) :
      eLpNorm (fun ω => blockInverseEllipticity ℓ σ
          (blockCenteredCoeffFamily ν 0 (Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + a)) ∅ ω)
            (Blocks.retainedShellSum_skew _ _ _ ω) false)) (ENNReal.ofReal p) P.toMeasure ≤
        ENNReal.ofReal K := by
    have htail := hD γ hγ.1 hγD P hP ν m a h ℓ ha hah hhγ hℓ 0
    have hH := blocksetup_osc_moment hP ν m a h ℓ hCD hγ1 hℓ h4p htail
    have hb := hS hP ν m ℓ a h hp hγ.1 ha hah.le hM hDpos (hMbound γ hγ.1 hγB P hP ν m ℓ hm 0 false).2 hH
    exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hplus (hℓ : ℓ ≤ m + 3) : eLpNorm (fun ω => blockInverseEllipticity ℓ σ
      (blockCenteredCoeffFamily ν 0 (Blocks.retainedShellSum (m + h) ∅ ∅ ω)
        (Blocks.retainedShellSum_skew _ _ _ ω) false)) (ENNReal.ofReal p) P.toMeasure ≤
      ENNReal.ofReal K := by
    simpa only [add_zero, Finset.Ioc_self] using hband 0 le_rfl (by omega) (by omega)
  have norm_shift : eLpNorm L (ENNReal.ofReal p) P.toMeasure =
      eLpNorm (fun ω => blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν 0
        (Blocks.retainedShellSum b omitted flip ω) (Blocks.retainedShellSum_skew _ _ _ ω) false))
        (ENNReal.ofReal p) P.toMeasure := by
    let Y := fun ω : ShellSequence d => blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν 0
      (Blocks.retainedShellSum b omitted flip ω) (Blocks.retainedShellSum_skew _ _ _ ω) false)
    have he : L = Y ∘ ShellField.translateSequence z :=
      funext (blocksetup_inverse_translate ν ℓ b omitted flip σ adjoint z)
    rw [he, eLpNorm_comp_measurePreserving
      (block_inverse_ellipticity_measurable ν 0 ℓ b omitted flip σ false).aestronglyMeasurable
      (Ergodic.shellLaw_measurePreserving_translate hP z)]
  have hn : eLpNorm L (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal K := by
    rw [norm_shift]
    rcases hcase with ⟨hb, rfl, rfl⟩ | ⟨hb, hℓ, hc⟩ | ⟨hb, hℓ, rfl, rfl⟩
    · subst b
      exact (hM₀bound γ hγ.1 hγB P hP ν m ℓ hm 0 false).2.trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · subst b
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hband h0 (by omega) (by omega) (by omega)
      · exact hplus hℓ
      · let I := Finset.Ioc m (m + h0)
        let Y := fun ω : ShellSequence d => blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν 0
          (Blocks.retainedShellSum (m + h) ∅ ∅ ω) (Blocks.retainedShellSum_skew _ _ _ ω) false)
        have he : (fun ω => blockInverseEllipticity ℓ σ (blockCenteredCoeffFamily ν 0
            (Blocks.retainedShellSum (m + h) ∅ I ω)
              (Blocks.retainedShellSum_skew _ _ _ ω) false)) = Y ∘ Composite.blockReflect I := by
          funext ω
          dsimp only [Y, Function.comp_apply]
          simp only [Composite.blockReflect_retainedShellSum]
        rw [he, eLpNorm_comp_measurePreserving
          (block_inverse_ellipticity_measurable ν 0 ℓ (m + h) ∅ ∅ σ false).aestronglyMeasurable
          (Composite.blockReflect_measurePreserving hP I)]
        exact hplus hℓ
    · subst b
      exact hband h0 (by omega) (by omega) (by omega)
  exact ⟨hn.trans_lt ENNReal.ofReal_lt_top, hn⟩

end SpontaneousStochasticity.Blocksetup
