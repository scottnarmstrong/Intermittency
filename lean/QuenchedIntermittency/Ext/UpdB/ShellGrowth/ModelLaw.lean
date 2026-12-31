module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Frozen.Defs.IsShellLaw
import AnomalousScaling.Exports.ShellPolish
import QuenchedIntermittency.Ext.UpdB.Rescale.ShellLaw
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLaw
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLower
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelImage
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelSequence
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelTest

/-! # The law of the shell with the prescribed constant `c*`

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`). The energy of (J4) of the law
`bumpLaw d A amp lam₂` is `c |e|²`. If `lam₂ ≤ 1`, then `c ≥ c_lo A²`; if also `amp² lam₂ ≤ 1`, then the
constant `c*` of a model with this law satisfies `c* ≤ c_hi A²`. Here `c_lo` and `c_hi` depend only on `d`. As
the energy is proportional to `A²` for fixed `amp` and `lam₂`, every small `c*` is attained at one amplitude
`A`, and `A ≥ (c*/c_hi)^{1/2}` is known before `amp` is chosen. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 AnomalousScaling
open scoped NNReal ENNReal ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

private theorem regLaw_eq {P : ProbabilityMeasure (ℤ → ShellField d)} {A amp : ℝ} {lam₂ : ℝ≥0}
    (hP : zeroShellLaw P = bumpLaw d A amp lam₂) :
    (zeroShellRegLaw P).toMeasure = (bumpLaw d A amp lam₂).toMeasure.map forgetShell := by
  rw [zeroShellRegLaw_toMeasure_eq_map_forgetShell, hP]

private theorem regStationary {P : ProbabilityMeasure (ℤ → ShellField d)} {A amp : ℝ} {lam₂ : ℝ≥0}
    (hP : zeroShellLaw P = bumpLaw d A amp lam₂) : RegStationary P :=
  zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P fun z ↦ by
    rw [hP]
    exact map_translate_shellLaw A amp lam₂ z

private theorem memLp_forcing {P : ProbabilityMeasure (ℤ → ShellField d)} {A amp : ℝ} {lam₂ : ℝ≥0}
    (hP : zeroShellLaw P = bumpLaw d A amp lam₂) (hA : 0 ≤ A) (hamp : 0 ≤ amp) (e : Vec d) :
    MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure :=
  memLp_originForcing_of_bounded (by
    rw [hP]
    exact ae_abs_bumpLaw_le hA hamp lam₂) e

private theorem vecNormSq_eq_one {e : Vec d} (he : Book.Ch02.vecNorm e = 1) : vecNormSq e = 1 := by
  rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he, one_pow]

private theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

variable [NeZero d]

private theorem vecNorm_single_zero : Book.Ch02.vecNorm (Pi.single 0 1 : Vec d) = 1 := by
  simp [Book.Ch02.vecNorm]

/-- The energy of (J4) in the first coordinate direction. -/
private noncomputable def energy (P : ProbabilityMeasure (ℤ → ShellField d)) {A amp : ℝ}
    {lam₂ : ℝ≥0} (hP : zeroShellLaw P = bumpLaw d A amp lam₂) (hA : 0 ≤ A) (hamp : 0 ≤ amp) : ℝ :=
  ‖zeroShellPotentialCorrector P (regStationary hP) (Pi.single 0 1)
    (memLp_forcing hP hA hamp _)‖ ^ 2

/-- The lower bound for the energy, uniform in `amp` and `lam₂ ≤ 1`. -/
private theorem exists_energy_lower (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ (P : ProbabilityMeasure (ℤ → ShellField d)) (A amp : ℝ) (lam₂ : ℝ≥0)
      (hP : zeroShellLaw P = bumpLaw d A amp lam₂) (hA : 0 ≤ A) (hamp : 0 ≤ amp), lam₂ ≤ 1 →
        c * A ^ 2 ≤ energy P hP hA hamp := by
  obtain ⟨ζ, v, hζ, hzero, -, hv, hlow⟩ := exists_shellTest_lower hd
  have hc : HasCompactSupport ζ := HasCompactSupport.intro (isCompact_vecNorm_le (1 / 10))
    fun t ht ↦ hzero t (not_le.1 ht).le
  have hm : 0 ≤ derivMass ζ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨v / (derivMass ζ + 1), by positivity, fun P A amp lam₂ hP hA hamp hlam ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hlow A amp lam₂ hA hamp hlam
  have h3 := integral_shellTest_sq_le (regStationary hP)
    (by rw [hP]; exact ae_abs_bumpLaw_le hA hamp lam₂) hζ hc (by rwa [hP])
    (memLp_forcing hP hA hamp _)
  rw [hP] at h3
  have hE : 0 ≤ energy P hP hA hamp := sq_nonneg _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : v * A ^ 2 ≤ derivMass ζ * energy P hP hA hamp := h2.trans h3
  linarith only [h4, hE]

/-- The model at `γ = 1/4` whose zero shell has the law `bumpLaw d A amp lam₂`, and its `c*`. -/
private theorem exists_model (hd : 2 ≤ d) {A amp : ℝ} {lam₂ : ℝ≥0} (hA0 : 0 < A) (hA : A ≤ Amax d)
    (hamp : 0 ≤ amp) (hlam : 3 ^ d * (lam₂ : ℝ) ≤ Real.exp (-(1 + amp) ^ 2)) (hlam1 : lam₂ ≤ 1) :
    ∃ (M : ABKModel d) (hρ : zeroShellLaw M.P = bumpLaw d A amp lam₂),
      PointRangeDependence M ∧ IsRotationInvariant M ∧
        energy M.P hρ hA0.le hamp = Disorder.cstar M * Real.log 3 := by
  let P := sampleLaw d (1 / 4) A amp lam₂
  have hρ : zeroShellLaw P = bumpLaw d A amp lam₂ := zeroShellLaw_sampleLaw _ _ _ _
  have hJ1 : ShellLawJ1 d P := shellLawJ1_sampleLaw _ hA0.le hamp lam₂
  have hJ2 : ShellLawJ2 d P := shellLawJ2_sampleLaw _ hA0.le hA hamp hlam
  have hpre : ShellLawPrefix d (1 / 4) P :=
    shellLawPrefix_sampleLaw hd (by norm_num) le_rfl A amp lam₂
  let E := energy P hρ hA0.le hamp
  have hE : 0 < E := by
    obtain ⟨c, hc, h⟩ := exists_energy_lower hd
    exact (by positivity : 0 < c * A ^ 2).trans_le (h P A amp lam₂ hρ hA0.le hamp hlam1)
  have hrot (R : Mat d) (hR : IsSignedPermutationMatrix R) :
      (zeroShellRegLaw P).toMeasure.map (rotateReg R hR) = (zeroShellRegLaw P).toMeasure := by
    rw [regLaw_eq hρ, Measure.map_map (measurable_rotateReg R hR) measurable_forgetShell]
    nth_rw 2 [← map_rotate_bumpLaw A amp lam₂ hR]
    rw [Measure.map_map measurable_forgetShell (measurable_rotate R hR)]
    rfl
  have hiso (e : {e : Vec d // Book.Ch02.vecNorm e = 1}) :
      ‖zeroShellPotentialCorrector P
        (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P hJ1.stationary) e.1
        (memLp_originForcing_of_j2_tail P hJ2.gaussian_tail e.1 e.2)‖ ^ 2 =
          E / Real.log 3 * Real.log 3 := by
    rw [div_mul_cancel₀ _ log_three_pos.ne']
    refine (exists_energy_eq (regStationary hρ) hrot (memLp_forcing hρ hA0.le hamp) 0 e.1).trans ?_
    rw [vecNormSq_eq_one e.2, mul_one]
    rfl
  let M : ABKModel d := ⟨1, one_pos, 1 / 4, P, hpre, hJ1, hJ2, shellLawJ3_sampleLaw _ _ _ _,
    ⟨⟨E / Real.log 3, div_pos hE log_three_pos, hiso⟩⟩⟩
  refine ⟨M, hρ, fun U V _ _ hUV ↦ indep_eval_sampleLaw _ A amp lam₂ hUV, fun R hR ↦ ?_, ?_⟩
  · change Measure.map _ (zeroShellLaw P).toMeasure = (zeroShellLaw P).toMeasure
    rw [hρ]
    exact map_conjShell_shellLaw A amp lam₂ hR
  · exact (Disorder.cstar_characterization M).2.1 ⟨Pi.single 0 1, vecNorm_single_zero⟩

/-- The upper bound for `c*`. -/
private theorem cstar_le {M : ABKModel d} {A amp : ℝ} {lam₂ : ℝ≥0}
    (hρ : zeroShellLaw M.P = bumpLaw d A amp lam₂) (hA : 0 ≤ A) (hamp : 0 ≤ amp) (hlam : lam₂ ≤ 1)
    (hamp₂ : amp ^ 2 * lam₂ ≤ 1) :
    Disorder.cstar M ≤ momentConst d / Real.log 3 * A ^ 2 := by
  obtain ⟨hint, hle⟩ := secondMoment_shellLaw_le (d := d) hA hamp hlam hamp₂
  have h1 : Disorder.originFrobeniusMass M =
      ∫ j : ShellField d, ∑ a, ∑ b, j 0 a b ^ 2 ∂(bumpLaw d A amp lam₂).toMeasure := by
    rw [← hρ, zeroShellLaw, ProbabilityMeasure.toMeasure_map]
    have hf : Measurable fun j : ShellField d ↦ ∑ a, ∑ b, j 0 a b ^ 2 :=
      Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
        (measurable_eval_entry 0 a b).pow_const 2
    exact (integral_map measurable_zeroShellMap.aemeasurable hf.aestronglyMeasurable).symm
  have h2 := Disorder.dim_mul_cstar_le_cstarPlus M
  have h3 := Disorder.cstarPlus_characterization M
  have h4 := (Disorder.cstar_characterization M).1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have h5 : Disorder.cstar M ≤ Disorder.cstarPlus M :=
    (le_mul_of_one_le_left h4.le hd1).trans h2
  refine h5.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ log_three_pos, ← h3, h1]
  exact hle

/-- For fixed `amp` and `lam₂` the energy is proportional to `A²`. -/
private theorem energy_amplitude {P P' : ProbabilityMeasure (ℤ → ShellField d)} {A c amp : ℝ}
    {lam₂ : ℝ≥0} (hP : zeroShellLaw P = bumpLaw d A amp lam₂)
    (hP' : zeroShellLaw P' = bumpLaw d (c * A) amp lam₂) (hA : 0 ≤ A) (hc : 0 < c)
    (hamp : 0 ≤ amp) :
    energy P' hP' (mul_nonneg hc.le hA) hamp = c ^ 2 * energy P hP hA hamp := by
  refine energy_scale (regStationary hP) (regStationary hP') hc ?_ _ _
  rw [hP, hP']
  change ((shotNoise d lam₂).map (bumpShell A amp)).map _ = (shotNoise d lam₂).map _
  rw [Measure.map_map (continuous_scale c).measurable (measurable_bumpShell A amp)]
  refine congrArg (fun f ↦ Measure.map f _) (funext fun η ↦ ShellField.ext fun x ↦ ?_)
  funext a b
  exact (mul_assoc _ _ _).symm

omit [NeZero d] in
/-- **The law of the shell.** For `0 < c* ≤ c_max(d)` and every `K₀` there is a law
`bumpLaw d A amp lam₂` with `A amp ≥ K₀` which is a law of the shell with the constant `c*`,
and almost every shell of
which is a bounded Laplacian shell. -/
theorem exists_shellLaw (d : ℕ) (hd : 2 ≤ d) : ∃ cmax : ℝ, 0 < cmax ∧ cmax ≤ 3 / 2 ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ cmax → ∀ K₀ : ℝ,
    ∃ (A amp : ℝ) (lam₂ : ℝ≥0) (M2 : ℝ), 0 < A ∧ K₀ ≤ A * amp ∧ 0 < lam₂ ∧ lam₂ ≤ 1 ∧ 0 < M2 ∧
      IsShellLaw cstar (bumpLaw d A amp lam₂) ∧
        ∀ᵐ j ∂(bumpLaw d A amp lam₂).toMeasure, IsLaplacianShell j M2 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨clo, hclo, hlow⟩ := exists_energy_lower hd
  have hlog := log_three_pos
  have hA₀ := Amax_pos d
  have hS := one_le_shellConst d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  let chi : ℝ := momentConst d / Real.log 3
  have hchi : 0 < chi := by
    have : 0 < momentConst d := by
      unfold momentConst
      positivity
    positivity
  refine ⟨min (3 / 2) (clo * Amax d ^ 2 / Real.log 3), by positivity, min_le_left _ _,
    fun cstar hc hcmax K₀ ↦ ?_⟩
  -- the lower bound of the amplitude, and then `amp` and `lam₂`
  let Al : ℝ := √(cstar / chi)
  have hAl : 0 < Al := Real.sqrt_pos.2 (div_pos hc hchi)
  let amp : ℝ := max K₀ 0 / Al
  have hamp : 0 ≤ amp := div_nonneg (le_max_right _ _) hAl.le
  let lam₂ : ℝ≥0 := ⟨Real.exp (-(1 + amp) ^ 2) / 3 ^ d, by positivity⟩
  have hlam : (3 : ℝ) ^ d * (lam₂ : ℝ) = Real.exp (-(1 + amp) ^ 2) :=
    mul_div_cancel₀ _ (by positivity)
  have hlam0 : 0 < lam₂ := by
    change (0 : ℝ) < Real.exp (-(1 + amp) ^ 2) / 3 ^ d
    positivity
  have hlamle : (lam₂ : ℝ) ≤ Real.exp (-(1 + amp) ^ 2) := by
    rw [← hlam]
    exact le_mul_of_one_le_left lam₂.2 (one_le_pow₀ (by norm_num))
  have hlam1 : lam₂ ≤ 1 := by
    have h : (lam₂ : ℝ) ≤ 1 := hlamle.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)))
    exact_mod_cast h
  have hamp₂ : amp ^ 2 * lam₂ ≤ 1 := by
    have h1 : amp ^ 2 ≤ Real.exp ((1 + amp) ^ 2) := by
      have h2 := Real.add_one_le_exp ((1 + amp) ^ 2)
      have h3 : amp ^ 2 ≤ (1 + amp) ^ 2 := pow_le_pow_left₀ hamp (by linarith only) 2
      linarith only [h2, h3]
    refine (mul_le_mul h1 hlamle lam₂.2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- the model at the largest amplitude, and the amplitude for `c*`
  obtain ⟨M₀, hρ₀, -, -, hE₀⟩ := exists_model hd hA₀ le_rfl hamp hlam.le hlam1
  have hc₀ := (Disorder.cstar_characterization M₀).1
  have hle₀ : cstar ≤ Disorder.cstar M₀ := by
    refine (hcmax.trans (min_le_right _ _)).trans ((div_le_iff₀ hlog).2 ?_)
    rw [← hE₀]
    exact hlow M₀.P _ amp lam₂ hρ₀ hA₀.le hamp hlam1
  let c : ℝ := √(cstar / Disorder.cstar M₀)
  have hcpos : 0 < c := Real.sqrt_pos.2 (div_pos hc hc₀)
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hc₀).2 hle₀)
  have hA : 0 < c * Amax d := mul_pos hcpos hA₀
  obtain ⟨M, hρ, hrange, hrot, hE⟩ :=
    exists_model hd hA (mul_le_of_le_one_left hA₀.le hc1) hamp hlam.le hlam1
  have hcstar : Disorder.cstar M = cstar := by
    have h := energy_amplitude hρ₀ hρ hA₀.le hcpos hamp
    rw [hE, hE₀, Real.sq_sqrt (div_pos hc hc₀).le, ← mul_assoc, div_mul_cancel₀ _ hc₀.ne'] at h
    exact mul_right_cancel₀ hlog.ne' h
  have hAlA : Al ≤ c * Amax d := by
    refine Real.sqrt_le_iff.2 ⟨hA.le, (div_le_iff₀ hchi).2 ?_⟩
    rw [mul_comm, ← hcstar]
    exact cstar_le hρ hA.le hamp hlam1 hamp₂
  refine ⟨c * Amax d, amp, lam₂, shellConst d * (c * Amax d * (1 + amp)), hA, ?_, hlam0, hlam1,
    by positivity, ?_, ?_⟩
  · calc K₀ ≤ max K₀ 0 := le_max_left _ _
      _ = Al * amp := (mul_div_cancel₀ _ hAl.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hAlA hamp
  · exact isShellLaw_of_isModelZeroShellLaw
      ⟨⟨hc, hcmax.trans (min_le_left _ _)⟩, M, ⟨rfl, hcstar, hrange⟩, hrot, hρ⟩
  · have : StandardBorelSpace (Mat d) :=
      inferInstanceAs (StandardBorelSpace (Fin d → Fin d → ℝ))
    have : StandardBorelSpace (ShotConfig d) := @StandardBorelSpace.pi_countable
      (Fin 2 × (Fin d → ℤ)) inferInstance (fun _ ↦ ℕ × (ℕ → (Fin d → ℝ) × Mat d))
      (fun _ ↦ inferInstance) fun _ ↦ inferInstance
    exact ae_map_of_forall (measurable_bumpShell _ _) fun η ↦
      isLaplacianShell_bumpShell hA.le hamp η

end QuenchedIntermittency.ShellGrowth
