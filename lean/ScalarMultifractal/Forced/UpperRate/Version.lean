module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Inviscid.Cells.Diff
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Limit.Measurable
import ScalarMultifractal.Forced.Resolvent.Basic
import SpontaneousStochasticity.Shell.Actions

/-!
# A measurable version of the forced scalar

`sections/14-forced.tex:37, 45` (Lemma 13.1(a)). The proof of Theorem 3.21(a) (`:106-116`) applies
Markov's inequality to functionals of `θ`. The continuous version of the inviscid resolvent of the
reversed shells is, off a null set, equal to a family `θ'` such that every `θ' · x` is measurable,
every `θ' ω` is continuous and `|θ'| ≤ λ⁻¹ sup |f|`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The means of a continuous function over small cubes converge to its value at the centre. -/
private theorem tendsto_volumeAverage_cube {v : Vec d → ℝ} (hv : Continuous v) (x : Vec d) :
    Tendsto (fun k : ℕ ↦ volumeAverage (cube x (-k)) v) atTop (𝓝 (v x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hv.continuousAt (x := x)) (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hV : (volume (cube x (-k))).toReal ≠ 0 :=
    (ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne).ne'
  have hsub : volumeAverage (cube x (-k)) v - v x = volumeAverage (cube x (-k)) fun y ↦
    v y - v x := by
    rw [volumeAverage, volumeAverage,
      integral_sub (integrableOn_cube hv) (integrableOn_cube continuous_const),
      setIntegral_const, mul_sub, smul_eq_mul, measureReal_def, inv_mul_cancel_left₀ hV]
  have hr : (3 : ℝ) ^ (-(k : ℤ)) / 2 < δ := by
    have h1 : (3 : ℝ) ^ (-(k : ℤ)) = (1 / 3) ^ k := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have h2 : (1 / 3 : ℝ) ^ k ≤ (1 / 3) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h3 : (0 : ℝ) < (1 / 3) ^ k := by positivity
    linarith
  rw [Real.dist_eq, hsub]
  refine (ivcells_abs_volumeAverage_le (TwoLevel.isBox_cube x _).isBounded (half_pos hε).le
    fun y hy ↦ ?_).trans_lt
    (half_lt_self hε)
  rw [Dimension.cube_eq_ball] at hy
  exact (h ((Metric.mem_ball.1 hy).trans hr)).le

/-- The values of a family of continuous functions with a jointly measurable version are
measurable. -/
private theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω] {v : Ω → Vec d → ℝ}
    (hv : ∀ ω, Continuous (v ω))
    {w : Ω × Vec d → ℝ} (hw : Measurable w) (h : ∀ ω, v ω =ᵐ[volume] fun x ↦ w (ω, x)) (x : Vec d) :
    Measurable fun ω ↦ v ω x := by
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) ω ↦ volumeAverage (cube x (-k)) (v ω))
    (fun k ↦ ?_)
    (tendsto_pi_nhds.2 fun ω ↦ tendsto_volumeAverage_cube (hv ω) x)
  have e (ω : Ω) : volumeAverage (cube x (-k)) (v ω) = volumeAverage (cube x (-k)) fun x ↦
    w (ω, x) :=
    congrArg ((volume (cube x (-k))).toReal⁻¹ * ·) (integral_congr_ae (ae_restrict_of_ae (h ω)))
  simp only [e]
  exact (hw.stronglyMeasurable.integral_prod_right' (ν :=
    volume.restrict (cube x (-k)))).measurable.const_mul _

/-- **The forced scalar has a measurable version.** `θ` is the continuous version of the inviscid
resolvent of `f` for the reversed shells, as in `forcedScalar_window_moment_le`. -/
theorem exists_measurable_forcedScalar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ θ : (ℤ → ShellField d) → Vec d → ℝ,
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      ∃ θ' : (ℤ → ShellField d) → Vec d → ℝ, (∀ x, Measurable fun ω ↦ θ' ω x) ∧
        (∀ ω, Continuous (θ' ω)) ∧
        (∀ ω x, |θ' ω x| ≤ lam⁻¹ * ⨆ y, |f y|) ∧ ∀ᵐ ω ∂M.P.toMeasure, θ ω = θ' ω := by
  classical
  obtain ⟨γ0, h0, h1, H⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar
  refine ⟨γ0, h0, h1, fun γ hγ hle M hM lam hlam f hfc hf0 hf θ hθ ↦ ?_⟩
  have hP := ivbridge_shellLaw M hM hcstar
  have hneg := Shell.measurePreserving_negate hP
  obtain ⟨A, hA, hAm, hAsub⟩ :=
    ((hneg.quasiMeasurePreserving.ae (H γ hγ hle M.P hP)).and hθ).exists_measurable_mem
  have hc0 : 0 ≤ lam⁻¹ * ⨆ y, |f y| := mul_nonneg (inv_pos.2 hlam).le (Real.iSup_nonneg fun _ ↦
    abs_nonneg _)
  -- one sample of the good event
  have hgood (ω : A) : ∃ hω : ShellField.negateSequence ω.1 ∈ OmegaReg d γ, Continuous (θ ω) ∧
      (∀ x, |θ ω x| ≤ lam⁻¹ * ⨆ y, |f y|) ∧ ∃ v : ℝ → Vec d → ℝ,
        (∀ ν : {v : ℝ // 0 < v}, Continuous (v ν) ∧
          ∀ u, isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) u →
            u.1 =ᵐ[volume] v ν) ∧
        ∀ x, Tendsto (fun ν ↦ v ν x) (𝓝[>] 0) (𝓝 (θ ω x)) := by
    obtain ⟨⟨hω, h⟩, hθc, hθe⟩ := hAsub ω.1 ω.2
    obtain ⟨θ₀, v, hθ₀, hθ₀e, hb, hv, hlim, -⟩ := h lam hlam f hfc hf0 hf
    have e : θ ω = θ₀ := (Continuous.ae_eq_iff_eq volume hθc hθ₀).1 (hθe.trans hθ₀e.symm)
    rw [e]
    exact ⟨hω, hθ₀, hb, v, fun ν ↦ ⟨(hv ν).1, (hv ν).2.2⟩, fun x ↦
      (tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (Set.mem_univ x)⟩
  choose hreg hcont hbd v hv hlim using hgood
  let ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), Nat.one_div_pos_of_nat⟩
  have hν : Tendsto (fun k ↦ (ν k : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun k ↦ (ν k).2⟩
  have hregm : Measurable fun ω : A ↦ (⟨_, hreg ω⟩ : OmegaReg d γ) :=
    (hneg.measurable.comp measurable_subtype_coe).subtype_mk
  have hvm (k : ℕ) (x : Vec d) : Measurable fun ω : A ↦ v ω (ν k) x := by
    obtain ⟨w, _, hw, -, hwe⟩ := exists_measurable_viscousResolvent hd hγ (ν k) hlam
      (MemLp.toLp f (hf.restrict _))
    refine measurable_eval (w := fun q : A × Vec d ↦ w (⟨_, hreg q.1⟩, q.2))
      (fun ω ↦ (hv ω (ν k)).1)
      (hw.comp ((hregm.comp measurable_fst).prodMk measurable_snd)) (fun ω ↦ ?_) x
    obtain ⟨u, hu, -⟩ := existsUnique_viscousResolvent hd hγ ⟨_, hreg ω⟩ (ν k) hlam
      (MemLp.toLp f (hf.restrict _))
    exact ((hv ω (ν k)).2 u hu).symm.trans (hwe _ u hu).1
  refine ⟨fun ω ↦ if ω ∈ A then θ ω else 0, fun x ↦ ?_, fun ω ↦ ?_, fun ω x ↦ ?_, ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hAm ?_ ?_
    · have h := measurable_of_tendsto_metrizable (fun k ↦ hvm k x)
        (tendsto_pi_nhds.2 fun ω ↦ (hlim ω x).comp hν)
      convert h using 2 with ω
      simp [ω.2]
    · convert measurable_const (a := (0 : ℝ)) using 2 with ω
      simp [show ω.1 ∉ A from ω.2]
  · by_cases h : ω ∈ A
    · simpa only [ite_eq_left h] using hcont ⟨ω, h⟩
    · simpa only [ite_eq_right h] using continuous_zero
  · by_cases h : ω ∈ A
    · simpa only [ite_eq_left h] using hbd ⟨ω, h⟩ x
    · simpa only [ite_eq_right h, Pi.zero_apply, abs_zero] using hc0
  · filter_upwards [hA] with ω hω
    rw [ite_eq_left hω]

end ScalarMultifractal.Forced
