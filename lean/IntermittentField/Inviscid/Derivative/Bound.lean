module

public import IntermittentField.Inviscid.Derivative.L1
public import IntermittentField.Inviscid.PreA.AdjointBounds
public import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Inviscid.Derivative.Inner

/-! # (e.inv.derivative.L2), pathwise: `t ‖u̇^t‖_{L¹(D)} ≤ C R_t (1 + E_t)^{1/2}` (07:76)

By Cauchy–Schwarz and Lemma 7.1 (i), (iii): `ν ‖∇u‖² ≤ σ̄_0(ν) R²` and `ν ‖∇v_g‖² ≤ C (1 + E)/σ̄_0(ν)`. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- Lemma 7.1 (i) in the form `t ‖∇u^t‖²_{L²(D)} ≤ σ̄_0(t) R_t² |e|²`. -/
theorem ivderiv_energy (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (e : Vec d) :
    ν.1 * ‖ivderiv_grad e ω ν.1‖ ^ 2 ≤
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq e := by
  have hE : (ν.1 * ∫ x in cube (0 : Vec d) 0, vecNormSq
      (e + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivderiv_w e ω ν.1)) x)) ≤
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * vecNormSq e := by
    rw [ivderiv_w_eq]
    exact (ivpre_energy M ν ω e).2
  refine le_trans (le_of_eq ?_) hE
  rw [ivderiv_norm_sq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ivderiv_grad e ω ν.1),
    Lp.coeFn_add (ivderiv_X e) (ZeroTraceSobolev.gradient (ivderiv_w e ω ν.1)),
    Lp.coeFn_const (p := 2) (μ := volumeMeasureOn (cube (0 : Vec d) 0)) (HilbertVec.ofVec e),
    coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ivderiv_w e ω ν.1))]
    with x h1 h2 h3 h4
  rw [h1, h4]
  change vecNormSq (((ivderiv_X e + ZeroTraceSobolev.gradient (ivderiv_w e ω ν.1)) x).toVec) = _
  rw [h2, Pi.add_apply]
  simp only [ivderiv_X, h3, Function.const_apply]
  rfl

/-- (e.inv.derivative.L2), pathwise: `ν ‖u̇^ν‖_{L¹(D)} ≤ C R_ν (1 + E_ν)^{1/2}` for unit `e` (07:76), uniformly in
the viscosity and the shell model, for `γ` small. -/
theorem ivderiv_L1_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA C : ℝ, 0 < γA ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d,
      IsShellModel M γ cstar → ∀ ν : {v : ℝ // 0 < v}, ∀ᵐ ω ∂M.P.toMeasure,
        ivpre_E M ν ω < ⊤ ∧ ∀ e : Vec d, vecNormSq e ≤ 1 →
          ν.1 * ivderiv_L1 e ω ν.1 ≤
            C * ivpre_R M ν ω * Real.sqrt (1 + (ivpre_E M ν ω).toReal) := by
  obtain ⟨floor, C0, kFloor, hfl, hC0, hk, h⟩ := ivpre_adjoint d hd cstar hc
  obtain ⟨Ctail, hCt, h2⟩ := h floor le_rfl kFloor le_rfl
  obtain ⟨γA, hγA, -, h3⟩ := h2 Ctail le_rfl
  have hCt0 : 0 < Ctail := zero_lt_one.trans_le hCt
  refine ⟨min γA (1 / (4 * Ctail ^ 2)), Real.sqrt C0, lt_min hγA (by positivity),
    Real.sqrt_pos.2 hC0, fun γ hγ hle M hM ν ↦ ?_⟩
  have hsq : Ctail * Real.sqrt γ ≤ 1 / 2 := by
    have : Real.sqrt γ ≤ 1 / (2 * Ctail) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc γ ≤ 1 / (4 * Ctail ^ 2) := hle.trans (min_le_right _ _)
        _ = (1 / (2 * Ctail)) ^ 2 := by field_simp; ring
    calc Ctail * Real.sqrt γ ≤ Ctail * (1 / (2 * Ctail)) := by gcongr
      _ = 1 / 2 := by field_simp
  filter_upwards [h3 γ hγ (hle.trans (min_le_left _ _)) M hM ν (1 / 2) (by norm_num)
    (by linarith only [hsq])] with ω hω
  obtain ⟨hEω, hg⟩ := hω
  refine ⟨hEω, fun e he ↦ ?_⟩
  set σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar _ _).2
  set E := (ivpre_E M ν ω).toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hR := ivpre_one_le_R M ν ω
  have hA : ∀ (g : Vec d → ℝ) (hg' : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))),
      lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
        ν.1 * ‖ZeroTraceSobolev.gradient (ivpre_adj hd ν ω g hg')‖ ^ 2 ≤ C0 * (1 + E) / σ := by
    intro g hg' hgn
    obtain ⟨w, -, hw, -, hwb, -⟩ := hg g hg' hgn
    obtain ⟨-, hen⟩ := ivpre_adjointEnergy hd ν ω g hg' hgn
    have hb : eLpNorm (ZeroTraceSobolev.toL2 (ivpre_adj hd ν ω g hg')) ⊤
        (volume.restrict (cube (0 : Vec d) 0)) ≤ ENNReal.ofReal (C0 * (1 + E) / σ) := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hw, hwb] with x h1 h2
      rw [← h1]
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hσ, mul_comm]
      exact h2
    have := (hen.trans hb)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    rw [ivderiv_norm_sq]
    exact this
  have hB : ν.1 * ‖ivderiv_grad e ω ν.1‖ ^ 2 ≤ σ * ivpre_R M ν ω ^ 2 :=
    (ivderiv_energy M ν ω e).trans
      (by simpa using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ σ * ivpre_R M ν ω ^ 2))
  refine (ivderiv_L1_le_aux hd e ω ν.2 hA hB).trans (le_of_eq ?_)
  rw [show C0 * (1 + E) / σ * (σ * ivpre_R M ν ω ^ 2) = C0 * (1 + E) * ivpre_R M ν ω ^ 2 by
    field_simp, Real.sqrt_mul (by positivity), Real.sqrt_mul hC0.le,
    Real.sqrt_sq (zero_le_one.trans hR)]
  ring

end IntermittentField
