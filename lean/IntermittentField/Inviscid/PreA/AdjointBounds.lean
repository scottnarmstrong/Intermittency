module

public import IntermittentField.Inviscid.PreA.AdjointHolder

/-! # Lemma 7.1(iii): the sup and Hölder bounds for the adjoint solution

With `v = v^ν_g` the zero-trace solution of `-∇·(νI - k_0)∇v = g`, `‖g‖_∞ ≤ 1`, and `E_ν` the
localized error on the negated shells: `σ̄_0(ν)‖v‖_{L^∞} ≤ C(1+E_ν)` and
`[v]_{C^{0,θ}} ≤ C 3^{(1-θ)X/2}(1+E_ν)`. The energy bound `ν∫|∇v|² ≤ ‖v‖_∞` is
`ivpre_adjointEnergy`. The statement holds for `γ ≤ γ_A`, as in the standing assumption of 07:5. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open SpontaneousStochasticity SpontaneousStochasticity.CutoffRegularity SpontaneousStochasticity.Newton
open scoped ENNReal

namespace IntermittentField

/-- Lemma 7.1(iii). -/
theorem ivpre_adjoint (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (floor C : ℝ) (kFloor : ℕ), 2 ≤ floor ∧ 0 < C ∧ 11 ≤ kFloor ∧
      ∀ C1 : ℝ, floor ≤ C1 → ∀ kC : ℕ, kFloor ≤ kC →
      ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
        ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
          ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
            let hP := ivbridge_shellLaw M hM hc
            ∀ (ν : {v : ℝ // 0 < v}) (θ : ℝ), 0 < θ → θ ≤ 1 - Creg * Real.sqrt γ →
              ∀ᵐ ω ∂M.P.toMeasure, ivpre_E M ν ω < ⊤ ∧
                let X := literalCutoffDepth hP ν C1 θ kC 0 0 ω
                ∀ (g : Vec d → ℝ) (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))),
                lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
                ∃ w : Vec d → ℝ, ContinuousOn w (closure (cube (0 : Vec d) 0)) ∧
                  w =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
                    ZeroTraceSobolev.toL2 (ivpre_adj hd ν ω g hg) ∧
                  (∀ x ∈ frontier (cube (0 : Vec d) 0), w x = 0) ∧
                  (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
                    sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * |w x| ≤
                      C * (1 + (ivpre_E M ν ω).toReal)) ∧
                  ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ y ∈ closure (cube (0 : Vec d) 0),
                    |w x - w y| ≤ C * (3 : ℝ) ^ ((1 - θ) * (X : ℝ) / 2) *
                      (1 + (ivpre_E M ν ω).toReal) * euclideanDist x y ^ θ := by
  obtain ⟨Ks, hKs, hsup⟩ := ivpre_adj_sup (d := d) hd
  obtain ⟨floor, Ch, kFloor, hfloor, hCh, hkFloor, hhol⟩ := ivpre_adj_holder d hd cstar hc
  obtain ⟨γE, hγE, hγE32, hEmom⟩ := ivpre_E_moment d cstar hc
  obtain ⟨γS, hγS, hσ⟩ := ivbridge_sigmaBar_bounds d hd cstar hc
  refine ⟨floor, Ch * (3 * (1 + Ks)) + Ks + 1, kFloor, hfloor, by positivity, hkFloor, ?_⟩
  intro C1 hC1 kC hkC
  obtain ⟨Ctail, hCtail, hρ⟩ := hhol C1 hC1 kC hkC
  refine ⟨Ctail, hCtail, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γH, hγH, hγH32, hH⟩ := hρ Creg hCreg
  refine ⟨min (min γE γH) (min γS cstar), lt_min (lt_min hγE hγH) (lt_min hγS hc),
    (min_le_left _ _).trans ((min_le_right _ _).trans hγH32), ?_⟩
  intro γ hγ hle M hM hP ν θ hθ hθ₁
  have hγE' : γ ≤ γE := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγH' : γ ≤ γH := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγS' : γ ≤ γS := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγc : γ ≤ cstar := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B, hB, hEB⟩ := hEmom γ hγ hγE'
  have hEfin : ∀ᵐ ω ∂M.P.toMeasure, ivpre_E M ν ω < ⊤ := by
    have h := ae_lt_top ((ivpre_measurable_E M ν).pow_const (16 : ℝ))
      ((lt_of_le_of_lt (hEB M hM ν) hB).ne)
    filter_upwards [h] with ω hω
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos (by norm_num)] at hω
    exact lt_irrefl _ hω
  have hσlow : 1 / 2 ≤ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := by
    obtain ⟨s₀, -, h⟩ := hσ γ hγ hγS' M hM
    have h1 := (h 0 ν).2.2.2.1
    have h2 : 1 ≤ Real.sqrt (cstar / γ) :=
      Real.one_le_sqrt.2 ((one_le_div hγ).2 hγc)
    exact le_trans (by linarith) h1
  filter_upwards [hEfin, hH γ hγ hγH' M hM ν θ hθ hθ₁] with ω hE hω
  obtain ⟨hgood, hω⟩ := hω
  refine ⟨hE, fun g hg hg1 ↦ ?_⟩
  obtain ⟨v, hv, hvweak, hvsup⟩ := hsup M ν ω hgood hE.ne g hg hg1
  set σ := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 with hσdef
  set E := (ivpre_E M ν ω).toReal with hEdef
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlow
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hA0 : 0 ≤ (1 / 8 + Ks * E) / σ := by positivity
  have hvA : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      |v.toH1Function.toFun x| ≤ (1 / 8 + Ks * E) / σ := by
    filter_upwards [hvsup] with x hx
    rw [le_div_iff₀ hσpos]
    linarith only [hx, mul_comm σ |v.toH1Function.toFun x|]
  obtain ⟨w, hcont, hae, hzero, hhold⟩ := hω g hg hg1 v hvweak _ hA0 hvA
  have hvL2 : ZeroTraceSobolev.toL2 (ivpre_adj hd ν ω g hg) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      v.toH1Function.toFun := by
    rw [← hv, ZeroTraceSobolev.toL2_ofH10Function]
    exact v.toH1Function.coeFn_toScalarL2
  have hC1' : Ks + 1 ≤ Ch * (3 * (1 + Ks)) + Ks + 1 := by nlinarith [mul_pos hCh (by positivity : (0 : ℝ) < 3 * (1 + Ks))]
  refine ⟨w, hcont, hae.trans hvL2.symm, hzero, ?_, fun x hx y hy ↦ ?_⟩
  · filter_upwards [hvsup, hae] with x hx hxw
    rw [hxw]
    nlinarith [mul_nonneg hKs.le hE0]
  · refine (hhold x hx y hy).trans ?_
    have hinv : σ⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hσpos (by norm_num)]; linarith
    have hAs : (1 / 8 + Ks * E) / σ + σ⁻¹ ≤ 3 * (1 + Ks) * (1 + E) := by
      have h1 : (1 / 8 + Ks * E) / σ ≤ (1 / 8 + Ks * E) * 2 := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      nlinarith [mul_nonneg hKs.le hE0]
    have hR : 0 ≤ (3 : ℝ) ^ ((1 - θ) * ((literalCutoffDepth hP ν C1 θ kC 0 0 ω : ℕ) : ℝ) / 2) :=
      Real.rpow_nonneg (by norm_num) _
    have hD : 0 ≤ euclideanDist x y ^ θ := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
    calc _ ≤ Ch * (3 : ℝ) ^ ((1 - θ) * ((literalCutoffDepth hP ν C1 θ kC 0 0 ω : ℕ) : ℝ) / 2) *
          (3 * (1 + Ks) * (1 + E)) * euclideanDist x y ^ θ := by gcongr
      _ = (Ch * (3 * (1 + Ks))) * (3 : ℝ) ^ ((1 - θ) * ((literalCutoffDepth hP ν C1 θ kC 0 0 ω : ℕ) : ℝ) / 2) *
          (1 + E) * euclideanDist x y ^ θ := by ring
      _ ≤ _ := by gcongr; linarith

end IntermittentField
