module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Common.Rates.LogRate
import QuenchedIntermittency.Ext.Upd.Bounded.Samples
import QuenchedIntermittency.Ext.UpdB.Covariance.Spec
import QuenchedIntermittency.Ext.UpdB.ShellLower.Optimize
import QuenchedIntermittency.Ext.UpdB.ShellLower.Rate
import QuenchedIntermittency.Separation.Main.Moment
import QuenchedIntermittency.Separation.Main.Rate
import QuenchedIntermittency.Separation.Upper.Positive
import QuenchedIntermittency.Separation.Upper.Zero

/-! # Laws with positive integrated covariance

Theorem `t.bs.div`(b) of Step D7 of its proof (`sections/13-bshells.tex:284-292`): the length `L(Λ)` is
inserted in the rate (e.bsD.rate), the orders `r ≥ p` follow from Lyapunov's inequality, and the almost sure
upper bounds for the spatial averages are those of the separation theorem. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

/-- Lyapunov's inequality for the structure functions at zero viscosity, from the limit `ν ↓ 0`. -/
private theorem inviscidStructureFn_rpow_le {d : ℕ} [NeZero d] {M : ABKModel d} {e' : Vec d}
    {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) {N : ℤ} (hN : 2 ≤ N)
    (h : ∀ q ∈ ({p, r} : Set ℝ), Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      structureFn { M with nu := ν.1, nu_pos := ν.2 } e' q 0 (-N) (by omega))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (inviscidStructureFn M e' q N hN))) :
    inviscidStructureFn M e' p N hN ^ (r / p) ≤ inviscidStructureFn M e' r N hN := by
  have := ivlim_neBot
  exact le_of_tendsto_of_tendsto' ((ENNReal.continuous_rpow_const.tendsto _).comp (h p (Or.inl rfl)))
    (h r (Or.inr rfl)) fun ν ↦
      Separation.qisep_structureFn_rpow_le { M with nu := ν.1, nu_pos := ν.2 } e' hp hpr _

/-- The lower rates of the orders `p` and `r ≥ p`, from eventual bounds at every rate below `R`. -/
private theorem lowerLogRate_ge {x y : ℕ → ℝ≥0∞} {g R s : ℝ} (hs : 0 < s) (hg : g ≤ R)
    (hxy : ∀ k, x k ^ s ≤ y k)
    (hx : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ ((R - ε) * ((k : ℝ) + 2))) ≤ x k) :
    ((s * g : ℝ) : EReal) ≤ lowerLogRate y :=
  (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hg hs.le)).trans
    (Separation.qisep_power_rate_lower hs hxy hx)

/-- The threshold for `γ` below which the length `L` is admissible in Step D6. -/
private theorem length_le_of_le {L : ℕ} {cw γ : ℝ} (hγ : 0 < γ)
    (h : γ ≤ (3 : ℝ) ^ (-(14 * (L + cw⁻¹)))) : (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ := by
  have h1 := (Real.logb_le_iff_le_rpow (by norm_num) hγ).2 h
  have h2 := neg_le_abs (Real.logb 3 γ)
  linarith only [h1, h2]

/-- Theorem 3.23(b) (`01-statements.tex:420-425`), for every law with `σ₀² ≥ σ_*²`: the rate of the structure
functions of order `p = Λ γ^{-1/2}` is at least `g(Λ) = a₁ Λ log (2+Λ) - b₁ Λ - b₂ > C_reg Λ` for `Λ ≥ Λ_*`,
and at `Λ = Λ_*` the rates of all orders `r ≥ p` exceed the almost sure upper rates `C_reg √γ r` of the
spatial averages. The statement contains the integrability of the covariance and of the cell moments, and the
almost sure upper rates. -/
theorem positive_covariance_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ σs : ℝ, 0 < σs →
    ∃ a₁ b₁ b₂ Λs : ℝ, 0 < a₁ ∧
      let g : ℝ → ℝ := fun Λ ↦ a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂
      (∀ Λ : ℝ, Λs ≤ Λ → Creg * Λ < g Λ) ∧
    ∀ κ : ℝ, 2 / 3 < κ → κ < 1 → ∀ Λ : ℝ, Λs ≤ Λ → ∀ cap : ℝ, 1 ≤ cap →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → Cmol ≤ cap → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      let h : ℝ := blockLength κ γ
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let C₀ : Vec d → ShellField d → ℝ := fun z j ↦
        Matrix.trace ((j.val.1 z).transpose * j.val.1 0)
      (∀ z, Integrable (C₀ z) ρ.toMeasure) ∧
      Integrable (fun z ↦ ∫ j, C₀ z j ∂ρ.toMeasure) volume ∧
      (∀ z : Vec d, Real.sqrt d ≤ Book.Ch02.vecNorm z →
        (∫ j, C₀ z j ∂ρ.toMeasure) = 0) ∧
      (σs ^ 2 ≤ integratedCovariance ρ hρ →
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      (∀ (p : ℝ), 2 ≤ p → ∀ (m n : ℤ) (hmn : n + 2 ≤ m) (e' : Vec d),
        Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p) M.P.toMeasure) ∧
      let A0m : ℝ → Vec d → EReal := fun r e' ↦
        lowerLogRate (fun k ↦ inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega))
      let Anm : ℤ → ℝ → Vec d → EReal := fun n r e' ↦
        lowerLogRate (fun k ↦ structureFn M e' r (n + 2 + k) n (by omega))
      (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((g Λ : ℝ) : EReal) ≤ A0m p e') ∧
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((g Λ : ℝ) : EReal) ≤ Anm n p e') ∧
      (Λ = Λs → ∀ r : ℝ, p ≤ r →
        Creg * Real.sqrt γ * r < r / p * g Λs ∧
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((r / p * g Λs : ℝ) : EReal) ≤ A0m r e') ∧
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ((r / p * g Λs : ℝ) : EReal) ≤ Anm n r e') ∧
      (Λ = Λs → ∀ᵐ ω ∂M.P.toMeasure, ∀ r : ℝ, p ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        ((Creg * Real.sqrt γ * r : ℝ) : EReal) < A0m r e' ∧
        upperLogRate (fun k ↦
            ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) ≤
          ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      (Λ = Λs → ∀ᵐ ω ∂M.P.toMeasure, ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ r : ℝ, p ≤ r →
        ∀ ξ e' : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm e' = 1 →
        ((Creg * Real.sqrt γ * r : ℝ) : EReal) < Anm n r e' ∧
        upperLogRate (fun k ↦ ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) ≤
          ((Creg * Real.sqrt γ * r : ℝ) : EReal))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cpos, γp, hCpos, hγp, -, hUpper⟩ := Separation.qisepUp_positive d hd cstar hcstar
  obtain ⟨Czero, -, hZero⟩ := Separation.qisepUp_zero d hd cstar hcstar
  obtain ⟨γz, hγz, hUpperZero⟩ := hZero (max Cpos Czero) (le_max_right _ _)
  obtain ⟨γs, hγs, hSamples⟩ := structure_samples_integrable_and_limit d hd cstar hcstar
  obtain ⟨Cd, -, hcov⟩ := integratedCovariance_spec d hd
  set Creg := max Cpos Czero
  refine ⟨Creg, hCpos.trans (le_max_left _ _), fun σs hσs ↦ ?_⟩
  obtain ⟨cg, K, hcg, hK, Lmin, cw, hcw, NL, -, hrate⟩ :=
    ShellLower.exists_growth_rate d hd cstar hcstar σs hσs
  obtain ⟨a₁, b₁, b₂, Λs, ha₁, hΛs, hgap, hlen⟩ :=
    ShellLower.exists_optimal_length (d := d) (by omega) hcg hK Lmin Creg
  refine ⟨a₁, b₁, b₂, Λs, ha₁, hgap, fun κ hκ hκ' Λ hΛ cap hcap ↦ ?_⟩
  obtain ⟨L, hL, hgL⟩ := hlen Λ hΛ
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le (hΛs.trans hΛ)
  obtain ⟨γ₁, hγ₁, hγ₁', hrate⟩ := hrate κ hκ cap hcap
  obtain ⟨γb, hγb, -, hBlock⟩ := exconv_blockLength_threshold hκ 1 (c := 1) one_pos
  have hp_eq {γ : ℝ} (hγ : 0 < γ) : Λ * γ ^ (-(1 / 2 : ℝ)) = Λ / √γ := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hp_ge {γ : ℝ} (hγ : 0 < γ) (h : γ ≤ (Λ / 2) ^ 2) : 2 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) := by
    have hs := (Real.sqrt_le_left (by positivity : 0 ≤ Λ / 2)).2 h
    rw [hp_eq hγ, le_div_iff₀ (Real.sqrt_pos.2 hγ)]
    linarith only [hs]
  have hγ₀ : 0 < min ((Λ / 2) ^ 2) (min γ₁ (min γb (min γp (min γz (min γs
      ((3 : ℝ) ^ (-(14 * (L + cw⁻¹))))))))) := by positivity
  refine ⟨_, hγ₀, hp_ge hγ₀ (min_le_left _ _), fun Cmol _ hCmol γ hγ hγle ↦ ?_⟩
  simp only [le_min_iff] at hγle
  obtain ⟨hγ0, hγ1, hγ2, hγ3, hγ4, hγ5, hγ6⟩ := hγle
  intro p h M hM hRot ρ hρ C₀
  obtain ⟨hc1, hc2, hc3, -⟩ := hcov cstar hcstar γ hγ (hγ1.trans hγ₁') M hM hRot
  refine ⟨hc1, hc2, hc3, fun hσ ↦ ?_⟩
  have hsamples := hSamples γ hγ hγ5 M hM hRot
  refine ⟨fun p hp N hN e' he' ↦ ((hsamples e' he' p hp).2 N hN).1,
    fun p hp m n hmn e' he' ↦ (hsamples e' he' p hp).1 m n hmn, ?_⟩
  intro A0m Anm
  have hp2 : 2 ≤ p := hp_ge hγ hγ0
  have hp0 : 0 < p := zero_lt_two.trans_le hp2
  have hs : 0 < √γ := Real.sqrt_pos.2 hγ
  have hps : p * √γ = Λ := by
    change Λ * γ ^ (-(1 / 2 : ℝ)) * √γ = Λ
    rw [hp_eq hγ, div_mul_cancel₀ _ hs.ne']
  have hh : 0 < h := zero_lt_one.trans_le (hBlock γ hγ hγ2).1
  have hrate := (hrate γ hγ hγ1 M hM hRot hσ L hL (length_le_of_le hγ hγ6)).2 p hp2
  rw [hps] at hrate
  -- the lower rates of all orders `r ≥ p`
  have hzero (r : ℝ) (hr : p ≤ r) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :
      ((r / p * (a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂) : ℝ) : EReal) ≤ A0m r e' :=
    lowerLogRate_ge (div_pos (hp0.trans_le hr) hp0) hgL
      (fun k ↦ inviscidStructureFn_rpow_le hp0 hr (by omega) fun q hq ↦
        ((hsamples e' he' q (by rcases hq with rfl | rfl <;> linarith)).2 _ (by omega)).2)
      fun ε hε ↦ (hrate e' he' ε hε).2
  have hpos (n : ℤ) (hn : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h) (r : ℝ) (hr : p ≤ r)
      (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) :
      ((r / p * (a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂) : ℝ) : EReal) ≤ Anm n r e' :=
    lowerLogRate_ge (div_pos (hp0.trans_le hr) hp0) hgL
      (fun k ↦ Separation.qisep_structureFn_rpow_le M e' hp0 hr (by omega))
      fun ε hε ↦ (hrate e' he' ε hε).1 n (hn.trans (div_le_div_of_nonneg_right hCmol hh.le))
  have hlt (r : ℝ) (hr : p ≤ r) :
      Creg * √γ * r < r / p * (a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂) := by
    have h1 : r / p * (Creg * Λ) = Creg * √γ * r := by
      rw [← hps]
      field_simp
    rw [← h1]
    exact mul_lt_mul_of_pos_left (hgap Λ hΛ) (div_pos (hp0.trans_le hr) hp0)
  have hone (g : ℝ) : ((p / p * g : ℝ) : EReal) = (g : EReal) := by rw [div_self hp0.ne', one_mul]
  refine ⟨fun e' he' ↦ (hone _).symm.trans_le (hzero p le_rfl e' he'),
    fun n hn e' he' ↦ (hone _).symm.trans_le (hpos n hn p le_rfl e' he'), ?_, ?_, ?_⟩
  · rintro rfl r hr
    exact ⟨hlt r hr, hzero r hr, fun n hn ↦ hpos n hn r hr⟩
  · rintro rfl
    filter_upwards [hUpperZero γ hγ hγ4 M hM hRot] with ω hω r hr ξ e' hξ he'
    exact ⟨(EReal.coe_lt_coe_iff.2 (hlt r hr)).trans_le (hzero r hr e' he'),
      hω ξ hξ r (hp0.trans_le hr)⟩
  · rintro rfl
    filter_upwards [hUpper γ hγ hγ3 M hM hRot] with ω hω n hn r hr ξ e' hξ he'
    have hr0 := hp0.trans_le hr
    refine ⟨(EReal.coe_lt_coe_iff.2 (hlt r hr)).trans_le (hpos n hn r hr e' he'),
      (hω n ξ hξ r hr0).trans (EReal.coe_le_coe_iff.2 ?_)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) hr0.le

end QuenchedIntermittency
