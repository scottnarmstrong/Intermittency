module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import IntermittentField.Frozen.quenched_exponents
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Frozen.isEnergyMeasure_properties
import QuenchedIntermittency.Zero.Dissipation.Main
import QuenchedIntermittency.Zero.Exponents.Basic
import QuenchedIntermittency.Zero.Limits.Core
import QuenchedIntermittency.Zero.Limits.Lower
import QuenchedIntermittency.Zero.Limits.Real
import QuenchedIntermittency.Zero.Limits.Scale
import QuenchedIntermittency.Zero.Limits.Interp
import QuenchedIntermittency.Zero.Limits.Matrix
import QuenchedIntermittency.Zero.Limits.Exponent
import QuenchedIntermittency.Zero.Limits.Rates
import QuenchedIntermittency.Zero.Limits.Stages
import IntermittentField.Exponents.Existence.UnitVec

/-!
# Theorem 3.3 (exponents of one realization) from Corollary 3.2 and the well-definedness of `ξ_p`, `μ_q`
(`06-zero.tex:18-26`, `01-statements.tex:139-146`)

`qizero_exponents_one_realization_of_ninth`: the statement of `exponents_one_realization` with the conclusions of
`inviscidExponents_wellDefined` (`hW`) and of `lower_bound_ninth` (`hN`) as its only extra premises.  The upper bounds are
*The intermittent field*'s `quenched_exponents`; the lower bounds are Steps 1-3 of the paper: Step 1
(`qizero_open_transfer`) passes the events of Corollary 3.2 and of Lemma 8.1 to `ν = 0` for open sets of cell
matrices, Step 2 is Borel-Cantelli at rational `p`, `η` (`qizero_ae_liminf_rat`) and the convexity of `ξ`
(`qizero_liminf_spatial_real`), Step 3 is Lemma 8.1 with `qizero_core₃`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Zero

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- **Theorem 3.3** (`exponents_one_realization`) from `inviscidExponents_wellDefined` (`hW`) and `lower_bound_ninth`
(`hN`), stated with exactly their conclusions. -/
theorem qizero_exponents_one_realization_of_ninth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hW :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃! x : ℝ, IsInviscidExponent M p x) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃! x : ℝ, IsDissipationExponent M q x) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ x y : ℝ,
          IsDissipationExponent M q x → IsInviscidExponent M (2 * q) y → x = y - γ * q) ∧
        ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ x : ℝ, IsInviscidExponent M p x →
          |x - γ * growthExponent d p| ≤ C * h⁻¹ * γ * growthExponent d p )
    (hN :
        ∃ cflat C₁ Cn : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ 1 ≤ C₁ ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γstar cn : ℝ, 0 < γstar ∧ 0 < cn ∧ cn ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∃ N₀ : ℕ,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ N : ℕ, N₀ ≤ N → ∀ hl : n + 2 ≤ n + N,
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
          ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn M e' p (n + N) n hl ≤
              ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ hl : n + 2 ≤ n + N,
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
          ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
              ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
            structureFn M e' p (n + N) n hl ≤
            ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω) ) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                vecDot ξ (matVecMul
                  (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                      (-((k : ℤ) + 2)))).toReal)⁻¹ •
                    μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal)) 
  := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γBW, crgW, CW, hγBW, hcrgW, hCW, HW⟩ := hW
  obtain ⟨cflatN, C₁, Cn, hcN0, hcN1, hC₁, HN⟩ := hN
  obtain ⟨γBQ, crgQ, hγBQ, hcrgQ, HQ⟩ :=
    IntermittentField.quenched_exponents d hd cstar hcstar κ hκ
  obtain ⟨γBE, crgE, CE, hγBE, hcrgE, hCE, HE⟩ :=
    IntermittentField.exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨CPS, γPS, hCPS, hγPS, HPS⟩ :=
    IntermittentField.isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γL, hγL, HL⟩ := qizero_ae_liminf_rat d hd cstar hcstar
  obtain ⟨γ3, hγ3, H3⟩ := qizero_core₃ d hd cstar hcstar
  obtain ⟨γD, c0, CD, hγD, hc0, hCD, HD⟩ := qidiss_zero_diss d hd cstar hcstar
  obtain ⟨γS, cn, hγS, hcn, hcn1, HS⟩ := HN 1 zero_le_one
  have hcf : 0 < min cflatN (min crgW (min crgQ crgE)) / 2 :=
    half_pos (lt_min hcN0 (lt_min hcrgW (lt_min hcrgQ hcrgE)))
  refine ⟨min γBW (min γBQ (min γBE (min γPS (min γL (min γ3 (min γD γS)))))),
    min cflatN (min crgW (min crgQ crgE)) / 2,
    lt_min hγBW (lt_min hγBQ (lt_min hγBE (lt_min hγPS (lt_min hγL (lt_min hγ3 (lt_min hγD hγS)))))),
    hcf, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hleW, hleQ, hleE, hlePS, hleL, hle3, hleD, hleS⟩ := hle
  intro h pflat M hM hrot
  have hh : ((blockLength κ γ : ℤ) : ℝ) = h := rfl
  have hW' := HW γ hγ hleW
  have hQ' := HQ γ hγ hleQ
  have hE' := HE γ hγ hleE
  have hS' := HS γ hγ hleS
  simp only [hh] at hW' hQ' hE' hS'
  obtain ⟨h4W, HWM⟩ := hW'
  obtain ⟨h4Q, HQM⟩ := hQ'
  obtain ⟨h4E, Cpγ, HEM⟩ := hE'
  -- the scale
  have hxpos : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := by
    by_contra hx
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hcrgW.le (not_lt.1 hx)]
  have hh0 : 0 < h := pos_of_mul_pos_right (qizero_pos_of_rpow_neg_half_pos hxpos) hγ.le
  have hpf : pflat = min cflatN (min crgW (min crgQ crgE)) / 2 * (γ * h) ^ (-(1 / 2 : ℝ)) := rfl
  have hlt : ∀ c : ℝ, min cflatN (min crgW (min crgQ crgE)) ≤ c → 0 < c →
      pflat < c * (γ * h) ^ (-(1 / 2 : ℝ)) := fun c hmc hc ↦ by
    rw [hpf]; exact mul_lt_mul_of_pos_right (by linarith) hxpos
  have hpfW := hlt crgW ((min_le_right _ _).trans (min_le_left _ _)) hcrgW
  have hpfQ := hlt crgQ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hcrgQ
  have hpfE := hlt crgE ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hcrgE
  have hpfN : pflat ≤ cflatN * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    rw [hpf]; exact mul_le_mul_of_nonneg_right (by linarith [min_le_left cflatN (min crgW (min crgQ crgE))]) hxpos.le
  -- the three families of statements
  obtain ⟨hA, hB, hC, -⟩ := HWM M hM hrot
  have hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x :=
    fun p hp hp' ↦ hA p hp (hp'.trans hpfW.le)
  have hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x :=
    fun q hq hq' ↦ hB q hq (by linarith)
  refine ⟨hξ, hμ, fun μ hμ' ↦ ?_⟩
  obtain ⟨e', he⟩ := exexist_unit_vec d hd
  obtain ⟨ξQ, μq, hξQ, hμQ, hupQ, -⟩ := HQM M hM hrot μ hμ' e' he
  obtain ⟨ξE, hEA, hconv, -, -, -⟩ := HEM M hM hrot
  obtain ⟨hPSD, -, -, -, -⟩ := HPS γ hγ hlePS M hM hrot μ hμ'
  -- the exponents are the real limits of *The intermittent field*
  have hexp : ∀ (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat), inviscidExponent M p (hξ p hp hp') = ξE p :=
    fun p hp hp' ↦ qizero_inviscidExponent_eq (hξ p hp hp') he (hEA e' he p hp (hp'.trans hpfE.le)).1
  have hexpQ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ξQ p = ξE p := fun p hp hp' ↦
    tendsto_nhds_unique (hξQ p hp (hp'.trans hpfQ.le)) (hEA e' he p hp (hp'.trans hpfE.le)).1
  have hdis : ∀ (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ pflat / 2),
      dissipationExponent M q (hμ q hq hq') = μq q := fun q hq hq' ↦
    qizero_dissipationExponent_eq (hμ q hq hq') hμ' (hμQ q hq (by linarith))
  have hrel : ∀ (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ pflat / 2),
      μq q = ξE (2 * q) - γ * q := fun q hq hq' ↦ by
    have h2q : 2 ≤ 2 * q := by linarith
    have h2q' : 2 * q ≤ pflat := by linarith
    rw [← hdis q hq hq', ← hexp (2 * q) h2q h2q']
    exact hC q hq (by linarith) _ _ (Classical.choose_spec (hμ q hq hq').exists)
      (Classical.choose_spec (hξ (2 * q) h2q h2q').exists)
  have hexpE : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → IsInviscidExponent M p (ξE p) := fun p hp hp' ↦ by
    rw [← hexp p hp hp']; exact Classical.choose_spec (hξ p hp hp').exists
  -- Step 2 at rational orders
  have hlow := HL γ hγ hleL M hM hrot μ hμ' e' he cn Cn C₁ (1 / h) pflat ξE hcn (by positivity) hexpE
    (fun η hη hη1 ↦ by
      obtain ⟨N₀, hN₀⟩ := (hS' η hη hη1).1
      exact ⟨N₀, fun M' hM' hrot' p hp hp' n hn N hN hl ↦
        hN₀ M' hM' hrot' e' he p hp (hp'.trans hpfN) n hn N hN hl⟩)
  -- Step 3
  have h3 := H3 γ hγ hle3 M hM hrot μ hμ' CD
    (fun N : ℕ ↦ c0 * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N)))) 2 (fun N hN ↦
      Eventually.of_forall fun ν ↦ by
        obtain ⟨G, hG1, hG2⟩ := HD γ hγ hleD { M with nu := ν.1, nu_pos := ν.2 } hM hrot (N : ℤ)
          (by exact_mod_cast hN)
        exact ⟨G, by simpa using hG1, fun ω hω y hy ξ _ ↦ by simpa using hG2 ω hω y hy ξ⟩)
  filter_upwards [hupQ, hlow, h3, hPSD] with ω hup hlo h3 hpsd
  intro p q hp hp' hq hq' ξ hξu hpos
  have hlowp : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → (ξE p : EReal) ≤ liminf (fun k : ℕ ↦ ENNReal.log
      (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := fun p hp hp' ↦
    qizero_liminf_spatial_real hpfE hconv (fun r hr2 hrp ↦ hlo r hr2 hrp ξ hξu hpos) hp hp'
  have hlim : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → Tendsto (fun k : ℕ ↦ ENNReal.log
      (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
        ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (ξE p : EReal)) := fun p hp hp' ↦
    tendsto_of_le_liminf_of_limsup_le (hlowp p hp hp') (by
      rw [← hexpQ p hp hp']
      exact qizero_limsup_spatial (by linarith) (fun ε hε ↦ (hup.1 p hp (hp'.trans hpfQ.le) ε hε)) hξu)
  refine ⟨by rw [hexp p hp hp']; exact hlim p hp hp', ?_⟩
  have h2q : 2 ≤ 2 * q := by linarith
  have h2q' : 2 * q ≤ pflat := by linarith
  have hq0 : 0 < q := by linarith
  have e : dissipationExponent M q (hμ q hq hq') = ξE (2 * q) + -(γ * q) := by
    rw [hdis q hq hq', hrel q hq hq']; ring
  rw [e]
  refine tendsto_of_le_liminf_of_limsup_le
    (qizero_liminf_dissipation hq0 hc0 hξu h3 (hlowp (2 * q) h2q h2q')) ?_
  have := qizero_limsup_dissipation (a := μq q) hq0 hpsd (fun ε hε ↦ hup.2 q hq (by linarith) ε hε) hξu
  rwa [hrel q hq hq', sub_eq_add_neg] at this

end

end QuenchedIntermittency
