module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.RelativeLemma
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.RootVariables
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.BlockScales
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.GoodSample
import IntermittentField.Exponents.Maximal.Sigma
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Likelihood
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.BlockSize

/-! # The probability of the good event for the sample and its copy

Section 11, Step 6g, (e.ord6.prob) (`12-order.tex:381–385`), centred at `0`. The event `𝖠 = 𝖦(ω') ∩ 𝖧(ω')`,
that the bounds of Steps 6c–6d and the bound of the likelihood hold for `ω'`, and the event
`𝖥_o = 𝖳ᶜ ∩ {Σ ≤ 100}` of the copy `ω` occur together with probability at least `(1/4) exp (-3δ(s + C_g))`,
`s = -l`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted QuenchedIntermittency.Separation
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

/-- The union bound of (e.ord6.prob). -/
private theorem real_inter_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y T S : Set Ω} {h : ℝ} (hY : μ.real Yᶜ ≤ h) (hT : μ.real (X ∩ T) ≤ 1 / 50 * μ.real X)
    (hS : μ.real (S ∩ X) ≤ 72 / 100 ^ 2 * μ.real X) :
    (1 - 1 / 50 - 72 / 100 ^ 2) * μ.real X - h ≤ μ.real ((X ∩ Y) ∩ (Tᶜ ∩ Sᶜ)) := by
  have h1 : X ⊆ (((X ∩ Y) ∩ (Tᶜ ∩ Sᶜ)) ∪ Yᶜ) ∪ ((X ∩ T) ∪ (S ∩ X)) := by
    intro x hx
    by_cases h1 : x ∈ Y <;> by_cases h2 : x ∈ T <;> by_cases h3 : x ∈ S <;> simp [hx, h1, h2, h3]
  have h2 := (measureReal_mono (μ := μ) h1).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  linarith only [h2, hY, hT, hS]

variable {d : ℕ} [NeZero d]

/-- The likelihood `Λ_tot = ∑ (K X_k - Λ_r(K))` is at most its mean plus `δ` per active shell. -/
@[expose] def likelihoodEvent (M : ABKModel d) (cstar : ℝ) (r : ℕ) (I : Finset ℤ) (K δ : ℝ) :
    Set (ℤ → ShellField d) :=
  let L := cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure
  {ω | ∑ k ∈ I, (K * shellStrain cstar M.gamma r 0 k (ω k) - L K) ≤
    (K * deriv L K - L K + δ) * I.card}

theorem measurableSet_likelihoodEvent (M : ABKModel d) (cstar : ℝ) (r : ℕ) (I : Finset ℤ)
    (K δ : ℝ) : MeasurableSet (likelihoodEvent M cstar r I K δ) :=
  measurableSet_le (Finset.measurable_fun_sum _ fun k _ ↦ (((measurable_shellStrain cstar M.gamma r 0
    k).comp (measurable_pi_apply k)).const_mul K).sub_const _) measurable_const

/-- The event `𝖥_o = 𝖳ᶜ ∩ {Σ ≤ 100}` of the copy. -/
@[expose] def copyGoodEvent (M : ABKModel d) (jd : ℕ) (l : ℤ) (t : ℝ)
    (Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞) : Set (ℤ → ShellField d) :=
  (farEvent M jd l t)ᶜ ∩ {ω | ∑ i, Ξ i ω ≤ 100}

/-- `𝖥_o` belongs to the outside σ-algebra of the window. -/
theorem measurableSet_copyGoodEvent (M : ABKModel d) (jd : ℕ) (l : ℤ) (t : ℝ)
    {Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : ∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) :
    MeasurableSet[outsideSigma M (baseWindow d l)] (copyGoodEvent M jd l t Ξ) := by
  have h1 := measurableSet_farEvent_outsideSigma M jd l t
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M (baseWindow d l)
  exact h1.compl.inter (measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦ hΞ i)
    measurable_const)

/-- (e.ord6.prob) before the choice of the constants: if the event `Good` of `ω'` satisfies the relative
bound with the far errors of the copy, then `𝖠 ∩ 𝖥_o` has probability at least
`(1 - 1/50 - 72/100²) P_K[Good] - P_K[𝖧ᶜ]`. -/
theorem tiltCopyLaw_good_ge (M : ABKModel d) (cstar : ℝ) (r : ℕ) {I : Finset ℤ} (K : ℝ) {jd : ℕ}
    {l : ℤ} (hI : ∀ k ∈ I, l < k) [IsProbabilityMeasure (shellTilt M cstar r 0 I K)] (t : ℝ)
    {Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞} (hΞ : ∀ i, AEMeasurable (Ξ i) M.P.toMeasure)
    (h8 : ∀ i, ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
        (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8)
    {Good H : Set (ℤ → ShellField d)} (hG : MeasurableSet Good) (hH : MeasurableSet H)
    (hT : tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
        (Prod.fst ⁻¹' Good ∩ Prod.snd ⁻¹' farEvent M jd l t) ≤
      ENNReal.ofReal (1 / 50) * shellTilt M cstar r 0 I K Good) :
    (1 - 1 / 50 - 72 / 100 ^ 2) * (shellTilt M cstar r 0 I K).real Good -
        (shellTilt M cstar r 0 I K).real Hᶜ ≤
      (tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))).real
        (Prod.fst ⁻¹' (Good ∩ H) ∩ Prod.snd ⁻¹' copyGoodEvent M jd l t Ξ) := by
  have hfst := tiltCopyLaw_map_fst M cstar r 0 K (cube (0 : Vec d) (l + jd)) hI
  have hμp := isProbabilityMeasure_tiltCopyLaw M cstar r 0 K (cube (0 : Vec d) (l + jd)) hI
  have hS := tiltCopyLaw_rootSum_gt_le M cstar r 0 K (cube (0 : Vec d) (l + jd)) hI hΞ h8 hG
  set Q := shellTilt M cstar r 0 I K with hQ
  set μ := tiltCopyLaw M cstar r 0 I K l (cube (0 : Vec d) (l + jd)) with hμ
  have hm {E : Set (ℤ → ShellField d)} (hE : MeasurableSet E) : μ.real (Prod.fst ⁻¹' E) = Q.real E := by
    rw [← hfst, map_measureReal_apply measurable_fst hE]
  have hreal {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))} {c : ℝ} (hc : 0 ≤ c)
      (h : μ E ≤ ENNReal.ofReal c * Q Good) : μ.real E ≤ c * μ.real (Prod.fst ⁻¹' Good) := by
    rw [hm hG]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      h).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    rfl
  have h := real_inter_ge μ (X := Prod.fst ⁻¹' Good) (Y := Prod.fst ⁻¹' H)
    (T := Prod.snd ⁻¹' farEvent M jd l t) (S := {q | 100 < ∑ i, Ξ i q.2}) (h := Q.real Hᶜ)
    (by rw [← Set.preimage_compl, hm hH.compl]) (hreal (by norm_num) hT) (hreal (by norm_num) hS)
  rw [hm hG] at h
  refine h.trans_eq (congrArg μ.real ?_)
  ext q
  simp [copyGoodEvent]

end QuenchedIntermittency.OrderLowerCopy
