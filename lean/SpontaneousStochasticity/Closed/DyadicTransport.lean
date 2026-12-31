module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Closed.Oscillation
import SpontaneousStochasticity.Closed.Transport
import SpontaneousStochasticity.Closed.UnitDyadic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# The transported dyadic bound

Scaling the cube, viscosity, discounts and data transports the side-three
estimate to the cube of side 3^M. The signed transported sample has the
same law.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces.Strongrate
open MeasureTheory Resolvent Scale Set
open scoped ENNReal BigOperators

/-- The expected dyadic oscillation at any translated triadic scale.
The hypotheses are the statements l.holder.moments and l.strong.rate. -/
theorem closedCubeDyadic_cond (h_holder : holderMomentsStmt) (h_strong : strongRateStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ κ : ℝ, Interfaces.Common.isResolventRateExponent d cstar κ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
    ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ γ₀)
      (M : ℤ) (k : ℕ) (lam : Ioi (0 : ℝ)) (l : Fin k → Ioi (0 : ℝ)),
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          ∀ z : Vec d,
            let r := (3 : ℝ) ^ M
            let Q := openCube z r
            ∀ (adjoint : Bool) (f : KilledBoundedLoad Q) (g : Fin k → KilledBoundedLoad Q)
              (a : ℝ) (_ha : 0 < a), a ≤ (3 : ℝ) ^ (γ * ((M : ℝ) - 1)) →
              let V (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
                killedIteratedResolventRepOnSamples hd ⟨hγ, hsmall.trans hcap⟩
                  (if adjoint then ShellField.negateSequence j else j)
                  z (zpow_pos zero_lt_three M) nu lam f (List.ofFn fun i => (l i, g i))
              let O (j : ShellSequence d) := ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
                ⨆ (_ : (mu : ℝ) ∈ Icc (a / 2) a), ⨆ (_ : (nu : ℝ) ∈ Icc (a / 2) a),
                ⨆ x : closure Q, ENNReal.ofReal |V mu j x - V nu j x|
              Measurable O ∧
                (∫⁻ j, O j ∂P.toMeasure) ≤
                  ENNReal.ofReal (C * a ^ (strongRateExponent d κ / (2 * ((d : ℝ) + 1)))) *
                    (eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k,
                      eLpNorm (g i).1 ∞ (volume.restrict Q)) := by
  intro κ hκ
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let β := strongRateExponent d κ / (2 * ((d : ℝ) + 1))
  obtain ⟨γ₀, hγ₀, hcap, hUnit⟩ := closedUnitDyadic_cond h_holder h_strong d cstar hd hcstar κ hκ
  refine ⟨γ₀, hγ₀, hcap, ?_⟩
  intro γ hγ hsmall M k lam l
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hγ, hsmall.trans hcap⟩
  let m := M - 1
  let s := (3 : ℝ) ^ m
  have hs : 0 < s := zpow_pos zero_lt_three _
  let b := (3 : ℝ) ^ (-γ * (m : ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos zero_lt_three _
  let t := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos zero_lt_three _
  let w := (3 : ℝ) ^ ((2 - γ) * (m : ℝ) * ((k + 1 : ℕ) : ℝ))
  have hw : 0 < w := Real.rpow_pos_of_pos zero_lt_three _
  let D (l : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨t * l, mul_pos ht l.property⟩
  let N (nu : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨b * nu, mul_pos hb nu.property⟩
  obtain ⟨C, hC, hU⟩ := hUnit γ hγ hsmall k (D lam) (fun i => D (l i))
  refine ⟨w * C * b ^ β, mul_pos (mul_pos hw hC) (Real.rpow_pos_of_pos hb _), ?_⟩
  intro P hP z r Q adjoint f g a ha ha₁ V O
  let hr : 0 < r := zpow_pos zero_lt_three M
  let μ := P.toMeasure
  let tail := List.ofFn fun i => (l i, g i)
  let c' : Vec d := s⁻¹ • (z - z)
  let r' := r / s
  let hr' : 0 < r' := div_pos hr hs
  have hc' : c' = 0 := by simp only [c', sub_self, smul_zero]
  have hr₃ : r' = 3 := by
    change (3 : ℝ) ^ M / (3 : ℝ) ^ (M - 1) = 3
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), show M - (M - 1) = 1 by omega, zpow_one]
  let Q' := openCube c' r'
  let a' := b * a
  have ha' : 0 < a' := mul_pos hb ha
  have ha₁' : a' ≤ 1 := by
    have hb' : b = ((3 : ℝ) ^ (γ * ((M : ℝ) - 1)))⁻¹ := by
      dsimp only [b, m]
      rw [Int.cast_sub, Int.cast_one, neg_mul, Real.rpow_neg (by norm_num)]
    change b * a ≤ 1
    rw [hb', ← div_eq_inv_mul, div_le_one (Real.rpow_pos_of_pos zero_lt_three _)]
    exact ha₁
  have hU' (c : Vec d) (R : ℝ) (hR : 0 < R) (hc : c = 0) (hR₃ : R = 3)
      (f' : KilledBoundedLoad (openCube c R)) (g' : Fin k → KilledBoundedLoad (openCube c R)) :
      let V' (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
        killedIteratedResolventRepOnSamples hd hg j c hR nu (D lam) f'
          (List.ofFn fun i => (D (l i), g' i))
      let O' (j : ShellSequence d) := ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
        ⨆ (_ : (mu : ℝ) ∈ Icc (a' / 2) a'), ⨆ (_ : (nu : ℝ) ∈ Icc (a' / 2) a'),
        ⨆ x : closure (openCube c R), ENNReal.ofReal |V' mu j x - V' nu j x|
      Measurable O' ∧
        (∫⁻ j, O' j ∂μ) ≤ ENNReal.ofReal (C * a' ^ β) *
          (eLpNorm f'.1 ∞ (volume.restrict (openCube c R)) * ∏ i : Fin k,
            eLpNorm (g' i).1 ∞ (volume.restrict (openCube c R))) := by
    subst c
    subst R
    exact hU P hP false f' g' a' ha' ha₁'
  let F' := affineCubePullbackLoad z z r hs f
  let G' (i : Fin k) := affineCubePullbackLoad z z r hs (g i)
  let V' (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
    killedIteratedResolventRepOnSamples hd hg j c' hr' nu (D lam) F'
      (List.ofFn fun i => (D (l i), G' i))
  let O' (j : ShellSequence d) := ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
    ⨆ (_ : (mu : ℝ) ∈ Icc (a' / 2) a'), ⨆ (_ : (nu : ℝ) ∈ Icc (a' / 2) a'),
    ⨆ x : closure Q', ENNReal.ofReal |V' mu j x - V' nu j x|
  have hU'' : Measurable O' ∧
      (∫⁻ j, O' j ∂μ) ≤ ENNReal.ofReal (C * a' ^ β) *
        (eLpNorm F'.1 ∞ (volume.restrict Q') * ∏ i : Fin k,
          eLpNorm (G' i).1 ∞ (volume.restrict Q')) :=
    hU' c' r' hr' hc' hr₃ F' G'
  let J (j : ShellSequence d) := if adjoint then ShellField.negateSequence j else j
  let Z := Shell.dilate γ m ∘ ShellField.translateSequence z ∘ J
  have hJ : MeasurePreserving J μ μ := by
    cases adjoint
    · exact MeasurePreserving.id _
    · exact Shell.measurePreserving_negate hP
  have hZ : MeasurePreserving Z μ μ := (closedCube_transport_measurePreserving hP z M).comp hJ
  refine ⟨closedCubeOscillation_measurable hd hg z hr lam f tail adjoint a, ?_⟩
  have hpoint (j : ShellSequence d) : O j ≤ ENNReal.ofReal w * O' (Z j) := by
    classical
    by_cases hj : J j ∈ OmegaReg d γ
    · let j₀ : OmegaReg d γ := ⟨J j, hj⟩
      let j₁ := Gauge.dilateOmegaReg m (Gauge.translateOmegaReg z j₀)
      have hZ₁ : Z j = j₁.1 := rfl
      have hEval (nu : Ioi (0 : ℝ)) (y : closure Q') :
          V nu j (affineClosedCubeMap z z r hs y) = w * V' (N nu) (Z j) y := by
        have h := closedCube_transport hd hg j₀ false z M nu lam f tail y
        simpa only [V, V', ← show j₀.1 = (if adjoint then ShellField.negateSequence j else j) from rfl,
          killedIteratedResolventRepOnSamples, killedExtendRegular, dite_eq_left j₀.2,
          hZ₁, dite_eq_left j₁.2, Bool.false_eq_true, ite_false, tail, List.length_ofFn,
          List.map_ofFn, Function.comp_apply, w, m, D, N, c', r', F', G', r, s, t, b] using! h
      have hN (nu : Ioi (0 : ℝ)) (h : (nu : ℝ) ∈ Icc (a / 2) a) :
          (N nu : ℝ) ∈ Icc (a' / 2) a' := by
        change b * a / 2 ≤ b * (nu : ℝ) ∧ b * (nu : ℝ) ≤ b * a
        exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.1 hb.le,
          mul_le_mul_of_nonneg_left h.2 hb.le⟩
      change (⨆ _, _) ≤ _
      refine iSup_le fun mu => iSup_le fun nu => iSup_le fun hmu => iSup_le fun hnu =>
        iSup_le fun x => ?_
      obtain ⟨y, rfl⟩ := closedCube_affine_surjective z z r hs x
      rw [hEval, hEval, ← mul_sub, abs_mul, abs_of_pos hw, ENNReal.ofReal_mul hw.le]
      apply mul_le_mul' le_rfl
      exact le_iSup_of_le (N mu) (le_iSup_of_le (N nu) (le_iSup_of_le (hN mu hmu)
        (le_iSup_of_le (hN nu hnu) (le_iSup (fun x => ENNReal.ofReal
          |V' (N mu) (Z j) x - V' (N nu) (Z j) x|) y))))
    · have hEval (nu) (x : closure Q) : V nu j x = 0 := by
        simp only [V, killedIteratedResolventRepOnSamples, killedExtendRegular, ← show
          J j = (if adjoint then ShellField.negateSequence j else j) from rfl, dite_eq_right hj]
      simp [O, hEval]
  apply (lintegral_mono hpoint).trans
  have he : (∫⁻ j, ENNReal.ofReal w * O' (Z j) ∂μ) =
      ENNReal.ofReal w * ∫⁻ j, O' j ∂μ := by
    change (∫⁻ j, ENNReal.ofReal w * (O' ∘ Z) j ∂μ) = _
    rw [lintegral_const_mul _ (hU''.1.comp hZ.measurable)]
    exact congrArg (ENNReal.ofReal w * ·) (hZ.lintegral_comp hU''.1)
  rw [he]
  have hF := closedCube_pullback_eLpNorm_top_le z z r hs f
  have hG := Finset.prod_le_prod (fun i (_ : i ∈ Finset.univ) =>
    closedCube_pullback_eLpNorm_top_le z z r hs (g i))
  apply (mul_le_mul' le_rfl (hU''.2.trans (mul_le_mul' le_rfl (mul_le_mul' hF hG)))).trans_eq
  change _ = ENNReal.ofReal (w * C * b ^ β * a ^ β) *
    (eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k, eLpNorm (g i).1 ∞ (volume.restrict Q))
  rw [ENNReal.ofReal_mul (q := a ^ β) (by positivity),
    ENNReal.ofReal_mul (q := b ^ β) (by positivity),
    ENNReal.ofReal_mul (p := w) hw.le, ENNReal.ofReal_mul (p := C) hC.le]
  have haE : ENNReal.ofReal (a' ^ β) = ENNReal.ofReal (b ^ β) * ENNReal.ofReal (a ^ β) := by
    dsimp only [a']
    rw [Real.mul_rpow hb.le ha.le, ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
  rw [haE]
  ac_rfl

end SpontaneousStochasticity.Closed
