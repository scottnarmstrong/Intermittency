module

public import QuenchedIntermittency.Separation.Background.Errors.Event
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import QuenchedIntermittency.Separation.Background.Errors.Indep
import QuenchedIntermittency.Separation.Background.Errors.Moment
import QuenchedIntermittency.Separation.Background.Prob.Weights
import QuenchedIntermittency.Common.LLL.Finite
import AnomalousScaling.Exports.CutoffP3
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The probability of the background event in Lemma 10.1

Markov's inequality and finite-range independence give the asymmetric Lovász
local lemma on finite scale intervals. Continuity from above removes the lower
cutoff, and intersecting with the almost sure convergence event preserves the bound.
The probability bound is stated for every probability measure `P ≪ M.P` under which the shells are
independent with the range of dependence of the model and the variables `Y_i` have mean at most `C`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal BigOperators

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

private theorem qibackB_markov (M : ABKModel d) {P : Measure (ℤ → ShellField d)} (n i : ℤ) {C T : ℝ}
    (hT : 1 ≤ T) (hTC : 8 * C * (8 / 7) ^ 4 ≤ T)
    (hmean : ∫⁻ ω, qibY M ω i ∂P ≤ ENNReal.ofReal C) :
    P {ω | ENNReal.ofReal (T / qibWeight n i) < qibY M ω i} ≤
      ENNReal.ofReal (qibWeight n i / 8 * (7 / 8) ^ 4) := by
  obtain ⟨hw, _⟩ := qibWeight_bounds n i
  have ht : 0 < T / qibWeight n i := div_pos (by linarith only [hT]) hw
  have hp := meas_ge_le_lintegral_div (μ := P) (qibY_measurable M i).aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal (T / qibWeight n i) < qibY M ω i} ⊆
      {ω | ENNReal.ofReal (T / qibWeight n i) ≤ qibY M ω i} := by
    intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact h.le
  refine (measure_mono hsub).trans (hp.trans ?_)
  refine (ENNReal.div_le_div_right hmean _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos ht]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ ht]
  have hC' : C ≤ (7 / 8 : ℝ) ^ 4 * T / 8 := by
    norm_num at hTC ⊢
    linarith only [hTC]
  convert hC' using 1
  field_simp [hw.ne']

private theorem qibackB_neighborCard (lo hi : ℤ) (i : ↥(Finset.Icc lo hi)) :
    ((Finset.univ : Finset ↥(Finset.Icc lo hi)).filter
      (fun j ↦ j ≠ i ∧ |(j : ℤ) - (i : ℤ)| < 3)).card ≤ 4 := by
  let S : Finset ℤ := {i.val - 2, i.val - 1, i.val + 1, i.val + 2}
  have hS : S.card ≤ 4 := by
    dsimp [S]
    calc
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ _ := Nat.succ_le_succ (Finset.card_insert_le _ _)
      _ ≤ 4 := Nat.succ_le_succ (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
  refine (Finset.card_le_card_of_injOn Subtype.val (t := S) ?_
    (Subtype.val_injective.injOn)).trans hS
  intro j hj
  have ⟨hne, habs⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
  have hne' : j.val ≠ i.val := fun h ↦ hne (Subtype.ext h)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  change j.val ∈ S
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem qibackB_finite (M : ABKModel d) {P : Measure (ℤ → ShellField d)}
    [IsProbabilityMeasure P]
    (hindep : ∀ i : ℤ,
      Indep (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω i) inferInstance)
        (⨆ j ∈ {j : ℤ | 3 ≤ |j - i|},
          MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω j) inferInstance) P)
    (n lo hi : ℤ) {C T : ℝ} (hT : 1 ≤ T) (hTC : 8 * C * (8 / 7) ^ 4 ≤ T)
    (hmean : ∀ i, ∫⁻ ω, qibY M ω i ∂P ≤ ENNReal.ofReal C) :
    ENNReal.ofReal (∏ i ∈ Finset.Icc lo hi, (1 - qibWeight n i / 8)) ≤
      P {ω | ∀ i ∈ Finset.Icc lo hi,
        qibY M ω i ≤ ENNReal.ofReal (T / qibWeight n i)} := by
  classical
  let I := Finset.Icc lo hi
  let A (i : I) := {ω : ℤ → ShellField d | ENNReal.ofReal (T / qibWeight n i) < qibY M ω i}
  let Γ (i : I) := Finset.univ.filter fun j ↦ j ≠ i ∧ |(j : ℤ) - (i : ℤ)| < 3
  let x (i : I) := qibWeight n i / 8
  have hA (i : I) : MeasurableSet (A i) := measurableSet_lt measurable_const (qibY_measurable M i)
  have hΓ (i : I) : i ∉ Γ i := by simp [Γ]
  have hx (i : I) : 0 ≤ x i ∧ x i < 1 := by
    obtain ⟨hw, hw1⟩ := qibWeight_bounds n i
    dsimp [x]
    constructor <;> linarith only [hw, hw1]
  have hA_comap (i : I) :
      MeasurableSet[MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω i) inferInstance]
        (A i) :=
    ⟨Set.Ioi _, measurableSet_Ioi, rfl⟩
  have hind (i : I) : Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom {s | ∃ j, j ∉ Γ i ∧ j ≠ i ∧ s = A j}) P := by
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (hindep i)
      (MeasurableSpace.generateFrom_le ?_)) (MeasurableSpace.generateFrom_le ?_)
    · rintro s (rfl : s = A i)
      exact hA_comap i
    · rintro _ ⟨j, hj, hji, rfl⟩
      have hfar : 3 ≤ |(j : ℤ) - (i : ℤ)| := le_of_not_gt fun h ↦ hj (by simp [Γ, hji, h])
      exact (le_iSup₂ (f := fun j (_ : j ∈ {j : ℤ | 3 ≤ |j - i.val|}) ↦
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω j) inferInstance)
        j.val hfar) _ (hA_comap j)
  have hP (i : I) : P (A i) ≤ ENNReal.ofReal (x i * ∏ j ∈ Γ i, (1 - x j)) := by
    refine (qibackB_markov M n (i : ℤ) hT hTC (hmean i)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod : (7 / 8 : ℝ) ^ 4 ≤ ∏ j ∈ Γ i, (1 - x j) := by
      calc
        _ ≤ (7 / 8 : ℝ) ^ (Γ i).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (qibackB_neighborCard lo hi i)
        _ = ∏ _j ∈ Γ i, (7 / 8 : ℝ) := by rw [Finset.prod_const]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ by
          dsimp [x]
          linarith only [(qibWeight_bounds n (j : ℤ)).2]
    exact mul_le_mul_of_nonneg_left hprod (hx i).1
  have hLL := QuenchedIntermittency.Common.qilll_finite P A hA Γ hΓ hind x hx hP
  rw [Finset.prod_coe_sort I (fun i ↦ 1 - qibWeight n i / 8)] at hLL
  rw [show (⋂ i, (A i)ᶜ) = {ω | ∀ i ∈ I, qibY M ω i ≤ ENNReal.ofReal (T / qibWeight n i)} by
    ext ω
    simp [A, not_lt]] at hLL
  exact hLL

private theorem qibackB_allScales (M : ABKModel d) {P : Measure (ℤ → ShellField d)}
    [IsProbabilityMeasure P]
    (hindep : ∀ i : ℤ,
      Indep (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω i) inferInstance)
        (⨆ j ∈ {j : ℤ | 3 ≤ |j - i|},
          MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ qibY M ω j) inferInstance) P)
    (n hi : ℤ) {C T p : ℝ} (hT : 1 ≤ T) (hTC : 8 * C * (8 / 7) ^ 4 ≤ T)
    (hmean : ∀ i, ∫⁻ ω, qibY M ω i ∂P ≤ ENNReal.ofReal C)
    (hprod : ∀ lo : ℤ, p ≤ ∏ i ∈ Finset.Icc lo hi, (1 - qibWeight n i / 8)) :
    ENNReal.ofReal p ≤ P {ω | ∀ i ≤ hi,
      qibY M ω i ≤ ENNReal.ofReal (T / qibWeight n i)} := by
  let G (q : ℕ) := {ω : ℤ → ShellField d | ∀ i ∈ Finset.Icc (hi - (q : ℤ)) hi,
    qibY M ω i ≤ ENNReal.ofReal (T / qibWeight n i)}
  have hG (q : ℕ) : MeasurableSet (G q) := by
    simp only [G, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : ℤ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (qibY_measurable M i) measurable_const
  have hanti : Antitone G := by
    intro q r hqr ω hω i hi'
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi'
    exact hω i (Finset.mem_Icc.mpr ⟨by omega, hu⟩)
  have heq : (⋂ q, G q) = {ω | ∀ i ≤ hi, qibY M ω i ≤ ENNReal.ofReal (T / qibWeight n i)} := by
    ext ω
    rw [Set.mem_iInter]
    constructor
    · intro hω i hi'
      exact hω (hi - i).toNat i (Finset.mem_Icc.mpr ⟨by omega, hi'⟩)
    · intro hω q i hi'
      exact hω i (Finset.mem_Icc.mp hi').2
  rw [← heq, hanti.measure_iInter (fun q ↦ (hG q).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun q ↦ (ENNReal.ofReal_le_ofReal (hprod (hi - (q : ℤ)))).trans
    (qibackB_finite M hindep n (hi - (q : ℤ)) hi hT hTC hmean)

/-- The event of the local lemma is measurable. -/
theorem qibackB_measurableSet_event (M : ABKModel d) (T : ℝ) (n hi : ℤ) :
    MeasurableSet {ω : ℤ → ShellField d |
      Cutoff.LowerTailGood ω ∧ ∀ i ≤ hi, QibYBound M ω T n i} := by
  have h : MeasurableSet {ω : ℤ → ShellField d | ∀ i ≤ hi, QibYBound M ω T n i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : ℤ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (qibY_measurable M i) measurable_const
  exact (Cutoff.measurableSet_lowerTailGoodSet d).inter h

/-- **(Lemma 10.1 for other laws.)** There are `B` and `T`, depending only on `d` and `C`, such that
the background event has probability at least `exp (-B (m - n + 1))` under every probability measure
`P ≪ M.P` under which the shells are independent, each with range of dependence `√d 3^k`, and the
means of the variables `Y_i` are at most `C`. -/
theorem qibackB_event_of_law (d : ℕ) [NeZero d] (C : ℝ) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ (M : ABKModel d) (P : Measure (ℤ → ShellField d))
      [IsProbabilityMeasure P], P ≪ M.P.toMeasure →
      iIndepFun (fun (k : ℤ) (ω : ℤ → ShellField d) ↦ ω k) P →
      (∀ (k : ℤ) (U V : Set (Vec d)), MeasurableSet U → MeasurableSet V →
        (∀ x ∈ U, ∀ y ∈ V, Real.sqrt d * (3 : ℝ) ^ k ≤ ‖x - y‖) →
        Indep ((ShellField.lihLocalSigma U).comap fun ω : ℤ → ShellField d ↦ ω k)
          ((ShellField.lihLocalSigma V).comap fun ω : ℤ → ShellField d ↦ ω k) P) →
      (∀ i : ℤ, ∫⁻ ω, qibY M ω i ∂P ≤ ENNReal.ofReal C) →
      ∀ n m : ℤ, n ≤ m → ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤
        P {ω | Cutoff.LowerTailGood ω ∧ ∀ i ≤ m + qibDs d, QibYBound M ω T n i} := by
  obtain ⟨B, hB, hprod⟩ := qibackB_weightProduct (qibDs d) (by unfold qibDs; positivity)
  let T := max 1 (8 * C * (8 / 7) ^ 4)
  refine ⟨B, T, hB, le_max_left _ _, ?_⟩
  intro M P _ hP hind hrange hmean n m hnm
  have hgood : ∀ᵐ ω ∂P, ω ∈ Cutoff.lowerTailGoodSet d := hP.ae_le (Cutoff.ae_lowerTailGood M)
  change _ ≤ P (Cutoff.lowerTailGoodSet d ∩
    {ω : ℤ → ShellField d | ∀ i ≤ m + qibDs d, QibYBound M ω T n i})
  rw [Measure.measure_inter_eq_of_ae hgood]
  refine (qibackB_allScales M (qibY_indep_of_law M hP hind hrange) n (m + qibDs d)
    (le_max_left _ _) (le_max_right _ _) hmean fun lo ↦ hprod lo n m hnm).trans
    (measure_mono fun ω hω i hi ↦ ?_)
  have h := hω i hi
  rwa [qibWeight, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul] at h

/-- **(Lemma 10.1.)** The measurable background event has probability at least
`exp (-B (m - n + 1))`. The lower tails converge locally uniformly there, and the centered errors
and the normalized shell sizes satisfy the two bounds of Lemma 10.1. The same event retains the
bounds on the auxiliary variables at threshold `T`. The convergence condition uses AZ’s
`Cutoff.LowerTailGood`. -/
theorem qibackB_event (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ B γ₁ T : ℝ, 1 ≤ B ∧ 0 < γ₁ ∧ 1 ≤ T ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
      ∀ n m : ℤ, n ≤ m → ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
        ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤ M.P.toMeasure G ∧
        ∀ ω ∈ G, Cutoff.LowerTailGood ω ∧
          (∀ r : ℤ, n ≤ r → r ≤ m →
            homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤ B * Real.sqrt γ) ∧
          (∀ k : ℤ, n ≤ k → k ≤ m → countShellSup γ k (cube 0 k) (ω k) ≤ ENNReal.ofReal B) ∧
          (∀ i ≤ m + qibDs d, QibYBound M ω T n i) := by
  obtain ⟨C, γ₂, _, hγ₂, hmean⟩ := qibackA_moment d cstar hcstar
  obtain ⟨B₁, T, _, hT, hprob⟩ := qibackB_event_of_law d C
  obtain ⟨B₀, γ₀, hB₀, hγ₀, herrors⟩ := qibackA_event d hd cstar hcstar T hT
  refine ⟨max B₀ B₁, min γ₀ γ₂, T, hB₀.trans (le_max_left _ _), lt_min hγ₀ hγ₂, hT, ?_⟩
  intro γ M hM hR hγ n m hnm
  refine ⟨_, qibackB_measurableSet_event M T n (m + qibDs d), ?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (hprob M M.P.toMeasure Measure.AbsolutelyContinuous.rfl M.shellPrefix.independent
        (qib_shell_range M) (hmean γ M hM hR (hγ.trans (min_le_right _ _))) n m hnm)
    have hmn : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right B₀ B₁)) (by linarith only [hmn])
  · rintro ω ⟨hω, hY⟩
    obtain ⟨herr, hsize⟩ := herrors γ M hM (hγ.trans (min_le_left _ _)) ω hω n m hnm hY
    exact ⟨hω, fun r hnr hrm ↦ (herr r hnr hrm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
      fun k hnk hkm ↦ (hsize k hnk hkm).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), hY⟩

end QuenchedIntermittency.Separation
