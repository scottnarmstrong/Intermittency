module

import AnomalousScaling.Ext.Roots.LowOrderProfile
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Root.CountBC.Exponent
import AnomalousScaling.Root.CountA.Heredity
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Root.CountBC.Range
import AnomalousScaling.Constants.Order.Arithmetic
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# Terminal cutoff

AZ Lemma l.root.count(b), sections/07-root.tex:152–156 and 422–432.
The expansion norm of the surcharge is bounded at every finite order.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

private noncomputable def indexExpansion {Ω Atom : Type*} {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
    {error : Atom × ℕ → Ω → ℝ≥0∞} (j : PureIndex Atom) :
    Expansion (m := m) Unit μ outside countExp error (j.eval countExp error) where
  coeff _ _ := 1
  measurable_coeff _ := measurable_const
  index _ := j
  dominates := ae_of_all _ fun ω ↦ by simp

/-- Terminal cutoff at a pair of successive windows (AZ 07:152–156). -/
theorem exists_count_terminal_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∀ {s₀ Estar : ℝ} {N D : ℕ},
        (Nstar : ℝ) * astar * CX ≤ Estar →
        Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
        max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
        N ≤ D →
      ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Ct : ℝ, 1 ≤ Ct →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ}, IsMarkedScales h T →
          ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
          V₁.centre ∈ cube V₀.centre (V₀.scale - 2) →
          let g := V₀.scale - V₁.scale
          (h : ℤ) ≤ g → g ≤ (Nstar : ℤ) * h →
          ∀ {cutoff : ℤ}, V₀.scale ≤ cutoff →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          let σ := sigmaBar M
          let rs := rStar cT cstar γ h
          let A := (a : ℝ) * CX
          let Υ := fun ω ↦ ENNReal.ofReal
            (if ENNReal.ofReal (cε * ε₀) < canonicalError M.nu γ σ V₁ V₀.scale .plus (1 / 32) 0 ω
              then Real.exp (A * (g : ℝ)) - 1 else 0)
          ∃ O : (ℤ → ShellField d) → ℝ,
            Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ cutoff] O ∧
            (∀ ω, 0 ≤ O ω) ∧
            eLpNorm (fun ω ↦ Real.exp (A * O ω)) (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 * Real.exp A) ∧
            (∀ ω, Υ ω ≤ ENNReal.ofReal (Real.exp ((Nstar : ℝ) * astar * CX * h))) ∧
            let RHS := fun ω ↦ (1 + Υ ω) * (ENNReal.ofReal (Real.exp (A * O ω)) +
              ENNReal.ofReal (Real.exp (A * (O ω - δcnt * (g : ℝ)))) *
                rootCountExp M.nu σ CX δcnt ε₀ h T V₁ V₀.scale ω ^ a)
            (∀ᵐ ω ∂completedLaw M, rootCountExp M.nu σ CX δcnt ε₀ h T V₀ cutoff ω ^ a ≤ RHS ω) ∧
            ∃ (ι ι' : Type) (hι : Countable ι) (hι' : Countable ι'),
              let : Countable ι := hι
              let : Countable ι' := hι'
              ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V₁ V₀.scale s₀ rs ι Υ,
                (∀ i, (E.index i).Admissible N 0 ∧ (E.index i).factors.length = N) ∧
                (∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
                  E.norm CX (radiusProfile Ct p γ rs) q ≤ ENNReal.ofReal (γ ^ 10)) ∧
                ∃ F : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V₁ V₀.scale s₀ rs ι' RHS,
                  ∀ i, (F.index i).Admissible D astar := by
  obtain ⟨cε, hcε, hheredity⟩ := exists_count_heredity_of_one_le d hd hc
  refine ⟨cε, hcε, ?_⟩
  intro κ hκ ε₀ δcnt CX hε hδ hCX Nstar astar Ccircle hcircle s₀ Estar N D hCap hNs hN4 hND cT hcT Ct hCt
  obtain ⟨cRange, hcRange, hheredity⟩ := hheredity hκ hε hδ hCX Nstar astar Ccircle hcircle
  let t := cε * ε₀
  have ht : 0 < t := mul_pos hcε.1 hε.1
  let K := max 1 (4 * Ct / t)
  have hK : 1 ≤ K := le_max_left _ _
  have hN10 : Estar * κ / Real.log 3 + 10 < (N : ℝ) / 4 := by
    linarith only [(le_max_left _ _).trans_lt hN4]
  obtain ⟨γR, hγR, _, hrare⟩ :=
    Constants.exists_threshold_rare_power hκ.1 (zero_lt_one.trans_le hK) hN10
  obtain ⟨γP, hγP, hprofile⟩ := tProfile_rStar_le_of_one_le hκ.1 hc.1
  refine ⟨cRange, hcRange, fun c hc' ↦ ?_⟩
  obtain ⟨γH, hγH, hheredity⟩ := hheredity c hc'
  refine ⟨min γH (min γR γP), ⟨lt_min hγH.1 (lt_min hγR hγP),
    (min_le_left ..).trans hγH.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh T hT V₀ V₁ hR hT₀ hT₁ hy g hgap hspan cutoff hcutoff a ha q hq hq'
  have hrH : (γ, p) ∈ pressureRange κ c γH :=
    ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩
  obtain ⟨O, hOm, hO₀, hOn, hstep⟩ :=
    hheredity hrH M hM hrot hh hT hR hT₀ hT₁ hy hgap hspan hcutoff ha hq hq'
  intro σ rs A Υ
  have hg : (0 : ℝ) ≤ g := by exact_mod_cast (show 0 ≤ g by omega)
  let Eal := (Nstar : ℝ) * astar * CX
  have hEal : 0 ≤ Eal := by dsimp only [Eal]; positivity
  have hΥ ω : Υ ω ≤ ENNReal.ofReal (Real.exp (Eal * h)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    split
    · refine (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr ?_)
      have hg' : (g : ℝ) ≤ (Nstar : ℝ) * h := by exact_mod_cast hspan
      have ha' : (a : ℝ) ≤ astar := by exact_mod_cast ha
      calc A * (g : ℝ) ≤ ((astar : ℝ) * CX) * ((Nstar : ℝ) * h) := by
            dsimp only [A]
            gcongr
        _ = _ := by dsimp only [Eal]; ring
    · exact Real.exp_nonneg _
  refine ⟨O, hOm, hO₀, hOn, hΥ, ?_⟩
  intro RHS
  refine ⟨?_, ?_⟩
  · have hs : ∀ᵐ ω ∂completedLaw M, _ := hstep
    filter_upwards [hs] with ω hw
    exact countExponential_step (zero_le_one.trans hCX) (hO₀ ω) hg hδ.1.le a _ hw
  · let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T V₁ V₀.scale
    let err := rootError M.nu γ σ V₁ V₀.scale s₀ rs
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    let μ := completedLaw M
    let out := outsideSigma M V₁
    let Y := err (((.plus, false), 0) : RootAtom × ℕ)
    let j : PureIndex RootAtom := ⟨0, List.replicate N ((.plus, false), 0)⟩
    let B := Real.exp (Eal * h) * (t ^ N)⁻¹
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    let E : Expansion Unit μ out cnt err Υ :=
      ⟨fun _ _ ↦ ENNReal.ofReal B, fun _ ↦ measurable_const, fun _ ↦ j, ae_of_all _ fun ω ↦ by
        rw [tsum_fintype, Fintype.sum_unique]
        by_cases hb : ENNReal.ofReal t < canonicalError M.nu γ σ V₁ V₀.scale .plus (1 / 32) 0 ω
        · have hbY : ENNReal.ofReal t ≤ Y ω := hb.le.trans (by
            simpa [Y, err, rootError] using canonicalError_mono_radius M.nu γ σ V₁ V₀.scale
              .plus (1 / 32) (show 0 ≤ rs by have hcT₀ := hcT.1; dsimp only [rs, rStar]; positivity) ω)
          have he : ENNReal.ofReal (Real.exp (Eal * h)) = ENNReal.ofReal B * ENNReal.ofReal t ^ N := by
            rw [← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul hB]
            dsimp only [B]
            rw [inv_mul_cancel_right₀ (pow_ne_zero _ ht.ne')]
          simp only [j, PureIndex.eval, pow_zero, List.map_replicate, List.prod_replicate, one_mul]
          exact (hΥ ω).trans (he.le.trans (mul_le_mul' le_rfl (pow_le_pow_left' hbY N)))
        · change ENNReal.ofReal (if ENNReal.ofReal t <
              canonicalError M.nu γ σ V₁ V₀.scale .plus (1 / 32) 0 ω
              then Real.exp (A * (g : ℝ)) - 1 else 0) ≤ _
          rw [ite_eq_right hb, ENNReal.ofReal_zero]
          exact zero_le⟩
    have hE (i : Unit) : (E.index i).Admissible N 0 ∧ (E.index i).factors.length = N := by
      simp only [E, j, PureIndex.Admissible, List.length_replicate, le_refl, true_and, and_true]
      intro k hk
      exact congrArg Prod.snd (List.eq_of_mem_replicate hk)
    have hEn : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        E.norm CX (radiusProfile Ct p γ rs) q ≤ ENNReal.ofReal (γ ^ 10) := by
      intro q' hq₁ _
      change (∑' _ : Unit, j.profile CX (radiusProfile Ct p γ rs) *
        eLpNorm (fun _ : ℤ → ShellField d ↦ ENNReal.ofReal B) q' μ) ≤ _
      rw [tsum_fintype, Fintype.sum_unique,
        eLpNorm_const _ (zero_lt_one.trans_le hq₁).ne' (NeZero.ne (completedLaw M))]
      simp only [enorm_eq_self, measure_univ, ENNReal.one_rpow, mul_one]
      have hp := hprofile γ hr.1 (hr.2.1.trans ((min_le_right ..).trans (min_le_right ..)))
        h hh cT hcT.1.le hcT.2 Ct p (zero_le_one.trans hCt) hr.2.2.1
      have hγ : 0 < γ := hr.1
      have hγ256 := hr.2.1.trans ((min_le_left ..).trans hγH.2)
      have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
      have hh4 := Range.four_le_block_length hγ hγ256 hκ.1 hh
      have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      have hc1 := hc'.2.trans hcRange.2
      have hpγ := count_gamma_mul_p_le_of_one_le hr hc'.1.le hc1 hh (by omega)
      have hsp : Real.sqrt (p * γ) ≤ γ ^ (1 / 4 : ℝ) := by
        refine (Real.sqrt_le_sqrt hpγ).trans_eq ?_
        rw [Real.sqrt_eq_rpow γ, Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]
        norm_num
      have hEcap : Real.exp (Eal * h) ≤
          Real.exp Estar * γ ^ (-Estar * κ / Real.log 3) := by
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCap (Nat.cast_nonneg h))).trans ?_
        exact Range.exp_mul_block_length_le hγ hγ1 hh (hEal.trans hCap)
      have hnorm : (tProfile Ct p γ rs / t) ^ N ≤
          K ^ N * γ ^ ((N : ℝ) / 4) := by
        have hle : tProfile Ct p γ rs / t ≤ K * γ ^ (1 / 4 : ℝ) := by
          calc
            _ ≤ (4 * Ct) * Real.sqrt (p * γ) / t :=
              div_le_div_of_nonneg_right hp ht.le
            _ = (4 * Ct / t) * Real.sqrt (p * γ) := by ring
            _ ≤ _ := mul_le_mul (le_max_right ..) hsp (Real.sqrt_nonneg _)
              (zero_le_one.trans hK)
        refine (pow_le_pow_left₀ (by dsimp only [tProfile]; positivity) hle N).trans_eq ?_
        rw [mul_pow, ← Real.rpow_mul_natCast hγ.le, one_div_mul_eq_div]
      have hprof : j.profile CX (radiusProfile Ct p γ rs) =
          ENNReal.ofReal (tProfile Ct p γ rs) ^ N := by
        simp [j, PureIndex.profile, radiusProfile]
      rw [hprof, ← ENNReal.ofReal_pow (by unfold tProfile; positivity),
        mul_comm _ (ENNReal.ofReal B), ← ENNReal.ofReal_mul hB]
      refine ENNReal.ofReal_le_ofReal ?_
      calc B * tProfile Ct p γ rs ^ N = Real.exp (Eal * h) * (tProfile Ct p γ rs / t) ^ N := by
            dsimp only [B]
            rw [div_pow, div_eq_mul_inv]
            ring
        _ ≤ (Real.exp Estar * γ ^ (-Estar * κ / Real.log 3)) *
            (K ^ N * γ ^ ((N : ℝ) / 4)) :=
          mul_le_mul hEcap hnorm
            (pow_nonneg (div_nonneg (by unfold tProfile; positivity) ht.le) _)
            (by positivity)
        _ = K ^ N * (Real.exp Estar * γ ^ ((N : ℝ) / 4 - Estar * κ / Real.log 3)) := by
          rw [show (N : ℝ) / 4 - Estar * κ / Real.log 3 =
            -Estar * κ / Real.log 3 + (N : ℝ) / 4 by ring, Real.rpow_add hγ]
          ring
        _ ≤ K ^ (N + 1) * Real.exp Estar * (h : ℝ) ^ (K * N) *
            γ ^ ((N : ℝ) / 4 - Estar * κ / Real.log 3) := by
          have hK' : K ^ N ≤ K ^ (N + 1) := pow_le_pow_right₀ hK (Nat.le_succ _)
          have hhK : 1 ≤ (h : ℝ) ^ (K * N) := Real.one_le_rpow hh₁ (by positivity)
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hK' (Real.exp_nonneg _)).trans
              (le_mul_of_one_le_right (by positivity) hhK)) (Real.rpow_nonneg hγ.le _)
        _ ≤ γ ^ 10 := hrare γ hγ (hr.2.1.trans ((min_le_right ..).trans (min_le_left ..))) h hh
    let G := (Expansion.ofOutside (Y := fun _ ↦ (1 : ℝ≥0∞)) (μ := μ) (outside := out)
      (countExp := cnt) (error := err) measurable_const).add E
    have hOout : Measurable[out] O := hOm.mono inf_le_left le_rfl
    let U : Expansion Unit μ out cnt err (fun ω ↦ ENNReal.ofReal (Real.exp (A * O ω))) :=
      Expansion.ofOutside (ENNReal.measurable_ofReal.comp ((measurable_const.mul hOout).exp))
    let P := indexExpansion (μ := μ) (outside := out) (countExp := cnt) (error := err) ⟨a, []⟩
    let R := P.mulOutside (Z := fun ω ↦ ENNReal.ofReal (Real.exp (A * (O ω - δcnt * (g : ℝ)))))
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul (hOout.sub_const _)).exp))
    let H := G.mul (U.add R) le_rfl le_rfl
    refine ⟨_, _, inferInstance, inferInstance, E, ?_, hEn, ⟨H.coeff, H.measurable_coeff, H.index, ?_⟩, ?_⟩
    · exact hE
    · simpa [RHS, H, G, U, R, P, PureIndex.eval, cnt] using H.dominates
    · have hG : ∀ i, (G.index i).Admissible N 0 :=
        Expansion.admissible_add _ _ (fun _ ↦ by simp [Expansion.ofOutside, PureIndex.Admissible])
          (fun i ↦ (hE i).1)
      have hUR : ∀ i, ((U.add R).index i).Admissible 0 a :=
        U.admissible_add R (fun _ ↦ by simp [U, Expansion.ofOutside, PureIndex.Admissible])
          (fun _ ↦ by simp [R, P, Expansion.mulOutside, indexExpansion, PureIndex.Admissible])
      rintro ⟨i, k⟩
      obtain ⟨hdG, haG, hrG⟩ := hG i
      obtain ⟨hdUR, haUR, hrUR⟩ := hUR k
      exact G.admissible_mul (U.add R) le_rfl le_rfl (by omega) (by omega) hrG hrUR

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem exists_count_terminal (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ cε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
      ∀ {ε₀ δcnt CX : ℝ}, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
      ∀ (Nstar astar : ℕ) (Ccircle : ℝ), 1 ≤ Ccircle →
      ∀ {s₀ Estar : ℝ} {N D : ℕ},
        (Nstar : ℝ) * astar * CX ≤ Estar →
        Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
        max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
        N ≤ D →
      ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Ct : ℝ, 1 ≤ Ct →
      ∃ cRange ∈ Set.Ioc (0 : ℝ) 1,
        ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
          ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ {h : ℕ}, (h : ℤ) = blockLength κ γ →
          ∀ {T : Finset ℤ}, IsMarkedScales h T →
          ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
          V₁.centre ∈ cube V₀.centre (V₀.scale - 2) →
          let g := V₀.scale - V₁.scale
          (h : ℤ) ≤ g → g ≤ (Nstar : ℤ) * h →
          ∀ {cutoff : ℤ}, V₀.scale ≤ cutoff →
          ∀ {a : ℕ}, a ≤ astar → ∀ {q : ℝ}, 1 ≤ q → q ≤ cRange / (γ * (h : ℝ) ^ 2) →
          let σ := sigmaBar M
          let rs := rStar cT cstar γ h
          let A := (a : ℝ) * CX
          let Υ := fun ω ↦ ENNReal.ofReal
            (if ENNReal.ofReal (cε * ε₀) < canonicalError M.nu γ σ V₁ V₀.scale .plus (1 / 32) 0 ω
              then Real.exp (A * (g : ℝ)) - 1 else 0)
          ∃ O : (ℤ → ShellField d) → ℝ,
            Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ cutoff] O ∧
            (∀ ω, 0 ≤ O ω) ∧
            eLpNorm (fun ω ↦ Real.exp (A * O ω)) (ENNReal.ofReal q) (completedLaw M) ≤
              ENNReal.ofReal (2 * Real.exp A) ∧
            (∀ ω, Υ ω ≤ ENNReal.ofReal (Real.exp ((Nstar : ℝ) * astar * CX * h))) ∧
            let RHS := fun ω ↦ (1 + Υ ω) * (ENNReal.ofReal (Real.exp (A * O ω)) +
              ENNReal.ofReal (Real.exp (A * (O ω - δcnt * (g : ℝ)))) *
                rootCountExp M.nu σ CX δcnt ε₀ h T V₁ V₀.scale ω ^ a)
            (∀ᵐ ω ∂completedLaw M, rootCountExp M.nu σ CX δcnt ε₀ h T V₀ cutoff ω ^ a ≤ RHS ω) ∧
            ∃ (ι ι' : Type) (hι : Countable ι) (hι' : Countable ι'),
              let : Countable ι := hι
              let : Countable ι' := hι'
              ∃ E : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V₁ V₀.scale s₀ rs ι Υ,
                (∀ i, (E.index i).Admissible N 0 ∧ (E.index i).factors.length = N) ∧
                (∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
                  E.norm CX (radiusProfile Ct p γ rs) q ≤ ENNReal.ofReal (γ ^ 10)) ∧
                ∃ F : RootExpansion M M.nu γ σ CX δcnt ε₀ h T V₁ V₀.scale s₀ rs ι' RHS,
                  ∀ i, (F.index i).Admissible D astar := by
  have H := exists_count_terminal_of_one_le d hd hc
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
