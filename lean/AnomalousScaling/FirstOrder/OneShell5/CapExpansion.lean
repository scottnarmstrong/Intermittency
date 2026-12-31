module

public import AnomalousScaling.FirstOrder.OneShell5.CapCopies
public import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.TwoLevel.A1.FreshExpansion
import AnomalousScaling.TwoLevel.A1.FreshMoments

/-!
# An expansion for the factor in the cap

The two fresh matrices are measurable outside the root. Multiplying their
size by the square of one plus the grid maximum gives the polynomial
factor used with the exceptional-event threshold.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- A common majorant of the two cap factors has degree six, with the
fresh-matrix moments in its coefficients. -/
theorem exists_oneShell_cap_expansion (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d), IsShellModel M M.gamma cstar → M.gamma ≤ γ₀ →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
        (k : ℤ) (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d) (_hV : V.scale = L')
        (_hk : L' < k) (s₀ rs : ℝ),
      let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
      ∀ {Y : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ≥0∞},
        Measurable[copySigma M (ν.prod ν)] Y →
        ∀ (EY : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs (Fin 4) Y),
        (∀ a, (EY.index a).Admissible 3 0) →
      let Φ := fun (z : (ℤ → ShellField d) × ShellField d × ShellField d) ↦
        (1 + Y z) ^ 2 *
          (ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hs i z.1)) +
           ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hs i (Function.update z.1 k z.2.1))))
      ∃ EΦ : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs
          (Expansion.PowerIndex (Unit ⊕ Fin 4) 1 × (Unit ⊕ Unit)) Φ,
        Measurable[copySigma M (ν.prod ν)] Φ ∧ (∀ a, (EΦ.index a).Admissible 6 0) ∧
        ∀ rad q, 1 ≤ q →
          2 * q * M.gamma * ((m - L : ℤ) : ℝ) ≤ 1 →
          EΦ.norm CX rad (ENNReal.ofReal q) ≤
            (1 + EY.norm CX rad (ENNReal.ofReal (4 * q))) ^ 2 * ENNReal.ofReal C := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := TwoLevel.exists_eLpNorm_one_add_blockFresh_le d (B := 1) hc
  refine ⟨2 * (1 + C), γ₀, by linarith only [hC], hγ₀, ?_⟩
  intro M hM hγ n L' L m hs i k CX δcnt ε₀ h T V hV hk s₀ rs ν Y hYm EY hY Φ
  have hm : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hVr : V.scale ≤ L' := hV.le
  let U (ω : ℤ → ShellField d) := ENNReal.ofReal (2 + matrixOperatorNorm (blockFresh M hs i ω))
  have hU : Measurable[outsideSigma M V] U :=
    ((ShellField.continuous_matrixOperatorNorm.measurable.comp
      (TwoLevel.measurable_blockFresh M hs i)).const_add (2 : ℝ)).ennreal_ofReal.mono
        (TwoLevel.sigmaIoc_le_outsideSigma M V (hVr.trans hs.2.1)) le_rfl
  let E₀ : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs Unit U :=
    Expansion.ofOutside hU
  obtain ⟨F₀, hF₀, hcoef₀, hn₀⟩ := exists_oneShell_copy_expansion M (k := k) CX δcnt ε₀ h T V
    hVr hk s₀ rs E₀ 0
  obtain ⟨F₁, hF₁, hcoef₁, hn₁⟩ := exists_oneShell_copy_expansion M (k := k) CX δcnt ε₀ h T V
    hVr hk s₀ rs E₀ 1
  let A := F₀.add F₁
  let E₁ : CopyExpansion M (ν.prod ν) M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀ rs
      Unit (fun _ ↦ 1) := Expansion.ofOutside measurable_const
  let S := E₁.add EY
  let F := (S.power 1).mul A le_rfl le_rfl
  have hOut := copyOutside_le_copySigma M (ν.prod ν) V
  have hU₀ : Measurable[copySigma M (ν.prod ν)] (fun z : (ℤ → ShellField d) × ShellField d × ShellField d ↦ U z.1) := by
    have he := hcoef₀ ()
    change F₀.coeff () = (fun z ↦ U z.1) at he
    rw [← he]
    exact (F₀.measurable_coeff ()).mono hOut le_rfl
  have hU₁ : Measurable[copySigma M (ν.prod ν)]
      (fun z : (ℤ → ShellField d) × ShellField d × ShellField d ↦ U (Function.update z.1 k z.2.1)) := by
    have he := hcoef₁ ()
    change F₁.coeff () = (fun z ↦ U (Function.update z.1 k z.2.1)) at he
    rw [← he]
    exact (F₁.measurable_coeff ()).mono hOut le_rfl
  have hunit : (PureIndex.mk 0 ([] : List (RootAtom × ℕ))).Admissible 0 0 :=
    ⟨le_rfl, le_rfl, fun _ hj ↦ (List.not_mem_nil hj).elim⟩
  have hA : ∀ i, (A.index i).Admissible 0 0 := Expansion.admissible_add _ _
    (by intro i; rw [hF₀]; exact hunit) (by intro i; rw [hF₁]; exact hunit)
  have hS : ∀ i, (S.index i).Admissible 3 0 := E₁.admissible_add EY
    (fun _ ↦ ⟨Nat.zero_le _, hunit.2⟩) hY
  refine ⟨F, ((hYm.const_add 1).pow_const (2 : ℕ)).mul (hU₀.add hU₁), ?_, ?_⟩
  · intro j
    obtain ⟨hd₁, hr₁, hh₁⟩ := S.admissible_power hS 1 j.1
    obtain ⟨hd₂, hr₂, hh₂⟩ := hA j.2
    exact (S.power 1).admissible_mul A le_rfl le_rfl (by omega) (by omega) hh₁ hh₂
  · intro rad q hq hqγ
    let r := ENNReal.ofReal q
    have hr : 1 ≤ r := ENNReal.one_le_ofReal.2 hq
    have hr₂ : 1 ≤ 2 * r := hr.trans (le_mul_of_one_le_left' one_le_two)
    have hr₄ : 1 ≤ 4 * r := hr.trans (le_mul_of_one_le_left' (by norm_num))
    have hrT : r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hr₂T : 2 * r ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hrT
    have h2r : 2 * r = ENNReal.ofReal (2 * q) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    have h4r : 4 * r = ENNReal.ofReal (4 * q) := by
      rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    have hnA : A.norm CX rad (2 * r) ≤ ENNReal.ofReal (2 * (1 + C)) := by
      rw [Expansion.norm_add, hn₀, hn₁, Expansion.norm_ofOutside]
      have hUm : AEMeasurable U M.P.toMeasure :=
        NullMeasurable.aemeasurable (hU.mono (outsideSigma_le_completedSigma M V) le_rfl)
      rw [eLpNorm_completedLaw M hUm]
      have hU' : eLpNorm U (2 * r) M.P.toMeasure ≤ ENNReal.ofReal (1 + C) := by
        change eLpNorm (ENNReal.ofReal ∘ fun ω ↦ 2 + matrixOperatorNorm (blockFresh M hs i ω))
          (2 * r) M.P.toMeasure ≤ _
        rw [eLpNorm_ofReal (μ := M.P.toMeasure)
          (f := fun ω ↦ 2 + matrixOperatorNorm (blockFresh M hs i ω))
          (.of_forall fun _ ↦ add_nonneg zero_le_two (matrixOperatorNorm_nonneg _))]
        have he : (fun ω ↦ 2 + matrixOperatorNorm (blockFresh M hs i ω)) =
            (fun _ ↦ (1 : ℝ)) + (fun ω ↦ 1 + matrixOperatorNorm (blockFresh M hs i ω)) :=
          funext fun ω ↦ by simp only [Pi.add_apply]; ring
        rw [he]
        refine (eLpNorm_add_le hr₂).trans ?_
        rw [eLpNorm_const _ (zero_lt_one.trans_le hr₂).ne' (IsProbabilityMeasure.ne_zero _),
          measure_univ, ENNReal.one_rpow, mul_one, enorm_one, h2r, ENNReal.ofReal_add zero_le_one
            (zero_le_one.trans hC), ENNReal.ofReal_one]
        exact add_le_add_right (H M.shellPrefix.gamma_pos hγ M hM hs i (2 * q)
          (by linarith only [hq]) hqγ) _
      refine (add_le_add hU' hU').trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hnS : S.norm CX rad (4 * r) = 1 + EY.norm CX rad (ENNReal.ofReal (4 * q)) := by
      rw [Expansion.norm_add, Expansion.norm_ofOutside, eLpNorm_const _
        (zero_lt_one.trans_le hr₄).ne' (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self, h4r]
    have hnP := S.norm_power_le hOut CX rad hr₂ hr₂T 1
    have he : (((1 : ℕ) : ℝ≥0∞) + 1) * (2 * r) = 4 * r := by
      rw [Nat.cast_one, one_add_one_eq_two, ← mul_assoc]
      norm_num
    rw [he, hnS] at hnP
    exact ((S.power 1).norm_mul_le A le_rfl le_rfl hOut CX rad hr hrT).trans
      (mul_le_mul' hnP hnA)

end AnomalousScaling.FirstOrder
