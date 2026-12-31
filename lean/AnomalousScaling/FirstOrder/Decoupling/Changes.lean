module

public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.resampledSlope
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.FirstOrder.Decoupling.Resample
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AnomalousScaling.FirstOrder.Decoupling.Condition
import AnomalousScaling.SecondOrder.Slopes.Data
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The conditional fourth moments of the changes of the coarse slope

The quantity `E[|Σ_i - Σ_i^{(k)}|⁴ | F_{≤L'}]` of Proposition `p.oneshell`(b), written with a
version of `Σ_i` and an independent sample of the shells above `L'`
(AZ `sections/13-first-order.tex:527-541`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg vecNorm
  abs_entry_le_matrixOperatorNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

theorem dec_changes (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) {St : (ℤ → ShellField d) → Mat d}
    (hStm : ∀ a b, Measurable fun ω ↦ St ω a b)
    (hSte : coarseSlope M hs i =ᵐ[M.P.toMeasure] St) :
    ∃ R : ℤ → (ℤ → ShellField d) → ℝ≥0∞, (∀ k, Measurable (R k)) ∧
      (∀ k, L' < k → ∀ ω₀, ∫⁻ x : (ℤ → ShellField d) × (ℤ → ShellField d),
        ENNReal.ofReal (matrixOperatorNorm (St (decMerge (Set.Iic L')ᶜ (ω₀, x.1)) -
          St (decMerge (Set.Iic L')ᶜ (ω₀, Function.update x.1 k (x.2 k)))) ^ 4)
            ∂M.P.toMeasure.prod M.P.toMeasure ≤ R k ω₀) ∧
      ∀ k : ℤ, M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
          (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
            ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
          sigmaLE M L' Set.univ] =ᵐ[M.P.toMeasure] R k := by
  classical
  set μ := M.P.toMeasure
  have hc : Continuous (matrixOperatorNorm : Mat d → ℝ) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm
  have hq : MeasurePreserving (decMerge (Set.Iic L')ᶜ) (μ.prod μ) μ :=
    measurePreserving_decMerge M _
  set H : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦ ∫⁻ ω', ENNReal.ofReal
    (matrixOperatorNorm (St ω - St (Function.update ω k (ω' k))) ^ 4) ∂μ
  have hupd : ∀ k : ℤ, Measurable fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
      Function.update x.1 k (x.2 k) := by
    intro k
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      exact (measurable_pi_apply j).comp measurable_snd
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  have hStM : Measurable fun ω a b ↦ St ω a b :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hStm a b
  have hHm : ∀ k, Measurable (H k) := by
    intro k
    have h' : Continuous fun A : Fin d → Fin d → ℝ ↦ matrixOperatorNorm (Matrix.of A) ^ 4 :=
      (hc.comp continuous_id).pow 4
    exact (h'.measurable.comp ((hStM.comp measurable_fst).sub
      (hStM.comp (hupd k)))).ennreal_ofReal.lintegral_prod_right'
  set R : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω₀ ↦
    ∫⁻ ω, H k (decMerge (Set.Iic L')ᶜ (ω₀, ω)) ∂μ
  have hRm : ∀ k, Measurable (R k) := fun k ↦
    ((hHm k).comp hq.measurable).lintegral_prod_right'
  have hresample : ∀ k : ℤ, MeasurePreserving
      (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Function.update x.1 k (x.2 k))
      (μ.prod μ) μ := by
    intro k
    have e : (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Function.update x.1 k (x.2 k)) =
        decMerge ({k} : Set ℤ) := by
      funext x j
      by_cases hj : j = k
      · subst hj
        simp [decMerge]
      · simp [decMerge, hj]
    rw [e]
    exact measurePreserving_decMerge M _
  refine ⟨R, hRm, fun k hk ω₀ ↦ ?_, fun k ↦ ?_⟩
  · have hk' : k ∈ (Set.Iic L')ᶜ := not_le.2 hk
    have hcomm : ∀ (ω : ℤ → ShellField d) (j : ShellField d),
        decMerge (Set.Iic L')ᶜ (ω₀, Function.update ω k j) =
          Function.update (decMerge (Set.Iic L')ᶜ (ω₀, ω)) k j := by
      intro ω j
      funext q
      by_cases hqk : q = k
      · subst hqk
        simp only [decMerge, ite_eq_left hk', Function.update_self]
      · simp only [decMerge, Function.update_of_ne hqk]
    have hm : Measurable fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        ENNReal.ofReal (matrixOperatorNorm
          (St (decMerge (Set.Iic L')ᶜ (ω₀, x.1)) -
          St (decMerge (Set.Iic L')ᶜ (ω₀, Function.update x.1 k (x.2 k)))) ^ 4) := by
      have h' : Continuous fun A : Fin d → Fin d → ℝ ↦ matrixOperatorNorm (Matrix.of A) ^ 4 :=
        (hc.comp continuous_id).pow 4
      have hg : Measurable fun ω : ℤ → ShellField d ↦
          decMerge (Set.Iic L')ᶜ (ω₀, ω) := hq.measurable.comp measurable_prodMk_left
      exact (h'.measurable.comp ((hStM.comp (hg.comp measurable_fst)).sub
        (hStM.comp (hg.comp (hupd k))))).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    refine le_of_eq (lintegral_congr fun ω ↦ lintegral_congr fun ω' ↦ ?_)
    simp only [hcomm]
  · have hHeq : ∀ k : ℤ, (fun ω' ↦ ∫⁻ j', ENNReal.ofReal
          (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
            ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) μ) =ᵐ[μ] H k := by
      intro k
      have hmk : MeasurePreserving
          (fun x : (ℤ → ShellField d) × ShellField d ↦ Function.update x.1 k x.2)
          (μ.prod (Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) μ)) μ := by
        refine ⟨measurable_update', ?_⟩
        have e : μ.prod (Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) μ) =
            Measure.map (Prod.map id fun ω'' : ℤ → ShellField d ↦ ω'' k) (μ.prod μ) := by
          rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k), Measure.map_id]
        rw [e, Measure.map_map measurable_update'
          (measurable_id.prodMap (measurable_pi_apply k))]
        exact (hresample k).map_eq
      have h2 := Measure.ae_ae_of_ae_prod (hmk.quasiMeasurePreserving.ae hSte)
      filter_upwards [hSte, h2] with ω h1 h2
      have hu : Measurable fun j' : ShellField d ↦ Function.update ω k j' :=
        measurable_update ω
      have hF : Measurable fun j' : ShellField d ↦ ENNReal.ofReal
          (matrixOperatorNorm (St ω - St (Function.update ω k j')) ^ 4) := by
        have h' : Continuous fun A : Fin d → Fin d → ℝ ↦ matrixOperatorNorm (Matrix.of A) ^ 4 :=
          (hc.comp continuous_id).pow 4
        exact (h'.measurable.comp (measurable_const.sub (hStM.comp hu))).ennreal_ofReal
      have hae : (fun j' ↦ ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω - resampledSlope M hs i k ω j') ^ 4))
          =ᵐ[Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) μ] fun j' ↦ ENNReal.ofReal
            (matrixOperatorNorm (St ω - St (Function.update ω k j')) ^ 4) := by
        refine h2.mono fun j' h ↦ ?_
        dsimp only [resampledSlope]
        rw [h1, h]
      rw [lintegral_congr_ae hae, lintegral_map hF (measurable_pi_apply k)]
    have h := condLExp_congr_ae (mΩ := sigmaLE M L' Set.univ)
      (AnomalousScaling.SecondOrder.so_ae_completedLaw M (hHeq k))
    exact (show _ =ᵐ[μ] _ from ae_iff.2 (ae_iff.1 h)).trans (dec_condLExp M L' (hHm k))

end AnomalousScaling.FirstOrder
