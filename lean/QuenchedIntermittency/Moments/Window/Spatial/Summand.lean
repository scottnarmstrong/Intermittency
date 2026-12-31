module

public import IntermittentField.Exponents.Joining.Copy.Shell
import QuenchedIntermittency.Moments.Window.Spatial.Tower
import QuenchedIntermittency.Moments.Window.Spatial.CopyMoment
import QuenchedIntermittency.Moments.Window.Spatial.Holder
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.SecondOrder.Slopes.Data

/-!
# Each annular summand after conditioning

Use one conditioning step for a single window and the tower for two windows.
Hölder on the joining law then leaves only the enlarged-cube oscillation.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

private theorem qiwinB7_condition_product {d r : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {A H : (ℤ → ShellField d) → ℝ≥0∞}
    {F K : Fin r → (ℤ → ShellField d) → ℝ≥0∞}
    (hA₀ : Measurable A) (hH : Measurable H) (hF : ∀ a, Measurable (F a))
    {v : MeasurableSpace (ℤ → ShellField d)} :
    let g := sigmaGT M l ⊔ sigmaLE M l Qᶜ
    g ≤ v → v ≤ completedSigma M → Measurable[g] A → (∀ a, Measurable[g] (K a)) →
    (∀ a, a ≠ ⟨0, hr⟩ → Measurable[v] (F a)) →
    (∀ᵐ ω ∂completedLaw M, condLExp v (completedLaw M) (F ⟨0, hr⟩) ω ≤ K ⟨0, hr⟩ ω) →
    (∀ a, ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M) (F a) ω ≤ K a ω) →
    (∫⁻ q, (A q.1 * (∏ a, F a q.1)) * H q.2 ∂exjLaw M l Q) ≤
      ∫⁻ q, (A q.1 * (∏ a, K a q.1)) * H q.2 ∂exjLaw M l Q := by
  intro g hgv hv hA hK hFm h₀ h
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · simpa only [Fin.prod_univ_one] using
      qiwinB5_weighted_copy M l Q hA₀ (hF 0) hH hA (hK 0) (h 0)
  · simpa only [Fin.prod_univ_two] using
      qiwinB5_two_window_copy M l Q hA₀ (hF 0) (hF 1) hH hgv hv hA (hK 0) (hK 1)
        (hFm 1 (show (1 : Fin 2) ≠ 0 from by decide)) h₀ (h 1)

/-- The contribution of one annulus, including the conditional estimate for each window, with free
Hölder exponents. -/
theorem qiwin_annular_summand_of_exponents {d r : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {s α β r₀ : ℝ} (hs : 0 ≤ s)
    (hα : 0 < α) (hβ : 0 < β) (hr₀ : 0 < r₀) (hsum : r₀ + (α + (β + β)) = 1)
    {F G : Fin r → (ℤ → ShellField d) → ℝ≥0∞}
    {Z Z' O : (ℤ → ShellField d) → ℝ≥0∞} {B k : ℝ≥0∞}
    (hF : ∀ a, Measurable (F a)) (hZ : Measurable Z) (hZ' : Measurable Z') (hO : Measurable O)
    {v : MeasurableSpace (ℤ → ShellField d)} :
    (sigmaGT M l ⊔ sigmaLE M l Qᶜ) ≤ v → v ≤ completedSigma M →
    Measurable[sigmaGT M l ⊔ sigmaLE M l Qᶜ] Z → (∀ a, Measurable[sigmaGT M l ⊔ sigmaLE M l Qᶜ] (G a)) →
    (∀ a, a ≠ ⟨0, hr⟩ → Measurable[v] (F a)) →
    (∀ᵐ ω ∂completedLaw M, condLExp v (completedLaw M) (F ⟨0, hr⟩) ω ≤ k * G ⟨0, hr⟩ ω) →
    (∀ a, ∀ᵐ ω ∂completedLaw M, condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) (F a) ω ≤ k * G a ω) →
    (∀ a, ∫⁻ ω, G a ω ^ (2 / α) ∂completedLaw M ≤ (3 : ℝ≥0∞) ^ (2 / α)) →
    (@lintegral _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) (fun ω ↦ Z ω ^ (2 * s / β)) ≤ B ^ (2 * s / β)) →
    (@lintegral _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) (fun ω ↦ Z' ω ^ (2 * s / β)) ≤ B ^ (2 * s / β)) →
    (∫⁻ q, (∏ a, F a q.1) * ((Z q.1 * Z' q.2) ^ (2 * s) * O q.2 ^ s) ∂exjLaw M l Q) ≤
      k ^ r * ((3 : ℝ≥0∞) ^ r * B ^ (4 * s) *
        (@lintegral _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) (fun ω ↦ O ω ^ (s / r₀))) ^ r₀) := by
  intro hgv hv hZg hGg hFm h₀ h hgm hzm hzm'
  let _ : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
  let H : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ Z' ω ^ (2 * s) * O ω ^ s
  have hH : Measurable H := (hZ'.pow_const _).mul (hO.pow_const _)
  have hG (a : Fin r) : AEMeasurable (G a) M.P.toMeasure :=
    (show NullMeasurable (G a) M.P.toMeasure from (hGg a).mono (hgv.trans hv) le_rfl).aemeasurable
  have hgm' (a : Fin r) : ∫⁻ ω, G a ω ^ (2 / α) ∂M.P.toMeasure ≤ (3 : ℝ≥0∞) ^ (2 / α) := by
    rw [← AnomalousScaling.SecondOrder.so_lintegral_completedLaw M ((hG a).pow_const (2 / α))]
    exact hgm a
  have hT := qiwinB7_condition_product hr hr₂ M l Q (hZ.pow_const (2 * s)) hH hF
    hgv hv (hZg.pow_const _) (fun a ↦ measurable_const.mul (hGg a)) hFm h₀ h
  have hcomp (a : Fin r) : AEMeasurable (fun q ↦ G a q.1) (exjLaw M l Q) := by
    have hm := measurable_fst.quasiMeasurePreserving (exjLaw M l Q)
    rw [exjLaw_map_fst] at hm
    exact (hG a).comp_quasiMeasurePreserving hm
  have hprod := Finset.aemeasurable_fun_prod Finset.univ (fun a _ ↦ hcomp a)
  have hprod' : AEMeasurable (fun q ↦ (∏ a, G a q.1) * (Z q.1 ^ (2 * s) * H q.2)) (exjLaw M l Q) :=
    (hprod.mul (((hZ.comp measurable_fst).pow_const (2 * s)).aemeasurable.mul
    (hH.comp measurable_snd).aemeasurable))
  have hcopy := qiwin_copy_moment_of_exponents M l Q (ι := Fin r) (by rwa [Fintype.card_fin]) hs hα hβ hr₀ hsum hG
    hZ.aemeasurable hZ'.aemeasurable hO.aemeasurable hgm' hzm hzm'
  simp only [Fintype.card_fin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 2 * s)] at hcopy ⊢
  calc
    _ = ∫⁻ q, (Z q.1 ^ (2 * s) * (∏ a, F a q.1)) * H q.2 ∂exjLaw M l Q := by
      congr 1
      funext q
      dsimp only [H]
      ac_rfl
    _ ≤ _ := hT
    _ = k ^ r * (∫⁻ q, (∏ a, G a q.1) * (Z q.1 ^ (2 * s) * H q.2) ∂exjLaw M l Q) := by
      rw [← lintegral_const_mul'' _ hprod']
      congr 1
      funext q
      simp only [Pi.mul_apply]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (by simpa only [H, mul_assoc] using hcopy)

/-- The contribution of one annulus, including the conditional estimate for each window. -/
theorem qiwinB7_annular_summand {d r : ℕ} (hr : 0 < r) (hr₂ : r ≤ 2)
    (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {s : ℝ} (hs : 0 ≤ s)
    {F G : Fin r → (ℤ → ShellField d) → ℝ≥0∞}
    {Z Z' O : (ℤ → ShellField d) → ℝ≥0∞} {B k : ℝ≥0∞}
    (hF : ∀ a, Measurable (F a)) (hZ : Measurable Z) (hZ' : Measurable Z') (hO : Measurable O)
    {v : MeasurableSpace (ℤ → ShellField d)} :
    (sigmaGT M l ⊔ sigmaLE M l Qᶜ) ≤ v → v ≤ completedSigma M →
    Measurable[sigmaGT M l ⊔ sigmaLE M l Qᶜ] Z → (∀ a, Measurable[sigmaGT M l ⊔ sigmaLE M l Qᶜ] (G a)) →
    (∀ a, a ≠ ⟨0, hr⟩ → Measurable[v] (F a)) →
    (∀ᵐ ω ∂completedLaw M, condLExp v (completedLaw M) (F ⟨0, hr⟩) ω ≤ k * G ⟨0, hr⟩ ω) →
    (∀ a, ∀ᵐ ω ∂completedLaw M, condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) (F a) ω ≤ k * G a ω) →
    (∀ a, ∫⁻ ω, G a ω ^ (20 : ℕ) ∂completedLaw M ≤ (3 : ℝ≥0∞) ^ (20 : ℕ)) →
    (@lintegral _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) (fun ω ↦ Z ω ^ (20 * s)) ≤ B ^ (20 * s)) →
    (@lintegral _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) (fun ω ↦ Z' ω ^ (20 * s)) ≤ B ^ (20 * s)) →
    (∫⁻ q, (∏ a, F a q.1) * ((Z q.1 * Z' q.2) ^ (2 * s) * O q.2 ^ s) ∂exjLaw M l Q) ≤
      k ^ r * ((3 : ℝ≥0∞) ^ r * B ^ (4 * s) *
        (@lintegral _ MeasurableSpace.pi (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) (fun ω ↦ O ω ^ (10 / 7 * s))) ^ (7 / 10 : ℝ)) := by
  simpa only [(qiwin_tenth_exponents s).1, qiwin_tenth_exponents s, ENNReal.rpow_natCast] using
    qiwin_annular_summand_of_exponents hr hr₂ M l Q (α := 1 / 10) (β := 1 / 10) (r₀ := 7 / 10) (B := B) (k := k)
      (v := v) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) hF hZ hZ' hO

end QuenchedIntermittency.Moments
