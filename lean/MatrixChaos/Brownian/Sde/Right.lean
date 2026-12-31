module

public import MatrixChaos.Brownian.Sde.Left
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Common.Euler.Defs.Driver
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Ito.Exist.Conv
import MatrixChaos.Common.Ito.Exist.Right
import MatrixChaos.Common.Ito.Unique.Two
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Frozen.brownianSL_spec

/-! # The Itô equation for `𝐅`: existence, adaptedness and uniqueness

Instantiation of the right-product Itô layer with the driver `G` (`d𝐅 = 𝐅 dG`;
`sections/06-pf-brownian.tex:12`, `01-statements.tex:89`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

omit [IsProbabilityMeasure P] in
/-- `G` itself is an Euler driver on every `[0, Λ]`. -/
theorem exists_isEulerDriver_self (hG : IsSlBrownian P G σS2 σΩ2) (Λ : ℝ≥0) :
    ∃ (C₀ : ℝ) (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ), IsEulerDriver P Λ C₀ G Sig := by
  have e : (fun t ω => (1 : ℝ) • G t ω) = G := funext fun t => funext fun ω => one_smul _ _
  exact ⟨_, _, e ▸ hG.isEulerDriver 1 Λ⟩

/-- A continuous version of `𝐅` is adapted to the augmented filtration of the driver. -/
theorem stronglyMeasurable_brownianSL_version (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (t : ℝ≥0) : StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t) :=
  stronglyMeasurable_augmentedFiltration_of_ae_eq hG.measurable (hY.1 t)
    (measurable_brownianSL_augmentedFiltration hG t) (hY.2.2 t)

/-- The dyadic Euler products converge in `L²` to every version of `𝐅`. -/
theorem tendstoInL2_brownianSL_version (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (s : ℝ≥0) : TendstoInL2 P (fun n : ℕ => eulerProductRight G s (2 ^ n)) atTop (Y s) :=
  tendstoInL2_congr_limit (brownianSL_spec hG s).1 (hY.2.2 s).symm

/-- **Existence for `d𝐅 = 𝐅 dG`**: the Itô sums of any continuous version converge in probability
to `Y_t - 1`. -/
theorem tendstoInMeasure_stochSum_brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    (t : ℝ≥0) (i j : Fin d) :
    TendstoInMeasure P (fun n ω => stochSum 0 G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j) := by
  obtain ⟨_, _, h⟩ := exists_isEulerDriver_self hG t
  exact tendstoInMeasure_stochSum_zero_right h
    (fun s _ => tendstoInL2_brownianSL_version hG hY s) le_rfl i j

omit [IsProbabilityMeasure P] in
/-- **Uniqueness for `d𝐅 = 𝐅 dG`**: two continuous adapted solutions are indistinguishable. -/
theorem ae_eq_of_stochSum_right (hG : IsSlBrownian P G σS2 σΩ2)
    {Y Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hYc : ∀ ω, Continuous fun t => Y t ω) (hZc : ∀ ω, Continuous fun t => Z t ω)
    (hYa : ∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t))
    (hZa : ∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Z t))
    (hY : ∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j))
    (hZ : ∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 G Z (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Z t ω - 1) i j)) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  have h : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), Z t ω = Y t ω := fun N => by
    obtain ⟨_, _, hD⟩ := exists_isEulerDriver_self hG N
    exact itoUnique_ae_eq_right (𝓕 := augmentedFiltration P G hG.measurable) (Λ := N) hD
      (fun t _ => by simpa only [one_smul] using measurable_driver_augmentedFiltration hG 1 t)
      (fun s t hst _ => by
        simpa only [one_smul] using indep_increment_augmentedFiltration hG 1 hst) 1
      (fun t _ => measurable_of_stronglyMeasurable_matrix (hYa t))
      (fun t _ => measurable_of_stronglyMeasurable_matrix (hZa t))
      (fun ω => (hYc ω).continuousOn) (fun ω => (hZc ω).continuousOn)
      (fun t _ => hY t) (fun t _ => hZ t)
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  exact hω N t (by exact_mod_cast hN)

end MatrixChaos
