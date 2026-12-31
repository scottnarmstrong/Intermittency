module

public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.PathMoments.Quenched.Lyapunov
import LagrangianIntermittency.Paths.Measurable.Observables

/-! # Lemma 14.1(a): comparing `𝔼[𝖬*_t^p + A_t^{p/2}]` with `S^{L,*}_p + D^L_p`

`sections/11-law.tex:45`: as `𝖬*_t` and `A_t` are nondecreasing in `t`, for `t ≤ τ_n` the
expectation `𝔼[𝖬*_t^p + A_t^{p/2}]` is at most `S^{L,*}_p(m,n;ξ) + D^L_p(m,n;ξ)`. -/

public section

open MeasureTheory MarkovProcess SpontaneousStochasticity AnomalousScaling Homogenization
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- `𝖬*_t` is nondecreasing in `t`. -/
theorem lllaw1_pathMaxIncrement_mono (U : Set (Vec d)) (u : Vec d → ℝ) {t t' : ℝ≥0} (h : t ≤ t')
    (w : ContinuousPath (Vec d)) : pathMaxIncrement U u t w ≤ pathMaxIncrement U u t' w :=
  iSup₂_le fun s hs ↦ le_iSup₂_of_le s ⟨hs.1, hs.2.trans h⟩ le_rfl

/-- `A_t` is nondecreasing in `t`. -/
theorem lllaw1_pathDissipation_mono (U : Set (Vec d)) (ν : ℝ) (g : Vec d → Vec d) {t t' : ℝ≥0}
    (h : t ≤ t') (w : ContinuousPath (Vec d)) :
    pathDissipation U ν g t w ≤ pathDissipation U ν g t' w := by
  refine lintegral_mono_set (Set.Ico_subset_Ico_right ?_)
  have : stoppedTime U t w ≤ stoppedTime U t' w := by
    unfold stoppedTime
    refine ENNReal.toNNReal_mono ?_ (min_le_min_right _ (by exact_mod_cast h))
    exact ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
  exact_mod_cast this

/-- `⨍ 𝔼^x[c (F₁ + F₂)] = c (⨍ 𝔼^x F₁ + ⨍ 𝔼^x F₂)` for a measurable `F₁` with measurable
path-averages. -/
theorem lllaw1_startAverage_mul_add (L : Vec d → PathLaw d) (S : Set (Vec d))
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {F₁ : ContinuousPath (Vec d) → ℝ≥0∞} (hF₁ : Measurable F₁)
    (hφ : Measurable fun x ↦ ∫⁻ w, F₁ w ∂(L x).toMeasure) (F₂ : ContinuousPath (Vec d) → ℝ≥0∞) :
    startAverage L S (fun w ↦ c * (F₁ w + F₂ w)) =
      c * (startAverage L S F₁ + startAverage L S F₂) := by
  unfold startAverage
  have e : ∀ x, ∫⁻ w, c * (F₁ w + F₂ w) ∂(L x).toMeasure =
      c * (∫⁻ w, F₁ w ∂(L x).toMeasure + ∫⁻ w, F₂ w ∂(L x).toMeasure) := fun x ↦ by
    rw [lintegral_const_mul' _ _ hc, lintegral_add_left hF₁]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ hc, lintegral_add_left hφ]
  ring

/-- `⨍ 𝔼^x[·]` is monotone. -/
theorem lllaw1_startAverage_mono (L : Vec d → PathLaw d) (S : Set (Vec d))
    {F G : ContinuousPath (Vec d) → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    startAverage L S F ≤ startAverage L S G := by
  unfold startAverage
  exact mul_le_mul_right (lintegral_mono fun x ↦ lintegral_mono h) _

/-- `𝔼[·]` is monotone. -/
theorem lllaw1_lagExpect_mono (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m : ℤ) {G G' : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (h : ∀ ω w, G ω w ≤ G' ω w) : lagExpect M hd hγ m G ≤ lagExpect M hd hγ m G' :=
  lintegral_mono fun ω ↦ lllaw1_startAverage_mono _ _ (h ω)

/-- For `t ≤ τ_n`: `𝔼[c (𝖬*_t^p + A_t^{p/2})] ≤ c (S^{L,*}_p(m,n;ξ) + D^L_p(m,n;ξ))`. -/
theorem lllaw1_lagExpect_le (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) {p : ℝ} (hp : 0 ≤ p) (m n : ℤ) (ξ : Vec d)
    {c : ℝ≥0∞} (hc' : c ≠ ⊤) {t : ℝ≥0} (ht : t ≤ (diffusiveTime M n).toNNReal) :
    haveI : NeZero d := ⟨by omega⟩
    lagExpect M hd hγ m (fun ω w ↦ c * (pathMaxIncrement (cube 0 m)
        (continuousSolution M m ξ ω) t w ^ p + pathDissipation (cube 0 m) M.nu
          (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) t w ^
          (p / 2))) ≤
      c * (lagMaxStructureFn M hd hγ p m n ξ + lagDissipationFn M hd hγ p m n ξ) := by
  have : NeZero d := ⟨by omega⟩
  have hQ1 := (Paths.measurable_quenchedLagMaxStructureFn M hM hc hd hγ p m n).comp
    (measurable_id.prodMk (measurable_const (a := ξ)) : Measurable fun ω : ℤ → ShellField d ↦ (ω, ξ))
  simp only [Function.comp_def, id] at hQ1
  unfold lagExpect lagMaxStructureFn lagDissipationFn
  rw [← lintegral_add_left hQ1, ← lintegral_const_mul' _ _ hc']
  refine lintegral_mono fun ω ↦ ?_
  obtain ⟨hFm, hφ⟩ :=
    PathMoments.ljquen_measurable_pathMaxIncrement_solution M hM hc hd hγ m n ξ ω p
  refine (lllaw1_startAverage_mono _ _ fun w ↦ mul_le_mul_right
    (add_le_add (ENNReal.rpow_le_rpow (lllaw1_pathMaxIncrement_mono _ _ ht w) hp)
      (ENNReal.rpow_le_rpow (lllaw1_pathDissipation_mono _ _ _ ht w) (by positivity))) _).trans ?_
  exact (lllaw1_startAverage_mul_add _ _ hc' (hFm.pow_const p) hφ _).le

end LagrangianIntermittency.PathLaw
