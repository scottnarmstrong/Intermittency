module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.GoodCopy
import IntermittentField.Exponents.Maximal.Sigma
import AnomalousScaling.Root.Near.Radius
import QuenchedIntermittency.Moments.Window.Spatial.Geometry

/-! # The conditional laws of the copy given `σ(ω') ∨ 𝒰_w(ω)`

Section 11, Steps 6g and 6h(5) (`12-order.tex:400`), for the root window `w = (I, 0, l)` and the replaced cube
`Q_f = □_{l + j_d}`.

* `closure_nbhd_baseWindow_subset`, `copySigma_le_outsideSigma`, `indep_localSigma_copySigma`: the
  geometry of `Q_f`. In particular `𝒢 ⊆ 𝒰_w`, and the local σ-algebra of `w` is independent of `𝒢`.
* `measurableSet_goodPair`: the event `𝖠 ∩ 𝖥_o` belongs to `σ(ω') ∨ 𝒰_w(ω)`.
* `tiltCopyLaw_root_lintegral_mul_condLExp`: `E_K[f(ω) | σ(ω') ∨ 𝒰_w(ω)] = E[f | 𝒰_w](ω)`.
* `tiltCopyLaw_root_setLIntegral_freeze`: the freezing of the variables of `σ(ω')` in a function that is
  local in `ω`.
* `tiltCopyLaw_root_setLIntegral_ge`: the lower bound for such a function at a random direction.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

variable {d : ℕ} [NeZero d]

private theorem measurable_direction_pair {Ω X : Type*} (m V : MeasurableSpace Ω)
    [mX : MeasurableSpace X] {ζ : Ω → X} (hζ : Measurable[m] ζ) :
    Measurable[m.prod V, mX.prod V] fun q : Ω × Ω ↦ (ζ q.1, q.2) :=
  @Measurable.prodMk _ (m.prod V) _ _ mX V _ _ (hζ.comp (@measurable_fst _ _ m V))
    (@measurable_snd _ _ m V)

private theorem base_geometry {jd : ℕ} (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2)
    (l : ℤ) :
    (baseWindow d l).nbhd (rhoC d + 3) ⊆ cube 0 (l + jd) ∧
      ∀ y ∈ (baseWindow d l).nbhd (rhoC d + 3), ∀ x ∈ (cube (0 : Vec d) (l + jd))ᶜ,
        Real.sqrt d * (3 : ℝ) ^ l ≤ vecNorm (y - x) :=
  (Moments.qiwinB6_window_geometry hjd (baseWindow d l) rfl 0 (by
    change ‖(0 : Vec d) - 0‖ ≤ _
    rw [sub_zero, norm_zero]
    positivity)).2

/-- The closed neighbourhood `N_{ρ₂}(w)` lies in `Q_f`. -/
theorem closure_nbhd_baseWindow_subset {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (l : ℤ) :
    closure ((baseWindow d l).nbhd (rho2 d)) ⊆ cube 0 (l + jd) :=
  ((baseWindow d l).closure_nbhd_subset (by unfold rhoC; linarith only)).trans
    (base_geometry hjd l).1

/-- `𝒢 ⊆ 𝒰_w`. -/
theorem copySigma_le_outsideSigma (M : ABKModel d) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (l : ℤ) :
    sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ ≤ outsideSigma M (baseWindow d l) :=
  exmax_sigma_le M le_rfl (Set.compl_subset_compl.2 (closure_nbhd_baseWindow_subset hjd l))

/-- The local σ-algebra of `w`, at the cutoff `l`, is independent of `𝒢`. -/
theorem indep_localSigma_copySigma {cstar γ : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) {jd : ℕ}
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (l : ℤ) :
    @Indep _ (localSigma M (baseWindow d l) l) (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ)
      (completedSigma M) (completedLaw M) := by
  have h := exmax_indep_sigma M hM.2.2 l
    (rootNear_isOpen_nbhd (baseWindow d l) (rhoC d + 3)).measurableSet
    (cube_isDomain (0 : Vec d) (l + jd)).1.measurableSet.compl (base_geometry hjd l).2
  exact (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 h)

variable (M : ABKModel d) (cstar : ℝ) (r : ℕ) {I : Finset ℤ} (K : ℝ) {jd : ℕ} {l : ℤ}

/-- The event `𝖠 ∩ 𝖥_o`, with `𝖠` an event of `ω'`, belongs to `σ(ω') ∨ 𝒰_w(ω)`. -/
theorem measurableSet_goodPair (t : ℝ) {Ξ : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : ∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) {A : Set (ℤ → ShellField d)}
    (hA : MeasurableSet A) :
    MeasurableSet[MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))]
      (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' copyGoodEvent M jd l t Ξ :
        Set ((ℤ → ShellField d) × (ℤ → ShellField d))) :=
  @MeasurableSet.inter _ (MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))) _ _
    ((@measurable_fst _ _ MeasurableSpace.pi (outsideSigma M (baseWindow d l))) hA)
    ((@measurable_snd _ _ MeasurableSpace.pi (outsideSigma M (baseWindow d l)))
      (measurableSet_copyGoodEvent M jd l t hΞ))

/-- **The conditional expectation given `σ(ω') ∨ 𝒰_w(ω)`** (`12-order.tex:400`): for `f ≥ 0` measurable,
`E_K[f(ω) | σ(ω') ∨ 𝒰_w(ω)] = E[f | 𝒰_w](ω)`, tested against the functions `G ≥ 0` of
`(ω', ω)` measurable for `σ(ω') ∨ 𝒰_w(ω)`. -/
theorem tiltCopyLaw_root_lintegral_mul_condLExp
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (hI : ∀ k ∈ I, l < k)
    {G : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ≥0∞}
    (hG : Measurable[MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))] G)
    {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : AEMeasurable f M.P.toMeasure) :
    ∫⁻ q, G q * f q.2 ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) =
      ∫⁻ q, G q * condLExp (outsideSigma M (baseWindow d l)) (completedLaw M) f q.2
        ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) :=
  tiltCopyLaw_lintegral_mul_condLExp M cstar r 0 K (cube 0 (l + jd)) (baseWindow d l)
    (closure_nbhd_baseWindow_subset hjd l) hI hG hf

/-- **Freezing for the root window** (`12-order.tex:400`): the function `Φ(ω', ω)` is local in `ω`. -/
theorem tiltCopyLaw_root_setLIntegral_freeze {γ : ℝ} (hM : IsShellModel M γ cstar)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (hI : ∀ k ∈ I, l < k)
    {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))}
    (hE : MeasurableSet[MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))] E)
    {Φ : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ≥0∞}
    (hΦ : Measurable[MeasurableSpace.pi.prod (insideSigma M (baseWindow d l))] Φ) :
    ∫⁻ q in E, Φ q ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) =
      ∫⁻ q in E, (∫⁻ η, Φ (q.1, η) ∂M.P.toMeasure)
        ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) :=
  tiltCopyLaw_setLIntegral_freeze M cstar r 0 K (cube 0 (l + jd)) hM (baseWindow d l)
    (closure_nbhd_baseWindow_subset hjd l) hI hE hΦ

/-- **A local observable at a random direction** (`12-order.tex:400`): if `Z(·, ζ)` is local at `w`, `ζ̂`
is a function of `ω'` with values in `𝒮`, and `E[Z(·, ζ)] ≥ c` for `ζ ∈ 𝒮`, then
`E_K[1_E Z(ω, ζ̂)] ≥ c P_K[E]` for the events `E` of `σ(ω') ∨ 𝒰_w(ω)`. -/
theorem tiltCopyLaw_root_setLIntegral_ge {γ : ℝ} (hM : IsShellModel M γ cstar)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (hI : ∀ k ∈ I, l < k)
    {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))}
    (hE : MeasurableSet[MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))] E)
    {X : Type*} [MeasurableSpace X] {ζ : (ℤ → ShellField d) → X} (hζ : Measurable ζ)
    {Z : X × (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : Measurable[(inferInstance : MeasurableSpace X).prod (insideSigma M (baseWindow d l))] Z)
    {S : Set X} (hS : ∀ ω, ζ ω ∈ S) {c : ℝ≥0∞} (hc : ∀ x ∈ S, c ≤ ∫⁻ η, Z (x, η) ∂M.P.toMeasure) :
    c * tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) E ≤
      ∫⁻ q in E, Z (ζ q.1, q.2) ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) := by
  have hΦ : Measurable[MeasurableSpace.pi.prod (insideSigma M (baseWindow d l))]
      fun q : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Z (ζ q.1, q.2) :=
    hZ.comp (measurable_direction_pair MeasurableSpace.pi _ hζ)
  rw [tiltCopyLaw_root_setLIntegral_freeze M cstar r K hM hjd hI hE hΦ, ← setLIntegral_const]
  exact lintegral_mono fun q ↦ hc _ (hS q.1)

end QuenchedIntermittency.OrderLowerCopy
