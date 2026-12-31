module

public import IntermittentField.Exponents.Joining.Copy.Shell
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
public import AnomalousScaling.Weighted.Sigma.Independence
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.Copy
import IntermittentField.Exponents.Maximal.Sigma

/-! # The copy of the shells under the tilted law

Section 11, Step 6g (`12-order.tex:370`). Let `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)`, and let all the shells of the
tilt have scales `> l`, so that the density `dP_K/dP` is `𝒢`-measurable. `tiltCopyLaw` is the law of the pair
`(ω', ω)`, where `ω'` has the law `P_K` and `ω` is its copy conditionally independent given `𝒢`. **The first
coordinate is `ω'`, the second is the copy `ω`.**

* `exists_tiltCopyLaw_density`, `tiltCopyLaw_eq_excopyLaw`: the law of the pair is the density at `ω'`
  times the law of the pair for `P`, and is the law of the copy for `P_K`.
* `tiltCopyLaw_map_fst`, `tiltCopyLaw_map_snd`: both marginals are `P_K`.
* `tiltCopyLaw_ae_gt`, `tiltCopyLaw_ae_le`: the shells `> l`, and the others off `Q`, agree.
* `condLExp_shellTilt_ae_eq`: the conditional expectations under `P_K` and `P` agree.
* `tiltCopyLaw_lintegral_mul_condLExp`: `E_K[f(ω) | σ(ω') ∨ 𝒰_w(ω)] = E[f | 𝒰_w](ω)` for a window `w` with
  `N_{ρ₂}(w)⁻ ⊆ Q`, so that `𝒢 ⊆ 𝒰_w`.
* `tiltCopyLaw_setLIntegral_freeze`: the shells `≤ l` on `N_1(w)`, evaluated at `ω`, are independent of
  `σ(ω') ∨ 𝒰_w(ω)` and have their law under `P`.
* `tiltCopyLaw_setLIntegral_le`: a bound of `E[f | 𝒢]` bounds the mean of `f(ω)` on the events of `ω'`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

variable {d : ℕ} [NeZero d]

/-- The law of the pair `(ω', ω)`: `ω'` has the tilted law and `ω` is its conditional copy given the
shells above `l` and the shells up to `l` off `Q`. -/
@[expose] noncomputable def tiltCopyLaw (M : ABKModel d) (cstar : ℝ) (r : ℕ) (x₀ : Vec d)
    (I : Finset ℤ) (K : ℝ) (l : ℤ) (Q : Set (Vec d)) :
    Measure ((ℤ → ShellField d) × (ℤ → ShellField d)) :=
  (exjLaw M l Q).tilted fun q ↦ ∑ k ∈ I, K * shellStrain cstar M.gamma r x₀ k (q.1 k)

variable (M : ABKModel d) (cstar : ℝ) (r : ℕ) (x₀ : Vec d) {I : Finset ℤ} (K : ℝ) {l : ℤ}
  (Q : Set (Vec d))

/-- **The density.** If the shells of the tilt have scales `> l`, the density `D` of the tilted law is
measurable for the outside σ-algebra, and the law of the pair is `D(ω')` times the law for `P`. -/
theorem exists_tiltCopyLaw_density (hI : ∀ k ∈ I, l < k) :
    ∃ D : (ℤ → ShellField d) → ℝ≥0∞, Measurable[exjAlg l Q] D ∧ (∀ ω, D ω ≠ ∞) ∧
      shellTilt M cstar r x₀ I K = M.P.toMeasure.withDensity D ∧
      tiltCopyLaw M cstar r x₀ I K l Q = (exjLaw M l Q).withDensity fun q ↦ D q.1 := by
  let S : (ℤ → ShellField d) → ℝ := fun ω ↦ ∑ k ∈ I, K * shellStrain cstar M.gamma r x₀ k (ω k)
  have hS : Measurable[exjAlg l Q] S := by
    let : MeasurableSpace (ℤ → ShellField d) := exjAlg l Q
    refine Finset.measurable_fun_sum _ fun k hk ↦ Measurable.const_mul ?_ K
    refine (measurable_shellStrain cstar M.gamma r x₀ k).comp ?_
    exact measurable_iff_comap_le.2 (le_sup_of_le_left (le_iSup₂_of_le k (hI k hk) le_rfl))
  have hS' : Measurable S := hS.mono (exjAlg_le_pi l Q) le_rfl
  refine ⟨fun ω ↦ ENNReal.ofReal (Real.exp (S ω) / ∫ ω, Real.exp (S ω) ∂M.P.toMeasure), ?_,
    fun _ ↦ ENNReal.ofReal_ne_top, rfl, ?_⟩
  · let : MeasurableSpace (ℤ → ShellField d) := exjAlg l Q
    exact (hS.exp.div_const _).ennreal_ofReal
  · have h : ∫ q, Real.exp (S q.1) ∂exjLaw M l Q = ∫ ω, Real.exp (S ω) ∂M.P.toMeasure := by
      rw [← exjLaw_map_fst M l Q,
        integral_map measurable_fst.aemeasurable hS'.exp.aestronglyMeasurable]
    rw [← h]
    rfl

theorem tiltCopyLaw_absolutelyContinuous :
    tiltCopyLaw M cstar r x₀ I K l Q ≪ exjLaw M l Q := by
  unfold tiltCopyLaw
  exact tilted_absolutelyContinuous _ _

/-- **The copy under the tilt**: the law of the pair is the law of the conditional copy for `P_K`. -/
theorem tiltCopyLaw_eq_excopyLaw (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r x₀ I K)] :
    tiltCopyLaw M cstar r x₀ I K l Q = excopyLaw (shellTilt M cstar r x₀ I K) (exjAlg_le_pi l Q) := by
  obtain ⟨D, hD, -, h1, h2⟩ := exists_tiltCopyLaw_density M cstar r x₀ K Q hI
  exact h2.trans (excopyLaw_eq_withDensity M.P.toMeasure _ (exjAlg_le_pi l Q) hD h1).symm

theorem isProbabilityMeasure_tiltCopyLaw (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r x₀ I K)] :
    IsProbabilityMeasure (tiltCopyLaw M cstar r x₀ I K l Q) := by
  rw [tiltCopyLaw_eq_excopyLaw M cstar r x₀ K Q hI]
  infer_instance

/-- The sample `ω'` has the tilted law. -/
theorem tiltCopyLaw_map_fst (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r x₀ I K)] :
    (tiltCopyLaw M cstar r x₀ I K l Q).map Prod.fst = shellTilt M cstar r x₀ I K := by
  rw [tiltCopyLaw_eq_excopyLaw M cstar r x₀ K Q hI, excopy_map_fst]

/-- The copy `ω` has the tilted law. -/
theorem tiltCopyLaw_map_snd (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r x₀ I K)] :
    (tiltCopyLaw M cstar r x₀ I K l Q).map Prod.snd = shellTilt M cstar r x₀ I K := by
  rw [tiltCopyLaw_eq_excopyLaw M cstar r x₀ K Q hI, excopy_map_snd]

/-- Almost surely the shells of scale `> l` of the two samples agree. -/
theorem tiltCopyLaw_ae_gt :
    ∀ᵐ q ∂tiltCopyLaw M cstar r x₀ I K l Q, ∀ k, l < k → q.1 k = q.2 k :=
  (tiltCopyLaw_absolutelyContinuous M cstar r x₀ K Q).ae_le (exjLaw_ae_gt M l Q)

/-- Almost surely the shells of scale `≤ l` of the two samples agree off `Q`. -/
theorem tiltCopyLaw_ae_le :
    ∀ᵐ q ∂tiltCopyLaw M cstar r x₀ I K l Q, ∀ k ≤ l, ∀ x ∈ Qᶜ, q.1 k x = q.2 k x :=
  (tiltCopyLaw_absolutelyContinuous M cstar r x₀ K Q).ae_le (exjLaw_ae_le M l Q)

/-- The conditional expectations given the outside σ-algebra under `P_K` and under `P` agree. -/
theorem condLExp_shellTilt_ae_eq (hI : ∀ k ∈ I, l < k)
    [hP : IsProbabilityMeasure (shellTilt M cstar r x₀ I K)] {f : (ℤ → ShellField d) → ℝ≥0∞}
    (hf : AEMeasurable f M.P.toMeasure) :
    condLExp (exjAlg l Q) (shellTilt M cstar r x₀ I K) f =ᵐ[shellTilt M cstar r x₀ I K]
      condLExp (exjAlg l Q) M.P.toMeasure f := by
  obtain ⟨D, hD, -, h1, -⟩ := exists_tiltCopyLaw_density M cstar r x₀ K Q hI
  have hP' : IsProbabilityMeasure (M.P.toMeasure.withDensity D) := h1 ▸ hP
  rw [h1]
  exact condLExp_withDensity_ae_eq (exjAlg_le_pi l Q) M.P.toMeasure hD hf

omit [NeZero d] in
private theorem completedLaw_trim :
    (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
  Measure.ext fun s hs ↦ by
    rw [trim_measurableSet_eq _ hs]
    rfl

omit [NeZero d] in
/-- The outside σ-algebra `𝒢` of the cube is contained in that of the window. -/
theorem exjAlg_le_outsideSigma (w : Window d) (hQ : closure (w.nbhd (rho2 d)) ⊆ Q) :
    exjAlg w.scale Q ≤ outsideSigma M w :=
  (exjAlg_le_sigma M w.scale Q).trans (exmax_sigma_le M le_rfl (Set.compl_subset_compl.2 hQ))

/-- The events of `σ(ω') ∨ 𝒰_w(ω)` are almost measurable for the law of the pair. -/
theorem tiltCopyLaw_nullMeasurableSet (w : Window d)
    {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))}
    (hE : MeasurableSet[MeasurableSpace.pi.prod (outsideSigma M w)] E) :
    NullMeasurableSet E (tiltCopyLaw M cstar r x₀ I K l Q) :=
  (excopy_nullMeasurableSet M.P.toMeasure (exjAlg_le_pi l Q)
    (fun s hs ↦ outsideSigma_le_completedSigma M w s hs) hE).mono_ac
      (tiltCopyLaw_absolutelyContinuous M cstar r x₀ K Q)

/-- **The conditional expectation given `σ(ω') ∨ 𝒰_w(ω)`** (`12-order.tex:400`):
`E_K[f(ω) | σ(ω') ∨ 𝒰_w(ω)] = E[f | 𝒰_w](ω)`, tested with the functions `G(ω', ω)` which are measurable
for `σ(ω') ∨ 𝒰_w(ω)`. -/
theorem tiltCopyLaw_lintegral_mul_condLExp (w : Window d) (hQ : closure (w.nbhd (rho2 d)) ⊆ Q)
    (hI : ∀ k ∈ I, w.scale < k) {G : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ≥0∞}
    (hG : Measurable[MeasurableSpace.pi.prod (outsideSigma M w)] G)
    {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : AEMeasurable f M.P.toMeasure) :
    ∫⁻ q, G q * f q.2 ∂tiltCopyLaw M cstar r x₀ I K w.scale Q =
      ∫⁻ q, G q * condLExp (outsideSigma M w) (completedLaw M) f q.2
        ∂tiltCopyLaw M cstar r x₀ I K w.scale Q := by
  obtain ⟨D, hD, hD', -, h2⟩ := exists_tiltCopyLaw_density M cstar r x₀ K Q hI
  rw [h2]
  exact excopy_density_lintegral_mul_condLExp M.P.toMeasure (exjAlg_le_pi w.scale Q)
    (exjAlg_le_outsideSigma M Q w hQ) (outsideSigma_le_completedSigma M w) (pi_le_completedSigma M)
    (fun _ hs ↦ hs) (completedLaw_trim M) (hD.mono (exjAlg_le_pi w.scale Q) le_rfl) hD' hG hf

/-- **Freezing** (`12-order.tex:400`). The σ-algebra `𝓕_{≤l}(N_1(w))` contains the local variables of
the window and is independent of `𝒰_w`. For an event `E` of `σ(ω') ∨ 𝒰_w(ω)` and a function `Φ(ω', η)`
measurable for `σ(ω') ⊗ 𝓕_{≤l}(N_1(w))`, the integral of `Φ(ω', ω)` over `E` is that of the mean of
`Φ(ω', η)` over `η` with the law `P`. -/
theorem tiltCopyLaw_setLIntegral_freeze {γ : ℝ} (hM : IsShellModel M γ cstar) (w : Window d)
    (hQ : closure (w.nbhd (rho2 d)) ⊆ Q) (hI : ∀ k ∈ I, w.scale < k)
    {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))}
    (hE : MeasurableSet[MeasurableSpace.pi.prod (outsideSigma M w)] E)
    {Φ : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ≥0∞}
    (hΦ : Measurable[MeasurableSpace.pi.prod (insideSigma M w)] Φ) :
    ∫⁻ q in E, Φ q ∂tiltCopyLaw M cstar r x₀ I K w.scale Q =
      ∫⁻ q in E, (∫⁻ η, Φ (q.1, η) ∂M.P.toMeasure) ∂tiltCopyLaw M cstar r x₀ I K w.scale Q := by
  obtain ⟨D, hD, hD', -, h2⟩ := exists_tiltCopyLaw_density M cstar r x₀ K Q hI
  have hind := indep_insideSigma_outsideSigma M hM.2.2 w
  rw [h2]
  exact excopy_density_setLIntegral_freeze M.P.toMeasure (exjAlg_le_pi w.scale Q)
    (exjAlg_le_outsideSigma M Q w hQ) (outsideSigma_le_completedSigma M w)
    (sigmaLE_le_completedSigma M _ _) (pi_le_completedSigma M)
    (fun _ hs ↦ hs) (completedLaw_trim M) ((Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind))
    (hD.mono (exjAlg_le_pi w.scale Q) le_rfl) hD' hE hΦ

/-- **The conditional mean given `ω'`** (`12-order.tex:382`): a bound of `E[f | 𝒢]` by a constant
bounds the mean of `f(ω)` over an event of `ω'`. -/
theorem tiltCopyLaw_setLIntegral_le {l : ℤ} (hI : ∀ k ∈ I, l < k)
    [IsProbabilityMeasure (shellTilt M cstar r x₀ I K)] {c : ℝ≥0∞}
    {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : AEMeasurable f M.P.toMeasure)
    (hc : ∀ᵐ ω ∂completedLaw M,
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) f ω ≤ c)
    {E : Set (ℤ → ShellField d)} (hE : MeasurableSet E) :
    ∫⁻ q in Prod.fst ⁻¹' E, f q.2 ∂tiltCopyLaw M cstar r x₀ I K l Q ≤
      c * shellTilt M cstar r x₀ I K E := by
  have hle : sigmaGT M l ⊔ sigmaLE M l Qᶜ ≤ completedSigma M :=
    sup_le (completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le))
      (sigmaLE_le_completedSigma M _ _)
  obtain ⟨D, hD, hD', -, h2⟩ := exists_tiltCopyLaw_density M cstar r x₀ K Q hI
  have hE1 : Measurable (E.indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)) := measurable_one.indicator hE
  have h := excopy_density_lintegral_mul_condLExp M.P.toMeasure (exjAlg_le_pi l Q)
    (exjAlg_le_sigma M l Q) hle (pi_le_completedSigma M) (fun _ hs ↦ hs) (completedLaw_trim M)
    (hD.mono (exjAlg_le_pi l Q) le_rfl) hD' (hE1.comp (@measurable_fst _ _ MeasurableSpace.pi
      (sigmaGT M l ⊔ sigmaLE M l Qᶜ))) hf
  have hc' : ∀ᵐ q ∂(exjLaw M l Q).withDensity fun q ↦ D q.1,
      condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) f q.2 ≤ c := by
    have h1 : ∀ᵐ ω ∂M.P.toMeasure,
        condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) f ω ≤ c := ae_iff.2 (ae_iff.1 hc)
    rw [← exjLaw_map_snd M l Q] at h1
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_of_ae_map measurable_snd.aemeasurable h1)
  have hset (g : (ℤ → ShellField d) → ℝ≥0∞) :
      ∫⁻ q in Prod.fst ⁻¹' E, g q.2 ∂tiltCopyLaw M cstar r x₀ I K l Q =
        ∫⁻ q, E.indicator 1 q.1 * g q.2 ∂tiltCopyLaw M cstar r x₀ I K l Q := by
    rw [← lintegral_indicator (measurable_fst hE)]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q.1 ∈ E
    · simp [hq]
    · simp [hq]
  calc _ = ∫⁻ q, E.indicator 1 q.1 * f q.2 ∂tiltCopyLaw M cstar r x₀ I K l Q := hset f
    _ = ∫⁻ q, E.indicator 1 q.1 * condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) f q.2
          ∂tiltCopyLaw M cstar r x₀ I K l Q := by rw [h2]; exact h
    _ ≤ ∫⁻ q, E.indicator 1 q.1 * c ∂tiltCopyLaw M cstar r x₀ I K l Q := by
        rw [h2]
        exact lintegral_mono_ae (hc'.mono fun q hq ↦ mul_le_mul' le_rfl hq)
    _ = ∫⁻ ω, E.indicator 1 ω * c ∂shellTilt M cstar r x₀ I K := by
        rw [← tiltCopyLaw_map_fst M cstar r x₀ K Q hI,
          lintegral_map (hE1.mul_const c) measurable_fst]
    _ = _ := by rw [lintegral_mul_const _ hE1, lintegral_indicator_one hE, mul_comm]

end QuenchedIntermittency.OrderLowerCopy
