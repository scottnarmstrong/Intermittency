module

public import SpontaneousStochasticity.Reinsert.Close.EvenWeakLoad
import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import SpontaneousStochasticity.Reinsert.Close.MixedPotential
import SpontaneousStochasticity.Reinsert.Close.HolderCoverMoment
import SpontaneousStochasticity.Reinsert.Close.HolderClosure
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.EvenLoad
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Blocksetup.PotentialHolderMeasurability
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The even loads on the interior readout cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge Radial
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

/-- Restricting the observation window preserves the bound on a normalized Hölder seminorm. -/
theorem reinsertion_holder_window_moment {d : ℕ} {U Q : Set (Vec d)}
    (hU : IsOpen U) (hUQ : U ⊆ Q) [IsFiniteMeasure (volumeMeasureOn U)]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (p : ℝ≥0∞)
    (α : ℝ) (hα : 0 ≤ α) (c : ℝ≥0∞) (w : Ω → H1Function Q)
    (hwm : @AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ)
    (hwC : ∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun Q) :
    let N (V : Set (Vec d)) (ω : Ω) := c * Pairing.pairingHolderSeminormOn V α (w ω).toFun
    MemLp (N Q) p μ → MemLp (N U) p μ ∧ eLpNorm (N U) p μ ≤ eLpNorm (N Q) p μ := by
  intro N hN
  let v (ω : Ω) := (w ω).restrict hU hUQ
  have hv := reinsertion_holder_restrict_measurable hUQ hU hwm
  have hc : ∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U := hwC.mono fun _ hw => hw.mono hUQ
  have hmV : AEMeasurable (fun ω => Pairing.pairingHolderSeminormOn U α (v ω).toFun) μ :=
    SpontaneousStochasticity.Blocksetup.blocksetup_holder_aemeasurable Set.Subset.rfl hU hα hv hc
  have hm : AEMeasurable (N U) μ := aemeasurable_const.mul hmV
  have hp (ω : Ω) : ‖N U ω‖ₑ ≤ ‖N Q ω‖ₑ := by
    rw [enorm_eq_self, enorm_eq_self]
    exact mul_le_mul_right (reinsertion_holder_mono hUQ α (w ω).toFun) c
  have hn := eLpNorm_mono_enorm_ae (p := p) hm.aestronglyMeasurable (Filter.Eventually.of_forall hp)
  exact ⟨memLp_iff.mpr (hn.trans_lt hN.eLpNorm_lt_top), hn⟩

/-- Regularity and measurability of a centered load from a single finite shell band. -/
theorem reinsertion_centered_band_load_data {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (m j : ℤ) (z : Vec d) (β : ℝ) (T : Ω → ShellSequence d) (hT : Measurable T)
    (a b : ℤ) :
    let U := openCube z ((3 : ℝ) ^ j)
    let K (ω : Ω) : CoeffField d := finiteShellIncrement (T ω) a b
    ∀ (u : Ω → H1Function U),
      (@AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ) →
      (∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U) →
      let N (ω : Ω) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun
      MemLp N 6 μ →
      let G (ω : Ω) := reinsertionCenteredLoad U (K ω) (u ω).toFun
      (∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (K ω) U ∧
        (∀ x ∈ U, (K ω x).transpose = -K ω x) ∧
        Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun < ∞) ∧
      ∃ (G' : Ω → Vec d → Vec d), Measurable (Function.uncurry G') ∧
        ∀ᵐ ω ∂μ, Set.EqOn (G' ω) (G ω) U ∧ ContinuousOn (G ω) U := by
  intro U K u hum huC N hN G
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hM := (reinsertion_finite_band_divergence_measurable (d := d) a b).comp
    ((hT.comp measurable_fst).prodMk measurable_snd)
  have hC (ω : Ω) : ContinuousOn (blockColumnDivergence (K ω)) U := (reinsertion_finite_band_divergence_continuous (T ω) a b).continuousOn
  refine ⟨?_, exists_reinsertion_centered_load_version hU.isOpen K u hum huC hM hC⟩
  filter_upwards [reinsertion_readout_ae_finite (by norm_num) (by norm_num) hN] with ω hw
  refine ⟨(reinsertion_finite_band_contDiff (T ω) a b).contDiffOn,
    fun x _ => finiteShellIncrement_skew (T ω) a b x, ?_⟩
  by_contra! htop
  have hc : ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  change ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
    Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun < ∞ at hw
  rw [top_unique htop, ENNReal.mul_top hc] at hw
  exact (lt_irrefl ∞) hw

/-- On either readout cube, the even cutoff equation has its actual
centered load continuous on the closed cube and in (L^{24/5}) for the
two scaled load seminorms. -/
theorem exists_reinsertion_interior_even_load (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ (j : ℤ), m + 1 ≤ j → j ≤ m + 2 → ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let U := openCube z ((3 : ℝ) ^ j)
    let a (ω : OmegaReg d γ) := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let k (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T ω).1 m (m + h₀)
    let b (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∃ (δ : Bool → OmegaReg d γ → H1Function U) (G : OmegaReg d γ → Vec d → Vec d),
      let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
      let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
      let N := reinsertionScaledLoadSeminorm m j z σ β ∘ G
      (@AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) ∧
      (∀ᵐ ω ∂μ, (∀ s : Bool, (δ s ω).grad =ᵐ[volumeMeasureOn U] fun x =>
        (shellRealization (F (some s)) (T ω).1 x).toVec -
        (shellRealization (F none) (T ω).1 x).toVec) ∧ ContinuousOn (w ω).toFun (closure U) ∧
        Set.EqOn (G ω) (reinsertionCenteredLoad U (k ω) (v ω).toFun +
          reinsertionCenteredLoad U (b ω) (w ω).toFun) U ∧
        ContinuousOn (G ω) (closure U) ∧ IsDivFormWeakSolutionOn (a ω) U (w ω) (G ω)) ∧
      (MemLp N (ENNReal.ofReal (24 / 5)) μ ∧
        eLpNorm N (ENNReal.ofReal (24 / 5)) μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ)))) ∧
      (∃ G' : OmegaReg d γ → Vec d → Vec d, Measurable (Function.uncurry G') ∧
        ∀ᵐ ω ∂μ, Set.EqOn (G' ω) (G ω) U) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Ch, g₁, hCh, hg₁, h32, HC⟩ :=
    exists_reinsertion_first_holder_cover d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ := reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cs, hCs, HS⟩ := HS 24 (by norm_num)
  obtain ⟨Ca, hCa, HA⟩ := exists_reinsertion_centered_even_load_bound d
  let C := Ca * (4 * Cs * Ch)
  refine ⟨C, min g₁ g₂, by dsimp only [C]; positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he F hF j hmj hjm adjoint μ T U a k b
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let Q := openCube z ((3 : ℝ) ^ (m + 3))
  let r := (3 : ℝ) ^ j
  have hU := Resolvent.killed_openCube_domain z r
  have hQ := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 3))
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hsub : closure U ⊆ Q := by
    change closure (openCube z r) ⊆ openCube z ((3 : ℝ) ^ (m + 3))
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity),
      closure_ball _ (by positivity : r / 2 ≠ 0)]
    exact Metric.closedBall_subset_ball (div_lt_div_of_pos_right
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hUQ : U ⊆ Q := subset_closure.trans hsub
  have hβ : 0 ≤ β := mul_nonneg (zero_le_one.trans hr.2.1) (Real.sqrt_nonneg _)
  have hβ' : β ≤ 1 / 4 := le_trans (le_add_of_nonneg_right hg.le) hr.2.2.1
  have hα : 0 ≤ 1 - β := by linarith
  have hσ := (effectiveDiffusivity P hP m ν).2
  have HD (s : Bool) := HC γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb
    e z he (m + 3) (by omega) le_rfl F hF adjoint s
  choose D hDm hDG hDp hDn using HD
  let δ (s : Bool) (ω : OmegaReg d γ) := (D s ω).restrict hU.isOpen hUQ
  have hδ (s : Bool) : ∀ᵐ ω ∂μ, (δ s ω).grad =ᵐ[volumeMeasureOn U] fun x =>
      (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec :=
    (hDG s).mono fun _ hw => hw.2.filter_mono (ae_mono (Measure.restrict_mono_set volume hUQ))
  have hδm (s : Bool) := reinsertion_holder_restrict_measurable hUQ hU.isOpen (hDm s)
  have hδC (s : Bool) : ∀ᵐ ω ∂μ, ContinuousOn (δ s ω).toFun (closure U) :=
    (hDG s).mono fun _ hw => hw.1.mono hsub
  have hδp (s : Bool) := reinsertion_holder_window_moment hU.isOpen hUQ 6 (1 - β) hα
    (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))) (D s) (hDm s)
    ((hDG s).mono fun _ hw => hw.1) (hDp s)
  let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
  let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
  let G (ω : OmegaReg d γ) := reinsertionCenteredLoad U (k ω) (v ω).toFun +
    reinsertionCenteredLoad U (b ω) (w ω).toFun
  have hmix := reinsertion_half_potential_moment hU.isOpen (1 - β) hα
    (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))) (δ false) (δ true)
    (hδm false) (hδm true) ((hδC false).mono fun _ hc => hc.mono subset_closure)
    ((hδC true).mono fun _ hc => hc.mono subset_closure) (hδp false).1 (hδp true).1
  obtain ⟨hwm, hwC, hwp, hwn⟩ := hmix false
  obtain ⟨hvm, hvC, hvp, hvn⟩ := hmix true
  simp only [Bool.false_eq_true, ite_false, one_smul] at hwm hwC hwp hwn
  simp only [ite_true] at hvm hvC hvp hvn
  have hT := (reinsertion_regular_orientation_preserving P hP adjoint).measurable
  obtain ⟨hkv, f, hf, hfEq⟩ := reinsertion_centered_band_load_data m j z β (Subtype.val ∘ T) hT
    m (m + h₀) v hvm hvC hvp
  obtain ⟨hbw, g, hg', hG⟩ := reinsertion_centered_band_load_data m j z β (Subtype.val ∘ T) hT
    (m + h₀) (m + h) w hwm hwC hwp
  let N := reinsertionScaledLoadSeminorm m j z σ β
  let F₁ (ω : OmegaReg d γ) := reinsertionCenteredLoad U (k ω) (v ω).toFun
  let F₂ (ω : OmegaReg d γ) := reinsertionCenteredLoad U (b ω) (w ω).toFun
  have hFG : ∀ᵐ ω ∂μ, Set.EqOn ((f + g) ω) (G ω) U ∧ ContinuousOn (G ω) U := by
    filter_upwards [hfEq, hG] with ω hfω hgω
    exact ⟨fun x hx => congrArg₂ (· + ·) (hfω.1 hx) (hgω.1 hx), hfω.2.add hgω.2⟩
  obtain ⟨⟨hK, hKn⟩, ⟨hB, hBn⟩, _⟩ :=
    HS γ c1 (hγ.trans (min_le_right _ _)) hr P hP ν m h₀ hb z j adjoint (by omega) (by omega)
  rw [ENNReal.ofReal_ofNat] at hK hKn hB hBn
  have hn₁ := reinsertion_load_seminorm_aemeasurable m j z σ β F₁ f hf hfEq
  have hn₂ := reinsertion_load_seminorm_aemeasurable m j z σ β F₂ g hg' hG
  have hn := reinsertion_load_seminorm_aemeasurable m j z σ β G (f + g) (hf.add hg') hFG
  obtain ⟨⟨hLp, hLn⟩, _, _⟩ :=
    HA m j (by omega) (by omega) z σ β hσ hβ hβ' k b (fun ω => (v ω).toFun) (fun ω => (w ω).toFun)
    0 hkv hbw hK hB hvp hwp (MemLp.zero : MemLp (0 : OmegaReg d γ → ℝ≥0∞) 48 μ) hn₁ hn₂ hn
  have hh₀ : 0 ≤ h₀ := le_trans (by norm_num) hb.2.2.2.2.1
  have h₀h : h₀ ≤ h := by have H := hb.2.2.2.2.2; omega
  have hWeak := reinsertion_even_cutoff_equation_of_corrections hg hP ν m h h₀ j hh₀ h₀h e z
    F hF adjoint δ (ae_all_iff.2 hδ)
  refine ⟨δ, G, hwm, ?_, ⟨hLp, ?_⟩, f + g, hf.add hg', hFG.mono fun _ h => h.1⟩
  · filter_upwards [ae_all_iff.2 hδ, hδC false, hδC true, hWeak] with ω hω hCf hCt hW
    have hc : ContinuousOn ((δ false ω).toFun) (closure U) := hCf
    have hv : ContinuousOn (v ω).toFun (closure U) := by
      simp only [v, H1Function.smul_toFun, H1Function.add_toFun]
      exact (hc.add (hCt.const_smul (-1 : ℝ))).const_smul (1 / 2 : ℝ)
    have hw : ContinuousOn (w ω).toFun (closure U) := by
      simp only [w, H1Function.smul_toFun, H1Function.add_toFun]
      exact (hc.add hCt).const_smul (1 / 2 : ℝ)
    exact ⟨hω, hw, (fun _ _ => rfl), ((hv.sub continuousOn_const).smul
      (reinsertion_finite_band_divergence_continuous (T ω).1 m (m + h₀)).continuousOn).add
      ((hw.sub continuousOn_const).smul
        (reinsertion_finite_band_divergence_continuous (T ω).1 (m + h₀) (m + h)).continuousOn), hW⟩
  · let x := γ * (h₀ : ℝ)
    have hx : 0 ≤ x := mul_nonneg hg.le (by exact_mod_cast hh₀)
    have hrx : Real.sqrt γ ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hb.2.2.2.2.1))
    have hdecay : (3 : ℝ) ^ (-h₀) ≤ 1 := by
      rw [← zpow_zero (3 : ℝ)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hKn' := hKn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrx hCs.le))
    have hBn' := hBn.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_of_le_one_right (by positivity) hdecay).trans (mul_le_mul_of_nonneg_left hrx hCs.le)))
    have hh := add_le_add ((hδp false).2.trans (hDn false)) ((hδp true).2.trans (hDn true))
    refine hLn.trans ((mul_le_mul_right (add_le_add (mul_le_mul' hKn' (hvn.trans hh))
      (mul_le_mul' hBn' (hwn.trans hh))) _).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hCa.le]
    congr 1
    dsimp only [C]
    rw [show Ca *
        (Cs * Real.sqrt x * (Ch * Real.sqrt x + Ch * Real.sqrt x) +
         Cs * Real.sqrt x * (Ch * Real.sqrt x + Ch * Real.sqrt x)) =
        Ca * (4 * Cs * Ch) * (Real.sqrt x) ^ 2 by ring, Real.sq_sqrt hx]

end SpontaneousStochasticity.Reinsert
