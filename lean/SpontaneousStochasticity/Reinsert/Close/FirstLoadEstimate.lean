module

public import SpontaneousStochasticity.Reinsert.Close.CenteredLoadVersion
public import Algsuperdiff.Section3.Cutoff.Finite
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Reinsert.FirstLoadMoments
import SpontaneousStochasticity.Reinsert.LoadAssembly
import SpontaneousStochasticity.Blocksetup.ForcingHolder
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The subcritical probability moments of the two-term first-order loads -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_load_finite_holder {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℝ≥0∞} (h : MemLp N 24 μ) : ∀ᵐ ω ∂μ, N ω < ∞ := by
  have hn := h.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h.aestronglyMeasurable] at hn
  simp only [enorm_eq_self, ENNReal.toReal_ofNat] at hn
  have hi : (∫⁻ ω, (N ω) ^ (24 : ℝ) ∂μ) ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at hn
    exact hn rfl
  filter_upwards [ae_lt_top' (h.aemeasurable.pow_const (24 : ℝ)) hi] with ω hw
  by_contra! htop
  rw [top_unique htop, ENNReal.top_rpow_of_pos (by norm_num)] at hw
  exact (lt_irrefl ∞) hw

private theorem reinsertion_load_scale_gauge {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {q : ℝ≥0∞} {H : Ω → ℝ≥0∞} (hH : MemLp H q μ) (C : ℝ) :
    MemLp (fun ω => ENNReal.ofReal C * H ω) q μ ∧
      eLpNorm (fun ω => ENNReal.ofReal C * H ω) q μ ≤ ENNReal.ofReal C * eLpNorm H q μ := by
  have hm := (aemeasurable_const.mul hH.aemeasurable :
    AEMeasurable (fun ω => ENNReal.ofReal C * H ω) μ).aestronglyMeasurable
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q (g := H) (c := ENNReal.ofReal C) hm
    (Filter.Eventually.of_forall fun ω => by simp only [enorm_eq_self, Pi.mul_apply, le_refl])
  exact ⟨memLp_iff.mpr (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH.eLpNorm_lt_top)), h⟩

private theorem reinsertion_band_load_conditions {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {U : Set (Vec d)} (hU : IsOpen U)
    [IsFiniteMeasure (volumeMeasureOn U)] (T : Ω → ShellSequence d) (hT : Measurable T)
    (a b : ℤ) (w : Ω → H1Function U)
    (hw : @AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U) :
    let H : Ω → CoeffField d := fun ω => finiteShellIncrement (T ω) a b
    ∃ G : Ω → Vec d → Vec d, Measurable (Function.uncurry G) ∧
      ∀ᵐ ω ∂μ, Set.EqOn (G ω) (reinsertionCenteredLoad U (H ω) (w ω).toFun) U ∧
        ContinuousOn (reinsertionCenteredLoad U (H ω) (w ω).toFun) U := by
  intro H
  have hpair : Measurable (fun p : Ω × Vec d => (T p.1, p.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  have hb := reinsertion_finite_band_divergence_measurable (d := d) a b
  have hd := hb.comp hpair
  have he : Function.uncurry (fun ω => blockColumnDivergence (H ω)) =
      (Function.uncurry (fun ω : ShellSequence d =>
        blockColumnDivergence (finiteShellIncrement ω a b : CoeffField d))) ∘
        (fun p : Ω × Vec d => (T p.1, p.2)) := rfl
  rw [← he] at hd
  refine exists_reinsertion_centered_load_version hU H w hw hc hd (fun ω => ?_)
  exact (reinsertion_finite_band_divergence_continuous (T ω) a b).continuousOn

/-- The subcritical load estimate at sections/05-contraction.tex:321 for
two finite increments, allowing different sample orientations in the
lower and upper ranges. The terms are centered separately on the same cube. -/
theorem exists_reinsertion_first_load_sum_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        (m j : ℤ), m ≤ j → j ≤ m + 3 →
        ∀ (z : Vec d) (σ β : ℝ), 0 < σ → 0 ≤ β → β ≤ 1 / 4 →
        let U := openCube z ((3 : ℝ) ^ j)
        ∀ (Ta Tb : Ω → ShellSequence d), Measurable Ta → Measurable Tb →
        ∀ (a b c k : ℤ),
        let A : Ω → CoeffField d := fun ω => finiteShellIncrement (Ta ω) a b
        let B : Ω → CoeffField d := fun ω => finiteShellIncrement (Tb ω) c k
        ∀ (u v : Ω → H1Function U),
        (@AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) μ) →
        (@AEMeasurable _ _ (borel _) _ (fun ω => (v ω).toScalarL2) μ) →
        (∀ᵐ ω ∂μ, ContinuousOn (u ω).toFun U) → (∀ᵐ ω ∂μ, ContinuousOn (v ω).toFun U) →
        let N := fun (w : Ω → H1Function U) ω =>
          ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
            Pairing.pairingHolderSeminormOn U (1 - β) (w ω).toFun
        MemLp (N u) 24 μ → MemLp (N v) 24 μ →
        let H := fun (D : Ω → CoeffField d) ω => forcingHolderGauge m σ U (D ω)
        let F := fun ω => reinsertionCenteredLoad U (A ω) (u ω).toFun +
          reinsertionCenteredLoad U (B ω) (v ω).toFun
        let L := reinsertionScaledLoadSeminorm m j z σ β ∘ F
        ∀ p : ℝ, 1 ≤ p → p < 24 →
          let q := ENNReal.ofReal (24 * p / (24 - p))
          MemLp (H A) q μ → MemLp (H B) q μ →
          MemLp L (ENNReal.ofReal p) μ ∧ eLpNorm L (ENNReal.ofReal p) μ ≤
            ENNReal.ofReal C *
              (eLpNorm (H A) q μ * eLpNorm (N u) 24 μ +
                eLpNorm (H B) q μ * eLpNorm (N v) 24 μ) := by
  obtain ⟨C, hC, HC⟩ :=
    reinsertion_first_centered_load_moment_cond SpontaneousStochasticity.Blocksetup.forcingHolderStmt_cond d
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ m j hmj hj z σ β hσ hβ hβ' U Ta Tb hTa hTb a b c k A B u v hu hv huc hvc
    N huN hvN H F L p hp hp₂₄ q hA hB
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨G, hG, heG⟩ := reinsertion_band_load_conditions hU.isOpen Ta hTa a b u hu huc
  obtain ⟨J, hJ, heJ⟩ := reinsertion_band_load_conditions hU.isOpen Tb hTb c k v hv hvc
  let LA := fun ω => reinsertionCenteredLoad U (A ω) (u ω).toFun
  let LB := fun ω => reinsertionCenteredLoad U (B ω) (v ω).toFun
  have hLa := reinsertion_load_seminorm_aemeasurable m j z σ β LA G hG heG
  have hLb := reinsertion_load_seminorm_aemeasurable m j z σ β LB J hJ heJ
  have hL : AEMeasurable L μ := reinsertion_load_seminorm_aemeasurable m j z σ β F
    (fun ω x => G ω x + J ω x) (hG.add hJ) (by
      filter_upwards [heG, heJ] with ω ha hb
      exact ⟨fun x hx => congrArg₂ (· + ·) (ha.1 hx) (hb.1 hx), ha.2.add hb.2⟩)
  have hfin (w : Ω → H1Function U) (hwN : MemLp (N w) 24 μ) :
      ∀ᵐ ω ∂μ, Pairing.pairingHolderSeminormOn U (1 - β) (w ω).toFun < ∞ := by
    filter_upwards [reinsertion_load_finite_holder hwN] with ω hw
    by_contra! ht
    change ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * _ < ∞ at hw
    rw [top_unique ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hw
    exact (lt_irrefl ∞) hw
  have hAc : ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (A ω) U ∧
      (∀ x ∈ U, (A ω x).transpose = -A ω x) ∧
        Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun < ∞ :=
    (hfin u huN).mono fun ω h => ⟨(reinsertion_finite_band_contDiff (Ta ω) a b).contDiffOn,
      fun x _ => finiteShellIncrement_skew (Ta ω) a b x, h⟩
  have hBc : ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (B ω) U ∧
      (∀ x ∈ U, (B ω x).transpose = -B ω x) ∧
        Pairing.pairingHolderSeminormOn U (1 - β) (v ω).toFun < ∞ :=
    (hfin v hvN).mono fun ω h => ⟨(reinsertion_finite_band_contDiff (Tb ω) c k).contDiffOn,
      fun x _ => finiteShellIncrement_skew (Tb ω) c k x, h⟩
  obtain ⟨hAg, hAgn⟩ := reinsertion_load_scale_gauge hA C
  obtain ⟨hBg, hBgn⟩ := reinsertion_load_scale_gauge hB C
  obtain ⟨hLA, hLAn⟩ := HC m j hmj hj z σ β hσ hβ hβ' A (fun ω => (u ω).toFun)
    hAc p hp hp₂₄ hLa hAg huN
  obtain ⟨hLB, hLBn⟩ := HC m j hmj hj z σ β hσ hβ hβ' B (fun ω => (v ω).toFun)
    hBc p hp hp₂₄ hLb hBg hvN
  obtain ⟨hLp, hLn⟩ := reinsertion_scaled_load_sum_moment
    (ENNReal.one_le_ofReal.mpr hp) m j z σ β LA LB hL hLA hLB
  refine ⟨hLp, hLn.trans ((add_le_add hLAn hLBn).trans ?_)⟩
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  gcongr

end SpontaneousStochasticity.Reinsert
