module

public import SpontaneousStochasticity.Reinsert.Close.HolderPatch
import SpontaneousStochasticity.Reinsert.HolderChaining
import SpontaneousStochasticity.Blocksetup.PotentialHolderMeasurability
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Blocksetup.PotentialMeasurability
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The finite-cover moment for a common large-cube potential -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Blocksetup
open scoped ENNReal

private theorem reinsertion_holder_containing_cube {d : ℕ} (S : Finset (Vec d))
    (z : Vec d) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ ℓ : ℤ,
      openCube z R ⊆ openCube z ((3 : ℝ) ^ ℓ) ∧
        ∀ a ∈ S, openCube (z + r • a) r ⊆ openCube z ((3 : ℝ) ^ ℓ) := by
  let A := ∑ a ∈ S, ‖a‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R + 2 * r * (1 + A)) (by norm_num : (1 : ℝ) < 3)
  refine ⟨(n : ℤ), ?_, fun a ha x hx => ?_⟩
  · rw [zpow_natCast, Classical.openCube_eq_supBall _ hR,
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (by linarith only [hn, mul_nonneg hr.le (by linarith only [hA] :
      0 ≤ 1 + A)])
  · rw [Classical.openCube_eq_supBall _ hr, Metric.mem_ball] at hx
    rw [zpow_natCast, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball]
    have haA : ‖a‖ ≤ A := Finset.single_le_sum (fun b _ => norm_nonneg b) ha
    have hc : dist (z + r • a) z = r * ‖a‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hd := dist_triangle x (z + r • a) z
    rw [hc] at hd
    linarith only [hd, hx, hn, hR, hr, mul_le_mul_of_nonneg_left haA hr.le]

private theorem reinsertion_holder_finite {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞)
    (h : MemLp f p μ) : ∀ᵐ ω ∂μ, f ω < ∞ := by
  have hn := h.eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt h.aestronglyMeasurable] at hn
  simp only [enorm_eq_self] at hn
  have hpos := ENNReal.toReal_pos hp hpt
  have hi : (∫⁻ ω, (f ω) ^ p.toReal ∂μ) ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (by positivity)] at hn
    exact hn rfl
  filter_upwards [ae_lt_top' (h.aemeasurable.pow_const p.toReal) hi] with ω hw
  by_contra! htop
  rw [top_unique htop, ENNReal.top_rpow_of_pos hpos] at hw
  exact (lt_irrefl ∞) hw

/-- Restricting local potentials preserves measurability of their
scalar L² classes. -/
theorem reinsertion_holder_restrict_measurable {d : ℕ} {V W : Set (Vec d)}
    (hVW : V ⊆ W) (hV : IsOpen V) {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {w : Ω → H1Function W}
    (hw : @AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) :
    @AEMeasurable _ _ (borel _) _ (fun ω => ((w ω).restrict hV hVW).toScalarL2) μ := by
  let : MeasurableSpace (ScalarL2 W) := borel (ScalarL2 W)
  let : MeasurableSpace (ScalarL2 V) := borel (ScalarL2 V)
  let : BorelSpace (ScalarL2 W) := ⟨rfl⟩
  let : BorelSpace (ScalarL2 V) := ⟨rfl⟩
  let hμ : volumeMeasureOn V ≤ volumeMeasureOn W := Measure.restrict_mono_set volume hVW
  let res (f : ScalarL2 W) : ScalarL2 V := ((Lp.memLp f).mono_measure hμ).toLp f
  have hres (f : ScalarL2 W) : res f =ᵐ[volumeMeasureOn V] f :=
    MemLp.coeFn_toLp ((Lp.memLp f).mono_measure hμ)
  have hlip : LipschitzWith 1 res := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
    have h₁ : (↑(res f - res g) : Vec d → ℝ) =ᵐ[volumeMeasureOn V] (f : Vec d → ℝ) - g :=
      (Lp.coeFn_sub _ _).trans ((hres f).sub (hres g))
    have h₂ : (↑(f - g) : Vec d → ℝ) =ᵐ[volumeMeasureOn V] (f : Vec d → ℝ) - g :=
      (Lp.coeFn_sub _ _).filter_mono (ae_mono hμ)
    exact (eLpNorm_congr_ae (h₁.trans h₂.symm)).le.trans (eLpNorm_mono_measure _ hμ)
  refine (hlip.continuous.measurable.comp_aemeasurable hw).congr (Filter.Eventually.of_forall fun ω => ?_)
  apply Lp.ext
  exact (hres _).trans (((w ω).coeFn_toScalarL2.filter_mono (ae_mono hμ)).trans
    ((w ω).restrict hV hVW).coeFn_toScalarL2.symm)

/-- A measurable spatial gradient with local H¹ potentials and bounded
local Hölder moments has a representative on the larger cube. The moment
uses only a dimension-dependent number of observations. -/
theorem exists_reinsertion_holder_cover_moment (d : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p) (hpt : p ≠ ∞) :
    ∃ (S : Finset (Vec d)),
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        (z : Vec d) (r R : ℝ), 0 < r → 0 < R → R ≤ 9 * r →
        ∀ (α c : ℝ), 0 < α → 0 < c →
        ∀ (C : ℝ≥0∞),
        ∀ (g : Ω → Vec d → Vec d),
        Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x))) →
        (∀ᵐ ω ∂μ, ∀ ℓ : ℤ, ∃ u : H1Function (openCube z ((3 : ℝ) ^ ℓ)),
          u.grad =ᵐ[volumeMeasureOn (openCube z ((3 : ℝ) ^ ℓ))] g ω) →
        let N := fun U (f : Vec d → ℝ) => ENNReal.ofReal c * Pairing.pairingHolderSeminormOn U α f
        let V := openCube z R
        let U := fun a : S => openCube (z + r • a.1) r
        (∀ a : S, ∃ (v : Ω → H1Function (U a)) (M : Ω → ℝ≥0∞),
          MemLp M p μ ∧ eLpNorm M p μ ≤ C ∧
          ∀ᵐ ω ∂μ, (v ω).grad =ᵐ[volumeMeasureOn (U a)] g ω ∧ N (U a) (v ω).toFun ≤ M ω) →
        ∃ w : Ω → H1Function V,
          @AEMeasurable _ _ (borel _) _ (fun ω =>
            (w ω).toScalarL2) μ ∧
          (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volumeMeasureOn V] g ω ∧ ContinuousOn (w ω).toFun V) ∧
          MemLp (fun ω => N V (w ω).toFun) p μ ∧
          eLpNorm (fun ω => N V (w ω).toFun) p μ ≤ 36 * (S.card : ℝ≥0∞) * C := by
  classical
  obtain ⟨S, hS⟩ := exists_reinsertion_holder_chaining d
  refine ⟨S, ?_⟩
  intro Ω _ μ z r R hr hR hRr α c hα hc C g hgm hge N V U hloc
  obtain ⟨ℓ, hVW, hUW⟩ := reinsertion_holder_containing_cube S z hr hR
  let W := openCube z ((3 : ℝ) ^ ℓ)
  have hW := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ ℓ)
  have hV := Resolvent.killed_openCube_domain z R
  have hU (a : S) := Resolvent.killed_openCube_domain (z + r • a.1) r
  let : IsFiniteMeasure (volumeMeasureOn W) := hW.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  obtain ⟨u, huL, hu⟩ := exists_blocksetup_measurable_potential hW hgm
  choose v M hv using hloc
  let T (ω : Ω) : ℝ≥0∞ := ∑ a : S, M a ω
  have hT : MemLp T p μ := memLp_finsetSum (f := M) Finset.univ fun a _ => (hv a).1
  have hnT : eLpNorm T p μ ≤ (S.card : ℝ≥0∞) * C := by
    have hsum : eLpNorm T p μ ≤ ∑ a : S, eLpNorm (M a) p μ := by
      have hfun : T = ∑ a : S, M a := funext fun ω => (Finset.sum_apply ω _ _).symm
      rw [hfun]
      exact eLpNorm_sum_le hp
    refine hsum.trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hv a).2.1)
  let Good (ω : Ω) (w : H1Function W) :=
    w.toScalarL2 = (u ω).toScalarL2 ∧
      w.grad =ᵐ[volumeMeasureOn W] g ω ∧ ContinuousOn w.toFun V ∧ N V w.toFun ≤ 36 * T ω
  have hex : ∀ᵐ ω ∂μ, ∃ w, Good ω w := by
    filter_upwards [hge, ae_all_iff.2 (fun a : S => (hv a).2.2),
      ae_all_iff.2 (fun a : S => reinsertion_holder_finite (zero_lt_one.trans_le hp).ne' hpt (hv a).1)] with ω hw hlocω hfin
    have hgω := hu ω (hw ℓ).choose (hw ℓ).choose_spec
    have hvgrad (a : S) : (v a ω).grad =ᵐ[volumeMeasureOn (U a)] (u ω).grad :=
      (hlocω a).1.trans (hgω.filter_mono
        (ae_mono (Measure.restrict_mono_set volume (hUW a a.2)))).symm
    have hfin' (a : S) : M a ω < ∞ := hfin a
    have hvN (a : S) : Pairing.pairingHolderSeminormOn (U a) α (v a ω).toFun < ∞ := by
      by_contra! h
      have hb := (hlocω a).2
      change ENNReal.ofReal c * _ ≤ _ at hb
      rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hb
      exact (hfin' a).not_ge hb
    obtain ⟨w, hwg, hwl, hws⟩ := exists_reinsertion_aligned_cover hW.isOpen.measurableSet U hU
      (fun a => hUW a a.2) (u ω) (fun a => v a ω) hvgrad hα hvN
    have hch := hS z r R hr hR hRr α hα.le w.toFun
    have hN : N V w.toFun ≤ 36 * T ω := by
      change ENNReal.ofReal c * _ ≤ _
      calc
        _ ≤ ENNReal.ofReal c * (36 * ∑ a ∈ S,
            Pairing.pairingHolderSeminormOn (openCube (z + r • a) r) α w.toFun) := by gcongr
        _ = 36 * ∑ a : S, N (U a) w.toFun := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          rw [← Finset.sum_attach]
          rfl
        _ ≤ _ := by
          have hsum : (∑ a : S, N (U a) w.toFun) ≤ T ω := by
            refine Finset.sum_le_sum fun a _ => ?_
            change ENNReal.ofReal c * _ ≤ M a ω
            rw [hws a]
            exact (hlocω a).2
          gcongr
    have hTv : T ω < ∞ := ENNReal.sum_lt_top.mpr (fun a _ => hfin' a)
    have hSv : Pairing.pairingHolderSeminormOn V α w.toFun < ∞ := by
      by_contra! h
      change ENNReal.ofReal c * _ ≤ _ at hN
      rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hN
      exact (ENNReal.mul_lt_top (by norm_num) hTv).not_ge hN
    exact ⟨w, hwl, hwg ▸ hgω, blocksetup_continuousOn_of_holder hα hSv, hN⟩
  let w (ω : Ω) : H1Function W := if h : ∃ w, Good ω w then h.choose else u ω
  have hw : ∀ᵐ ω ∂μ, Good ω (w ω) := by
    filter_upwards [hex] with ω h
    dsimp only [w]
    rw [dite_eq_left h]
    exact h.choose_spec
  let v' (ω : Ω) := (w ω).restrict hV.isOpen hVW
  let : MeasurableSpace (ScalarL2 W) := borel (ScalarL2 W)
  let : MeasurableSpace (ScalarL2 V) := borel (ScalarL2 V)
  have hwL : AEMeasurable (fun ω => (w ω).toScalarL2) μ :=
    huL.aemeasurable.congr (hw.mono fun _ h => h.1.symm)
  have hwS := blocksetup_holder_aemeasurable hVW hV.isOpen hα.le hwL
    (hw.mono fun _ h => h.2.2.1)
  have hN : AEMeasurable (fun ω => N V (w ω).toFun) μ := aemeasurable_const.mul hwS
  have hnm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (g := T) (c := 36)
    hN.aestronglyMeasurable (by simpa only [enorm_eq_self] using hw.mono fun _ h => h.2.2.2)
  have hvL := reinsertion_holder_restrict_measurable hVW hV.isOpen hwL
  exact ⟨v', hvL, hw.mono (fun _ h =>
    ⟨h.2.1.filter_mono (ae_mono (Measure.restrict_mono_set volume hVW)), h.2.2.1⟩),
    memLp_iff.mpr (hnm.trans_lt (ENNReal.mul_lt_top (by norm_num) hT.eLpNorm_lt_top)),
    (hnm.trans (by gcongr)).trans_eq (mul_assoc ..).symm⟩

end SpontaneousStochasticity.Reinsert
