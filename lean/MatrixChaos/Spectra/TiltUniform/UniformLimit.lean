module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MatrixChaos.Spectra.TiltUniform.Polydisc
import MatrixChaos.Spectra.TiltUniform.Gradient
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Simultaneous convergence on a complex neighborhood and the quantitative approximation in
`12-spectra.tex:157`. -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

private theorem tiltBound_integral_root {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℝ≥0∞}
    (hB : Measurable B) {s : ℝ} (hs : 1 < s) :
    (∫⁻ ω, B ω ^ s⁻¹ ∂P) ≤ (∫⁻ ω, B ω ∂P) ^ s⁻¹ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.conjExponent hs)
    (f := fun ω => B ω ^ s⁻¹) (g := fun _ => 1) (hB.pow_const _).aemeasurable aemeasurable_const
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.rpow_inv_rpow (zero_lt_one.trans hs).ne', one_div] using H

private noncomputable def tiltDecay (c : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c * n))

private theorem tiltDecay_tsum_ne_top {c : ℝ} (hc : 0 < c) : (∑' n, tiltDecay c n) ≠ ⊤ := by
  have h : Summable (fun n : ℕ => Real.exp (-c * n)) := by
    simpa only [mul_comm (-c)] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  unfold tiltDecay
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) h]
  exact ENNReal.ofReal_ne_top

private theorem tiltDecay_add (c : ℝ) (m n : ℕ) :
    tiltDecay c (m + n) = tiltDecay c m * tiltDecay c n := by
  simp only [tiltDecay, Nat.cast_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem tiltUniform_pathwise {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {F : ℕ → (Fin d → ℂ) → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    {B : ℕ → ℝ≥0∞} (hB : (∑' n, B n) ≠ ⊤)
    (hΔ : ∀ n z, z ∈ U → ‖F (n + 1) z - F n z‖ₑ ≤ B n) :
    let L := fun z => F 0 z + ∑' n, (F (n + 1) z - F n z)
    TendstoUniformlyOn F L atTop U ∧ DifferentiableOn ℂ L U ∧
      ∀ n z, z ∈ U → ‖L z - F n z‖ₑ ≤ ∑' j, B (j + n) := by
  intro L
  let Δ n z := F (n + 1) z - F n z
  have hb (n : ℕ) : B n ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hB n
  have hs : Summable (fun n => (B n).toReal) := by
    lift B to ℕ → ℝ≥0 using hb
    simpa only [ENNReal.coe_toReal] using
      ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hB
  have hN (n : ℕ) (z : Fin d → ℂ) (hz : z ∈ U) : ‖Δ n z‖ ≤ (B n).toReal := by
    simpa only [toReal_enorm, Δ] using ENNReal.toReal_mono (hb n) (hΔ n z hz)
  have hD (n : ℕ) : DifferentiableOn ℂ (Δ n) U := (hF (n + 1)).sub (hF n)
  have htail (n : ℕ) (z : Fin d → ℂ) (hz : z ∈ U) : ‖L z - F n z‖ₑ ≤ ∑' j, B (j + n) := by
    have hsum : Summable (fun j => Δ j z) := Summable.of_norm_bounded hs (fun j => hN j z hz)
    have htel : ∑ j ∈ Finset.range n, Δ j z = F n z - F 0 z :=
      Finset.sum_range_sub (fun k => F k z) n
    have he : L z - F n z = ∑' j, Δ (j + n) z := by
      change F 0 z + (∑' j, Δ j z) - F n z = _
      rw [← hsum.sum_add_tsum_nat_add n, htel]
      abel
    rw [he]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun j => hΔ (j + n) z hz)
  refine ⟨?_, (hF 0).add (differentiableOn_tiltSeries_of_bound hU hD hs hN), htail⟩
  rw [EMetric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(ENNReal.tendsto_sum_nat_add B hB).eventually (eventually_lt_nhds hε)]
    with n hn z hz
  rw [edist_eq_enorm_sub]
  exact (htail n z hz).trans_lt hn

/-- Exponentially decaying pointwise increment moments imply a simultaneous holomorphic version
near a compact set of tilts. A measurable error majorizes all pointwise tails on that same
neighborhood, with the exponent divided by the moment order. -/
theorem exists_tiltUniform_limit_of_moment {d : ℕ} {K U : Set (Fin d → ℂ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {s c : ℝ} (hs : 1 < s) (hc : 0 < c) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ V : Set (Fin d → ℂ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (F : ℕ → Ω → (Fin d → ℂ) → ℂ),
        (∀ n, Measurable (Function.uncurry (F n))) →
        (∀ n, ∀ᵐ ω ∂P, DifferentiableOn ℂ (F n ω) U) →
        ∀ {M : ℝ≥0∞}, M < ⊤ →
        (∀ n z, z ∈ U → (∫⁻ ω, ‖F (n + 1) ω z - F n ω z‖ₑ ^ s ∂P) ≤
          M * ENNReal.ofReal (Real.exp (-c * n))) →
        ∃ (L : Ω → (Fin d → ℂ) → ℂ) (E : ℕ → Ω → ℝ≥0∞),
          (∀ z ∈ V, AEMeasurable (fun ω => L ω z) P) ∧ (∀ n, Measurable (E n)) ∧
          (∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => F n ω) (L ω) atTop V ∧
            DifferentiableOn ℂ (L ω) V ∧ ∀ n z, z ∈ V → ‖L ω z - F n ω z‖ₑ ≤ E n ω) ∧
          ∀ n, (∫⁻ ω, E n ω ∂P) ≤ C * M ^ s⁻¹ * ENNReal.ofReal (Real.exp (-(c / s) * n)) := by
  obtain ⟨A, hA, V, hV, hKV, hVU, hpol⟩ := exists_tiltCompact_moment_bound hK hU hKU hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hcs : 0 < c / s := div_pos hc hs0
  let G := ∑' j, tiltDecay (c / s) j
  have hG : G ≠ ⊤ := tiltDecay_tsum_ne_top hcs
  refine ⟨G * A ^ s⁻¹, (ENNReal.mul_ne_top hG (ENNReal.rpow_ne_top_of_nonneg
      (inv_nonneg.mpr hs0.le) hA.ne)).lt_top, V, hV, hKV, hVU, ?_⟩
  intro Ω _ P _ F hFm hF M hM hmoment
  let Δ n ω z := F (n + 1) ω z - F n ω z
  have hΔm (n : ℕ) : Measurable (Function.uncurry (Δ n)) := (hFm (n + 1)).sub (hFm n)
  have hΔ (n : ℕ) : ∀ᵐ ω ∂P, DifferentiableOn ℂ (Δ n ω) U :=
    ((hF (n + 1)).and (hF n)).mono fun _ h => h.1.sub h.2
  choose B hBm hBn hBint using fun n => hpol P (Δ n) (hΔm n) (hΔ n) (hmoment n)
  let b n ω := (B n ω) ^ s⁻¹
  have hbm (n : ℕ) : Measurable (b n) := (hBm n).pow_const _
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ∀ z ∈ V, ‖Δ n ω z‖ₑ ≤ b n ω :=
    (hBn n).mono fun ω h z hz => (ENNReal.le_rpow_inv_iff hs0).2 (h z hz)
  have hi (n : ℕ) : (∫⁻ ω, b n ω ∂P) ≤ (A ^ s⁻¹ * M ^ s⁻¹) * tiltDecay (c / s) n := by
    apply (tiltBound_integral_root (hBm n) hs).trans
    apply (ENNReal.rpow_le_rpow (hBint n) (inv_nonneg.mpr hs0.le)).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs0.le),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hs0.le), ← mul_assoc]
    congr 1
    dsimp only [tiltDecay]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hs0.le), ← Real.exp_mul]
    congr 2
    ring
  have hbfinite : ∀ᵐ ω ∂P, (∑' j, b j ω) ≠ ⊤ := by
    refine (ae_lt_top' (Measurable.tsum hbm).aemeasurable ?_).mono fun _ h => h.ne
    rw [lintegral_tsum (fun n => (hbm n).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hi)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hs0.le) hA.ne)
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hs0.le) hM.ne)) hG
  let L ω z := F 0 ω z + ∑' j, Δ j ω z
  let E n ω := ∑' j, b (j + n) ω
  have he (n : ℕ) : Measurable (E n) := Measurable.tsum (fun j => hbm (j + n))
  have hpath : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n => F n ω) (L ω) atTop V ∧
      DifferentiableOn ℂ (L ω) V ∧ ∀ n z, z ∈ V → ‖L ω z - F n ω z‖ₑ ≤ E n ω := by
    filter_upwards [ae_all_iff.2 hF, ae_all_iff.2 hb, hbfinite] with ω hω hωb hωfin
    exact tiltUniform_pathwise hV (fun n => (hω n).mono hVU) hωfin hωb
  refine ⟨L, E, ?_, he, hpath, ?_⟩
  · intro z hz
    refine aemeasurable_of_tendsto_metrizable_ae' (fun n => ?_) (hpath.mono fun _ h => h.1.tendsto_at hz)
    exact ((hFm n).comp (measurable_id.prodMk measurable_const)).aemeasurable
  · intro n
    rw [lintegral_tsum (fun j => (hbm (j + n)).aemeasurable)]
    refine (ENNReal.tsum_le_tsum fun j => hi (j + n)).trans_eq ?_
    simp only [tiltDecay_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    change _ = (G * A ^ s⁻¹ * M ^ s⁻¹) * tiltDecay (c / s) n
    rw [show (∑' j, tiltDecay (c / s) j) = G from rfl]
    ac_rfl

end MatrixChaos.Spectra
