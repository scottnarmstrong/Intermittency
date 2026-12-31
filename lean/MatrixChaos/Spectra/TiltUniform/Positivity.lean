module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import MatrixChaos.Spectra.TiltUniform.Nets
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Simultaneous positivity from inverse moments on dyadic nets (`12-spectra.tex:159`). -/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

private theorem tiltNet_exponential_tsum_ne_top {M : ℝ≥0∞} (hM : M < ⊤)
    {C c : ℝ} (hC : 0 ≤ C) (hc : c < 0) :
    (∑' l : ℕ, M * ENNReal.ofReal (C * Real.exp (c * l))) ≠ ⊤ := by
  have he : Summable (fun l : ℕ => Real.exp (c * l)) := by
    simpa only [mul_comm c] using Real.summable_exp_nat_mul_iff.mpr hc
  have hs : Summable (fun l : ℕ => C * Real.exp (c * l)) := he.mul_left C
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun l : ℕ => mul_nonneg hC (Real.exp_nonneg (c * l))) hs]
  exact ENNReal.mul_ne_top hM.ne ENNReal.ofReal_ne_top

/-- Fixed-tilt inverse moments and a pathwise Lipschitz bound give positivity at every tilt
on one full-measure event. The extended-real inverse moment counts a zero mass as infinite. -/
theorem ae_tiltMass_pos_of_inverse_moments {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Bornology.IsBounded K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mass : Ω → (Fin d → ℝ) → ℝ}
    (hm : ∀ θ ∈ K, AEMeasurable (fun ω => mass ω θ) P)
    (hLip : ∀ᵐ ω ∂P, ∃ L : ℝ≥0, LipschitzOnWith L (mass ω) K)
    {p : ℝ} (hp : 2 * d + 2 < p) {M : ℝ≥0∞} (hM : M < ⊤)
    (hInv : ∀ θ ∈ K, (∫⁻ ω, (ENNReal.ofReal (mass ω θ)) ^ (-p) ∂P) ≤ M) :
    ∀ᵐ ω ∂P, ∀ θ ∈ K, 0 < mass ω θ := by
  classical
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  let t (l : ℕ) := Real.exp (a * l)
  have ht (l : ℕ) : 1 ≤ t l := Real.one_le_exp (by positivity)
  obtain ⟨C, hC, hnet⟩ := exists_tiltNet_card_le hK
  choose T hTK hcard hcover using fun l => hnet (t l) (ht l)
  let ε (l : ℕ) := Real.exp (-a / 2 * l)
  let bad (l : ℕ) := ⋃ θ ∈ T l, {ω | mass ω θ ≤ ε l}
  have hsingle (l : ℕ) (θ : Fin d → ℝ) (hθ : θ ∈ K) :
      P {ω | mass ω θ ≤ ε l} ≤ M * ENNReal.ofReal (Real.exp (-(p * a / 2) * l)) := by
    let u : ℝ := Real.exp ((p * a / 2) * l)
    have hu : 0 < u := Real.exp_pos _
    have hr : ε l ^ (-p) = u := by dsimp only [ε, u]; rw [← Real.exp_mul]; congr 1; ring
    let X (ω : Ω) : ℝ≥0∞ := (ENNReal.ofReal (mass ω θ)) ^ (-p)
    have hXm : AEMeasurable X P := (hm θ hθ).ennreal_ofReal.pow_const _
    calc
      _ ≤ P {ω | ENNReal.ofReal u ≤ X ω} := by
        apply measure_mono_ae
        exact .of_forall fun ω hsmall => by
          change ENNReal.ofReal u ≤ (ENNReal.ofReal (mass ω θ)) ^ (-p)
          rw [← hr, ← ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsmall) hp0.le)
      _ ≤ M / ENNReal.ofReal u :=
        (meas_ge_le_lintegral_div hXm (by positivity) ENNReal.ofReal_ne_top).trans
          (by gcongr; exact hInv θ hθ)
      _ = _ := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hu]
        dsimp only [u]
        rw [← Real.exp_neg, neg_mul]
  have hbad (l : ℕ) : P (bad l) ≤ M * ENNReal.ofReal
      ((C * 2 ^ d) * Real.exp ((a * d - p * a / 2) * l)) := by
    calc
      _ ≤ ∑ θ ∈ T l, P {ω | mass ω θ ≤ ε l} := measure_biUnion_finset_le _ _
      _ ≤ (T l).card * (M * ENNReal.ofReal (Real.exp (-(p * a / 2) * l))) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (fun θ hθ => hsingle l θ (hTK l hθ))
      _ ≤ _ := by
        have hcard' : ((T l).card : ℝ) ≤ C * (2 * t l) ^ d :=
          (hcard l).trans (by gcongr; linarith only [ht l])
        have he : (2 * t l) ^ d = 2 ^ d * Real.exp ((a * d) * l) := by
          rw [mul_pow]
          dsimp only [t]
          rw [← Real.exp_nat_mul]
          congr 2
          ring
        calc
          _ ≤ ENNReal.ofReal (C * (2 * t l) ^ d) *
              (M * ENNReal.ofReal (Real.exp (-(p * a / 2) * l))) := by
            gcongr 1
            exact ENNReal.ofReal_natCast (n := (T l).card) ▸ ENNReal.ofReal_le_ofReal hcard'
          _ = _ := by
            rw [he, mul_left_comm _ M, ← ENNReal.ofReal_mul (by positivity)]
            have he' : Real.exp ((a * d) * l) * Real.exp (-(p * a / 2) * l) =
                Real.exp ((a * d - p * a / 2) * l) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [← mul_assoc C, mul_assoc (C * 2 ^ d), he']
  have hrate : a * (d : ℝ) - p * a / 2 < 0 := by
    nlinarith only [mul_pos (show 0 < p - (2 * d + 2) by linarith only [hp]) ha, ha]
  have hsum := ne_top_of_le_ne_top
    (tiltNet_exponential_tsum_ne_top hM (C := C * 2 ^ d) (by positivity) hrate)
    (ENNReal.tsum_le_tsum hbad)
  filter_upwards [ae_eventually_notMem hsum, hLip] with ω hω hL
  obtain ⟨L, hL⟩ := hL
  have hεt (l : ℕ) : ε l * t l = Real.exp (a / 2 * l) := by
    dsimp only [ε, t]
    rw [← Real.exp_add]
    congr 1
    ring
  have hgrow : Tendsto (fun l : ℕ => Real.exp (a / 2 * l)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ha))
  obtain ⟨l, hl, hlarge⟩ := (hω.and (hgrow.eventually_gt_atTop (L : ℝ))).exists
  intro θ hθ
  obtain ⟨θ', hθ'T, hdist⟩ := hcover l θ hθ
  have hθ' := hTK l hθ'T
  have hgood : ε l < mass ω θ' := lt_of_not_ge fun h =>
    hl (mem_iUnion₂.mpr ⟨θ', hθ'T, h⟩)
  have hsmall : (L : ℝ) * (1 / t l) < ε l := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (show 0 < t l from Real.exp_pos _), hεt]
    exact hlarge
  have hD := (hL.dist_le_mul θ hθ θ' hθ').trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  rw [Real.dist_eq] at hD
  linarith only [hsmall, hgood, (abs_le.mp hD).1]

end MatrixChaos.Spectra
