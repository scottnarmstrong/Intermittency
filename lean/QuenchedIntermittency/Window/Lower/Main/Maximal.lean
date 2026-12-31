module

public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
import QuenchedIntermittency.Moments.Window.Max.Window
import QuenchedIntermittency.Ext.Window.Maximal
import QuenchedIntermittency.Ext.Window.DirectionMoment
import AnomalousScaling.Common.Range.Arithmetic
import IntermittentField.Block.Objects.Scales
import IntermittentField.Exponents.Second.Step
import AnomalousScaling.Weighted.Children.TreeChild
import IntermittentField.Crossover.Columns.Moments
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The expectation used for (B_4) in Proposition 6.3

The directions of the maximal observables are the coordinate vectors. Their
expectations are bounded in terms of the structure function in the given direction.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Window

private theorem qiwinlowB_average_tail {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : V → Prop} (G : V → Ω → ℝ≥0∞) (B : ℝ≥0∞)
    (hmeas : ∀ v, P v → Measurable (G v))
    (hmean : ∀ v, P v → (∫⁻ ω, G v ω ∂μ) ≤ B) :
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → V), (∀ j, P (v j)) →
      ∀ {η : ℝ≥0∞}, η ≠ 0 → η ≠ ⊤ →
        μ {ω | B / η < (∑ j, G (v j) ω) / Fintype.card ι} ≤ η := by
  intro ι _ _ v hv η hη hηtop
  let N : ℝ≥0∞ := Fintype.card ι
  have hN : N ≠ 0 := by
    simp [N]
  let X (ω : Ω) := (∑ j, G (v j) ω) / N
  have hG (j : ι) : Measurable (G (v j)) := hmeas (v j) (hv j)
  have hXm : Measurable X := (Finset.measurable_sum _ fun j _ ↦ hG j).div_const _
  have hEX : (∫⁻ ω, X ω ∂μ) ≤ B := by
    simp only [X, div_eq_mul_inv, mul_comm _ N⁻¹]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hG j),
      lintegral_finsetSum _ (fun j _ ↦ hG j)]
    calc
      _ ≤ N⁻¹ * ∑ _j : ι, B := mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ hmean (v j) (hv j)) _
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc]
        rw [ENNReal.inv_mul_cancel hN (by simp [N]), one_mul]
  change μ {ω | B / η < X ω} ≤ η
  by_cases h0 : B = 0
  · have hae := (lintegral_eq_zero_iff hXm).1 (le_antisymm (hEX.trans_eq h0) bot_le)
    have hprob : μ {ω | B / η < X ω} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hae] with ω hω
      simp [hω, h0]
    rw [hprob]
    exact zero_le
  by_cases htop : B = ⊤
  · simp [htop, ENNReal.top_div_of_ne_top hηtop]
  have hcut : B / η ≠ 0 := ENNReal.div_ne_zero.mpr ⟨h0, hηtop⟩
  have hcuttop : B / η ≠ ⊤ := ENNReal.div_ne_top htop hη
  have hsub : {ω | B / η < X ω} ⊆ {ω | B / η ≤ X ω} := by
    intro ω hw
    change B / η < X ω at hw
    exact (le_of_lt hw : B / η ≤ X ω)
  refine (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div hXm.aemeasurable hcut hcuttop).trans ?_)
  rw [ENNReal.div_le_iff hcut hcuttop, mul_comm, ENNReal.div_mul_cancel hη hηtop]
  exact hEX

/-- Markov's inequality for the average over a family of windows of the sums of the coordinate maximal
observables, from a common bound `B` of their means. -/
theorem qiwinlowB_maximal_sum_tail {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ) {p : ℝ} (hp : 0 ≤ p) {n s top : ℤ}
    (hs : n + 2 ≤ s) {B : ℝ≥0∞}
    (hmean : ∀ (i : Fin d) (v : Window d), v.scale = s →
      (∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v ω ∂M.P.toMeasure) ≤ B)
    (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Window d) (hv : ∀ j, (v j).scale = s) {η : ℝ≥0∞}
    (hη : η ≠ 0) (hη' : η ≠ ⊤) :
    M.P.toMeasure {ω | (d : ℝ≥0∞) * B / η < (∑ j, ∑ i : Fin d,
      flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top (v j) ω) / Fintype.card ι} ≤ η := by
  have hm (i : Fin d) (w : Window d) (hw : w.scale = s) :
      Measurable (flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top w) :=
    wtChildren_measurable_flatObservable M Cδ _ top (hw ▸ hs) hp
  refine qiwinlowB_average_tail (P := fun v ↦ v.scale = s) (fun w ω ↦ ∑ i : Fin d,
      flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top w ω) _
    (fun w hw ↦ Finset.measurable_sum _ fun i _ ↦ hm i w hw) (fun w hw ↦ ?_) ι v hv hη hη'
  rw [lintegral_finsetSum _ (fun i _ ↦ hm i w hw)]
  exact (Finset.sum_le_sum fun i _ ↦ hmean i w hw).trans_eq (by simp)

/-- The expected sum of the coordinate maximal observables in a single window
is at most (d C^p mathcal S_p), the input to Markov's inequality for (B_4).
For a finite family at a common scale, Markov bounds the probability that the
average exceeds this bound divided by `η`. The top may be any larger scale. -/
theorem qiwinlowB_maximal_sum (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cδ c C : ℝ, 1 ≤ Cδ ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (s : ℤ) (hs : n + 2 ≤ s) (top : ℤ), s ≤ top →
      let B := (d : ℝ≥0∞) * ENNReal.ofReal (C ^ p) * structureFn M e' p s n hs
      let F (v : Window d) (ω : ℤ → ShellField d) :=
        ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v ω
      (∀ v : Window d, v.scale = s → (∫⁻ ω, F v ω ∂M.P.toMeasure) ≤ B) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Window d), (∀ j, (v j).scale = s) →
        ∀ {η : ℝ≥0∞}, η ≠ 0 → η ≠ ⊤ →
          M.P.toMeasure {ω | B / η < (∑ j, F (v j) ω) / Fintype.card ι} ≤ η := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cδ, hCδ, H⟩ := qiwinA_window_max d hd cstar hcstar κ hκ
  obtain ⟨c, C, hc, hc1, hC, H⟩ := H Cδ le_rfl
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  refine ⟨Cδ, c, C * Real.sqrt d, hCδ, hc, hc1,
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_sqrt.2 hd1), fun Cmol hm ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀max, H⟩ := H c hc le_rfl Cmol hm
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγmax M hM hR p hp hpmax n hρ e' he' s hs top htop B G
  have hsingle (v : Window d) (hvs : v.scale = s) : (∫⁻ ω, G v ω ∂M.P.toMeasure) ≤ B := by
    have hv : n + 2 ≤ v.scale := hvs ▸ hs
    have htop : v.scale ≤ top := hvs ▸ htop
    have hS : structureFn M e' p v.scale n hv = structureFn M e' p s n hs := by
      revert hv
      rw [hvs]
      intro _
      rfl
    change (∫⁻ ω, G v ω ∂M.P.toMeasure) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal ((C * Real.sqrt d) ^ p) * structureFn M e' p s n hs
    rw [← hS]
    let S := structureFn M e' p v.scale n hv
    have hdir (i : Fin d) : Book.Ch02.vecNorm (Pi.single i (1 : ℝ)) = 1 := by
      change ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
      simp
    have hinv : ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _), ← Real.rpow_add hd0,
        show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have hcompare (i : Fin d) :
        structureFn M (Pi.single i 1) p v.scale n hv ≤ ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * S := by
      have ha := (columns_signedPerm_moment_bounds hd hcstar M hM hR hv hp _ (hdir i)).2.2.2
      have hb := (columns_signedPerm_moment_bounds hd hcstar M hM hR hv hp e' he').2.2.1
      dsimp only at ha hb
      exact ha.trans (by
        have h := mul_le_mul_right hb (ENNReal.ofReal ((d : ℝ) ^ (p / 2)))
        simpa only [← mul_assoc, hinv, one_mul, S] using h)
    let F (i : Fin d) := flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v
    have hF (i : Fin d) : Measurable (F i) :=
      wtChildren_measurable_flatObservable M Cδ _ top hv (by linarith)
    change (∫⁻ ω, ∑ i, F i ω ∂M.P.toMeasure) ≤ _
    rw [lintegral_finsetSum _ (fun i _ ↦ hF i)]
    calc
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal ((C * Real.sqrt d) ^ p) * S := by
        apply Finset.sum_le_sum
        intro i _
        refine (H γ hγ hγmax M hM hR p hp hpmax n hρ _ (hdir i) v hv top htop).trans ?_
        refine (mul_le_mul_right (hcompare i) _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le,
          show 1 / 2 * p = p / 2 by ring]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc, S]
  exact ⟨hsingle, qiwinlowB_average_tail (P := fun v ↦ v.scale = s) G B
    (fun v hv ↦ Finset.measurable_sum _ fun i _ ↦
      wtChildren_measurable_flatObservable M Cδ _ top (hv ▸ hs) (by linarith)) hsingle⟩

/-- The expected sum of the coordinate maximal observables in a single window
is at most (d C^p mathcal S_p), the input to Markov's inequality for (B_4).
For a finite family at a common scale, Markov bounds the probability that the
average exceeds this bound divided by `η`. The top may be any larger scale. -/
theorem qiwinlowB_maximal_sum_of_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Cδ c C : ℝ, 1 ≤ Cδ ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
        IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      (∀ (j : Fin d) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
        AlmostMonotone M n (Pi.single j 1) (Pi.single j 1) p κ r (3 / 2) b) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (s : ℤ) (hs : n + 2 ≤ s) (top : ℤ), s ≤ top →
      let B := (d : ℝ≥0∞) * ENNReal.ofReal (C ^ p) * structureFn M e' p s n hs
      let F (v : Window d) (ω : ℤ → ShellField d) :=
        ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v ω
      (∀ v : Window d, v.scale = s → (∫⁻ ω, F v ω ∂M.P.toMeasure) ≤ B) ∧
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Window d), (∀ j, (v j).scale = s) →
        ∀ {η : ℝ≥0∞}, η ≠ 0 → η ≠ ⊤ →
          M.P.toMeasure {ω | B / η < (∑ j, F (v j) ω) / Fintype.card ι} ≤ η := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, Cδ, hCδ, c, hc, H⟩ := qwindow_max_of_growth d hd hcstar hκ
  obtain ⟨γ₀, hγ₀, H⟩ := H c ⟨hc.1, le_rfl⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨Cδ, c, C * d, hCδ, hc.1, hc.2, one_le_mul_of_one_le_of_one_le hC hd1,
    fun _ _ ↦ ⟨γ₀, hγ₀.1, hγ₀.2, ?_⟩⟩
  intro γ hγ hγmax M hM hR p hp hpmax n _ hGrowth e' he' s hs top htop B G
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhpos : 0 < blockLength κ M.gamma := by
    have := Range.four_le_block_length hγ (hγmax.trans hγ₀.2) hκ.1 hh
    rw [hM.1, ← hh]
    omega
  obtain ⟨r, b, _, hb, _, _⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) hhpos (by simpa using hs)
  have hsingle (v : Window d) (hvs : v.scale = s) : (∫⁻ ω, G v ω ∂M.P.toMeasure) ≤ B := by
    have hv : n + 2 ≤ v.scale := hvs ▸ hs
    have hS (i : Fin d) : structureFn M (Pi.single i 1) p v.scale n hv =
        structureFn M (Pi.single i 1) p s n hs := by
      revert hv
      rw [hvs]
      intro _
      rfl
    let F (i : Fin d) := flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top v
    change (∫⁻ ω, ∑ i, F i ω ∂M.P.toMeasure) ≤ _
    rw [lintegral_finsetSum _ (fun i _ ↦ wtChildren_measurable_flatObservable M Cδ _ top hv
      (zero_le_one.trans hp))]
    calc
      _ ≤ ∑ _i : Fin d, ENNReal.ofReal ((C * d) ^ p) * structureFn M e' p s n hs := by
        apply Finset.sum_le_sum
        intro i _
        have hi := extwo_vecNorm_single i
        refine (H ⟨hγ, hγmax, hp, hpmax⟩ M hM hR n _ hi r b (hGrowth i r b) v
          (hvs.trans hb) hv top (hvs ▸ htop)).trans ?_
        rw [hS]
        refine (mul_le_mul' le_rfl (qwindow_structureFn_direction_le_of_one_le hd hcstar M hM hR hp hs he' hi)).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.mul_rpow (zero_le_one.trans hC) (Nat.cast_nonneg d)]
      _ = _ := by simp only [B, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]
  exact ⟨hsingle, qiwinlowB_average_tail (P := fun v ↦ v.scale = s) G B
    (fun v hv ↦ Finset.measurable_sum _ fun i _ ↦
      wtChildren_measurable_flatObservable M Cδ _ top (hv ▸ hs) (by linarith)) hsingle⟩

end QuenchedIntermittency.Window
