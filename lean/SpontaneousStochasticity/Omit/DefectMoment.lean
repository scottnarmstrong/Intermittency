module

public import SpontaneousStochasticity.Omit.CutoffTileMoment
public import SpontaneousStochasticity.Omit.UpperTile
public import SpontaneousStochasticity.Omit.LowerScales
import Algsuperdiff.Section4.Support.ErrorRepresentative22
import Algsuperdiff.Section3.Provider.BadEvents.TranslationCovariance
import Algsuperdiff.Section24.Sensitivity.Provider.HomogBridge.Bridge
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometric
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The finite-moment intermediate-box homogenization defect -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Section3 Homogenization
open Homogenization.Book.Ch02 hiding geometricWeight
open Interfaces.Omit MeasureTheory
open scoped ENNReal

private theorem omission_weighted_moment_le {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ≥0∞) (hq : 1 ≤ q) (S : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (X : I → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hX : ∀ i ∈ S, eLpNorm (X i) q μ ≤ ENNReal.ofReal K) :
    eLpNorm (fun ω => ∑ i ∈ S, w i * X i ω) q μ ≤
      ENNReal.ofReal ((∑ i ∈ S, w i) * K) := by
  have heq : (fun ω => ∑ i ∈ S, w i * X i ω) = ∑ i ∈ S, w i • X i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [heq]
  refine (eLpNorm_sum_le hq).trans ?_
  calc
    _ ≤ ∑ i ∈ S, ENNReal.ofReal (w i * K) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hw i hi),
        ENNReal.ofReal_mul (hw i hi)]
      gcongr
      exact hX i hi
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hw i hi) hK),
        Finset.sum_mul]

private theorem omission_descendants_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ≥0∞) (hq : 1 ≤ q) {d : ℕ} (Q : Homogenization.TriadicCube d)
    (k : ℕ) (X : Homogenization.TriadicCube d → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hX : ∀ W ∈ descendantsAtDepth Q k, eLpNorm (X W) q μ ≤ ENNReal.ofReal K) :
    eLpNorm (fun ω => descendantsAverage Q k (fun W => X W ω)) q μ ≤ ENNReal.ofReal K := by
  unfold descendantsAverage
  simp only
  simp_rw [Finset.mul_sum]
  refine (omission_weighted_moment_le μ q hq (descendantsAtDepth Q k)
    (fun _ => ((descendantsAtDepth Q k).card : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) X K hK hX).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : (descendantsAtDepth Q k).card = 0
  · simpa only [h, Nat.cast_zero, zero_mul] using hK
  · rw [mul_inv_cancel₀ (by exact_mod_cast h), one_mul]

private theorem omission_low_depth_budget {Chom eps : ℝ} (hChom : 1 ≤ Chom)
    (heps : 0 < eps) :
    let w := omissionFirstWidth Chom eps
    let N := (w - w / 2 + 1).toNat
    let D := w.toNat
    0 ≤ w ∧ N ≤ D ∧ (N : ℤ) = w - w / 2 + 1 ∧ (D : ℤ) = w ∧
      (3 : ℝ) ^ (-(N : ℝ) / 2) ≤ eps ^ (2 : ℕ) := by
  intro w N D
  have hChom0 : 0 ≤ Chom := zero_le_one.trans hChom
  have hceil0 : (0 : ℤ) ≤ ⌈2 * Chom * |Real.log (eps ^ 2)|⌉ := by
    exact_mod_cast (show (0 : ℝ) ≤ (⌈2 * Chom * |Real.log (eps ^ 2)|⌉ : ℤ) from
      (by positivity : 0 ≤ 2 * Chom * |Real.log (eps ^ 2)|).trans (Int.le_ceil _))
  have hw : 4 ≤ w := add_le_add (hceil0.trans (le_max_left _ _)) le_rfl
  have hw₀ : 0 ≤ w := by omega
  have hN : (N : ℤ) = w - w / 2 + 1 := Int.toNat_of_nonneg (by omega)
  have hD : (D : ℤ) = w := Int.toNat_of_nonneg hw₀
  refine ⟨hw₀, by omega, hN, hD, ?_⟩
  let t := 4 * Real.log (eps ^ (-2 : ℤ)) / Real.log 3
  have ht : ⌈t⌉ ≤ w := (le_max_right _ _).trans (le_add_of_nonneg_right (by norm_num))
  have ht' : t ≤ (w : ℝ) := (Int.le_ceil t).trans (by exact_mod_cast ht)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ hlog3).mp ht'
  have hnew : 0 ≤ (2 * (N : ℝ) - (w : ℝ)) * Real.log 3 := by
    refine mul_nonneg ?_ hlog3.le
    have hwN : w ≤ (N : ℤ) + (N : ℤ) := by omega
    have hcast : (w : ℝ) ≤ (N : ℝ) + (N : ℝ) := by exact_mod_cast hwN
    linarith only [hcast]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos heps _)).mp
  rw [Real.log_rpow (by norm_num), Real.log_pow]
  rw [Real.log_zpow] at h
  norm_num at h ⊢
  linarith only [h, hnew]

/-- The order-`p` moment in `sections/05-contraction.tex:213–226`.
The parameter in the smallness conditions is chosen before `p`, the
tolerance, and all sample and block data. The centered family is the
genuine translated cutoff; its scalar reference is the cutoff diffusivity
at `m`, on both sides of the depth split. -/
theorem exists_omission_intermediate_defect_moment (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ E : {E : ℝ // 1 ≤ E}, 15 * cstar⁻¹ ≤ (E : ℝ) ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Chom : ℝ), isOmissionHomogenizationConstant d Chom →
      ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ gamma : ℝ, gamma ≤ ((E : ℝ)⁻¹) ^ 10 → gamma ≤ 1 / 32 →
        gamma ≤ Chom⁻¹ * ((E : ℝ)⁻¹) ^ 2 * eps ^ 2 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
        (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
        let M := CoarseObservables.cutoffABKModel P hP nu
        let n₁ := m + omissionFirstWidth Chom eps
        let μ := (Cutoff.cutoffSampleLaw M).toMeasure
        let X := fun ω => HomogenizationErrorOnCube (originCube d n₁) (1 / 4) (.finite 2) (.finite 2)
          (Cutoff.coefficientCutoffTriadicCoeffFamily M m (Cutoff.translateCutoffSample z ω))
          (scalarMatrix (effectiveDiffusivity P hP m nu))
        MemLp X (ENNReal.ofReal p) μ ∧
          eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) := by
  obtain ⟨Eup, hEup, hUpper⟩ := exists_omission_upper_tile_moment d cstar hcstar
  obtain ⟨Elow, _, hLower⟩ := exists_omission_cutoff_tile_moment d cstar hcstar
  let E : {E : ℝ // 1 ≤ E} := ⟨max (Eup : ℝ) (Elow : ℝ), Eup.2.trans (le_max_left _ _)⟩
  have hEupE : (Eup : ℝ) ≤ E := le_max_left _ _
  have hElowE : (Elow : ℝ) ≤ E := le_max_right _ _
  refine ⟨E, hEup.trans hEupE, ?_⟩
  intro p hp
  obtain ⟨Cup, hCup, hUpper⟩ := hUpper p hp
  obtain ⟨Clow, hClow, hLower⟩ := hLower p hp
  let C := Real.sqrt (Cup + 2 * Clow)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC, ?_⟩
  intro Chom hChom eps heps gamma hgammaE hgamma32 hgammaHom P hP nu m z M n₁ μ X
  have hg : 0 < gamma := M.shellPrefix.gamma_pos
  have hE0 : 0 < (E : ℝ) := zero_lt_one.trans_le E.2
  have hinvUp := inv_anti₀ (zero_lt_one.trans_le Eup.2) hEupE
  have hinvLow := inv_anti₀ (zero_lt_one.trans_le Elow.2) hElowE
  have hgammaUp := hgammaE.trans (pow_le_pow_left₀ (inv_nonneg.mpr hE0.le) hinvUp 10)
  have hgammaLow := hgammaE.trans (pow_le_pow_left₀ (inv_nonneg.mpr hE0.le) hinvLow 10)
  have hgammaHomUp : gamma ≤ Chom⁻¹ * ((Eup : ℝ)⁻¹) ^ 2 * eps ^ 2 := by
    refine hgammaHom.trans ?_
    gcongr
    exact inv_nonneg.mpr (zero_le_one.trans hChom.1)
  let σ := effectiveDiffusivity P hP m nu
  let Q := originCube d n₁
  let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
  let A : Mat d := scalarMatrix σ
  let w := omissionFirstWidth Chom eps
  let N := (w - w / 2 + 1).toNat
  let D := w.toNat
  obtain ⟨_, hND, hN, hD, hdecay⟩ := omission_low_depth_budget hChom.1 heps.1
  let b := fun (W : Homogenization.TriadicCube d) ω => normalizedBlockResponseMax W (a ω) A
  let err := fun (W : Homogenization.TriadicCube d) ω =>
    HomogenizationErrorOnCube W (1 / 4) .infinity (.finite 2) (a ω) A ^ (2 : ℕ)
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := (ENNReal.one_le_ofReal).mpr hp
  have hupper (k : ℕ) (hk : k ∈ Finset.range N) :
      eLpNorm (fun ω => descendantsAverage Q k (fun W => b W ω)) q μ ≤
        ENNReal.ofReal (Cup * eps ^ 2 * gamma) := by
    refine omission_descendants_moment_le μ q hq Q k b _ (by positivity) ?_
    intro W hW
    have hWscale : W.scale = n₁ - (k : ℤ) := scale_eq_sub_of_mem_descendantsAtDepth hW
    have hk' : (k : ℤ) < (N : ℤ) := by exact_mod_cast (Finset.mem_range.mp hk)
    have hscale : m + w / 2 ≤ W.scale := by
      change W.scale = m + w - (k : ℤ) at hWscale
      omega
    obtain ⟨U, _, _, hUb, hdom⟩ :=
      hUpper Chom hChom eps heps gamma hgammaUp hgammaHomUp P hP nu m W hscale
    have hm : AEStronglyMeasurable (b W) μ := by
      have ha := Observable.ae_normalizedBlockResponseMax_cutoff_eq_representative M m W A
      have hrep := Observable.measurable_cutoffNormalizedBlockResponseRepresentative M m W A
      exact hrep.aestronglyMeasurable.congr ha.symm
    refine (eLpNorm_mono_ae_real hm ?_).trans hUb
    filter_upwards [hdom] with ω hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (normalizedBlockResponseMax_nonneg W (a ω) A)]
  have hlower : eLpNorm (fun ω => descendantsAverage Q D (fun W => err W ω)) q μ ≤
      ENNReal.ofReal (Clow * gamma) := by
    refine omission_descendants_moment_le μ q hq Q D err _ (by positivity) ?_
    intro W hW
    have hWscale : W.scale = n₁ - (D : ℤ) := scale_eq_sub_of_mem_descendantsAtDepth hW
    have hm : W.scale = m := by
      change W.scale = m + w - (D : ℤ) at hWscale
      omega
    have h := (hLower gamma hgammaLow hgamma32 P hP nu W).2
    simpa only [hm] using h
  let g (k : ℕ) := geometricWeight (1 / 4) 2 k
  let top := fun ω => ∑ k ∈ Finset.range N, g k * descendantsAverage Q k (fun W => b W ω)
  let tail := fun ω => descendantsAverage Q D (fun W => err W ω)
  have hgw k : 0 ≤ g k := geometricWeight_nonneg k (by norm_num)
  have htop : eLpNorm top q μ ≤ ENNReal.ofReal (Cup * eps ^ 2 * gamma) := by
    refine (omission_weighted_moment_le μ q hq _ g (fun k _ => hgw k)
      (fun k ω => descendantsAverage Q k (fun W => b W ω)) _ (by positivity) hupper).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hsum : ∑ k ∈ Finset.range N, g k ≤ 1 := by
      have h := (summable_geometricWeight (s := 1 / 4) (q := 2) (by norm_num)).sum_le_tsum
        (Finset.range N) (fun k _ => hgw k)
      rwa [tsum_geometricWeight_eq_one (by norm_num)] at h
    exact mul_le_of_le_one_left (by positivity) hsum
  let X₀ := fun ω => HomogenizationErrorOnCube Q (1 / 4) (.finite 2) (.finite 2) (a ω) A
  have hX₀ : AEStronglyMeasurable X₀ μ := by
    have hs : (0 : ℝ) < 1 / 4 := by norm_num
    have hr := Algsuperdiff.Section4.Support.cutoffHomogenizationErrorRaw22_ae_eq_representative22
      M m n₁ hs σ
    have hrep :=
      Algsuperdiff.Section4.Support.measurable_cutoffHomogenizationErrorRepresentative22 M m n₁ hs σ
    refine hrep.aestronglyMeasurable.congr ?_
    filter_upwards [hr] with ω hw
    exact hw.symm.trans
      (Algsuperdiff.Section4.Support.cutoffHomogenizationErrorRaw22_characterization M m n₁ _ σ ω)
  have hXsq (ω : Cutoff.CutoffSample d) : X₀ ω ^ (2 : ℕ) ≤
      top ω + (2 * eps ^ (2 : ℕ)) * tail ω := by
    let S (k : ℕ) := g k * descendantsAverage Q k (fun W => b W ω)
    have hs : (0 : ℝ) < 1 / 4 := by norm_num
    have hsum : Summable S := by
      simpa only [S, g, b, geometricWeight_eq_old] using
        Algsuperdiff.Section24.Sensitivity.Provider.HomogBridge.summable_geometricWeight_mul_descendantsAverage_normalizedBlockResponseMax
          Q (a ω) A hs
    have hsq : X₀ ω ^ (2 : ℕ) = ∑' k, S k := by
      simpa only [X₀, S, g, b, geometricWeight_eq_old] using
        Algsuperdiff.Section24.Sensitivity.Provider.HomogBridge.homogenizationErrorOnCube_finite_two_two_sq_eq_tsum
          Q (a ω) A hs.le
    have htail := omission_lower_depths_bound Q (a ω) A hND
    have ht₀ : 0 ≤ tail ω := descendantsAverage_nonneg _ _ _ (fun W _ => sq_nonneg _)
    rw [hsq, ← hsum.sum_add_tsum_nat_add N]
    exact add_le_add le_rfl (htail.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdecay (by norm_num)) ht₀))
  have hsqLp : eLpNorm (fun ω => X₀ ω ^ (2 : ℕ)) q μ ≤
      ENNReal.ofReal (C ^ (2 : ℕ) * eps ^ (2 : ℕ) * gamma) := by
    have hscale : 0 ≤ 2 * eps ^ (2 : ℕ) := by positivity
    calc
      _ ≤ eLpNorm (top + (2 * eps ^ (2 : ℕ)) • tail) q μ := by
        have hmeas : AEStronglyMeasurable (fun ω => X₀ ω ^ (2 : ℕ)) μ := by
          have he : (fun ω => X₀ ω ^ (2 : ℕ)) = X₀ * X₀ := by
            funext ω
            exact pow_two _
          rw [he]
          exact hX₀.mul hX₀
        refine eLpNorm_mono_ae_real hmeas (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hXsq ω
      _ ≤ eLpNorm top q μ + eLpNorm ((2 * eps ^ (2 : ℕ)) • tail) q μ := eLpNorm_add_le hq
      _ ≤ ENNReal.ofReal (Cup * eps ^ 2 * gamma) +
          ENNReal.ofReal ((2 * eps ^ (2 : ℕ)) * (Clow * gamma)) := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hscale,
          ENNReal.ofReal_mul hscale]
        refine add_le_add htop ?_
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp only [C]
        rw [Real.sq_sqrt (by positivity)]
        ring
  have hLp₂ : eLpNorm X₀ (ENNReal.ofReal (2 * p)) μ ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) := by
    rw [omission_cutoff_sq_norm hX₀ p (zero_le_one.trans hp)] at hsqLp
    have hpos : 0 ≤ C * eps * Real.sqrt gamma :=
      mul_nonneg (mul_nonneg hC.le heps.1.le) (Real.sqrt_nonneg _)
    have hmul : ENNReal.ofReal (C * eps * Real.sqrt gamma) ^ (2 : ℕ) =
        ENNReal.ofReal (C ^ (2 : ℕ) * eps ^ (2 : ℕ) * gamma) := by
      rw [← ENNReal.ofReal_pow hpos, mul_pow, mul_pow, Real.sq_sqrt hg.le]
    rw [← hmul] at hsqLp
    apply (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num)).mp
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    exact hsqLp
  have hLp : eLpNorm X₀ q μ ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith only [hp]))).trans hLp₂
  have hmp : MeasurePreserving (Cutoff.translateCutoffSample z) μ μ :=
    ⟨Cutoff.measurable_translateCutoffSample z, Cutoff.map_translateCutoffSample_cutoffSampleLaw M z⟩
  have hw : eLpNorm X q μ ≤ ENNReal.ofReal (C * eps * Real.sqrt gamma) := by
    change eLpNorm (X₀ ∘ Cutoff.translateCutoffSample z) q μ ≤ _
    rw [eLpNorm_comp_measurePreserving hX₀ hmp]
    exact hLp
  exact ⟨hw.trans_lt ENNReal.ofReal_lt_top, hw⟩

end SpontaneousStochasticity.Omit
