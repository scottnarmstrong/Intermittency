module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.fieldStochSumMul
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.Driver.Neg
import MatrixChaos.Composition.Kunita.Back.Facts
import MatrixChaos.Composition.Kunita.Back.Half
import MatrixChaos.Composition.Kunita.Back.JacHalf.Drift
import MatrixChaos.Composition.Kunita.Back.JacHalf.Meas
import MatrixChaos.Composition.Kunita.Back.JacHalf.Rev
import MatrixChaos.Composition.Kunita.Back.JacHalf.Row
import MatrixChaos.Composition.Kunita.Strat.Jac.Bound
import MatrixChaos.Composition.Kunita.Strat.Jac.Rem
import MatrixChaos.Frozen.measurable_compSigma_compE

/-! # The `θ = 1` and `θ = 1/2` Jacobian sums along `Y` differ little at each scale

The difference of the entries `(i, j)` of `fieldStochSumMul 1` and `fieldStochSumMul (1/2)` along
`(E_{u,t}(x), Y_{u,t}(x))` on a grid of `N` steps of size `δ = (t - s)/N ≤ 1` has `L¹` norm at most
`A (√δ + √(R (δ + η²)) + √(R' (δ + η²)) + √(E √δ))` where `η` is a modulus of continuity of `√g`
at scale `δ`: it is the sum of *Matrix multiplicative chaos*'s Itô–Stratonovich correction of the
negated reversed noise `V = -revNoise W t`, the bound `IsFlowDriver.exists_lintegral_jac_strat_le`,
with the step errors of `Y` (`compFlow_exists_back_step_sq_le`) and of the rows of `E`
(`compFlow_exists_back_row_step_le`), the moments of the rows and the remainder bound
`IsFlowDriver.exists_remainder_bound`
(`sections/01-statements.tex:243-245`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The scale bound for the `θ = 1` minus `θ = 1/2` Jacobian sums along `Y`.** -/
theorem compFlow_exists_back_jac_scale_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∃ A R R' E : ℝ, 0 ≤ A ∧ 0 ≤ R ∧ 0 ≤ R' ∧ 0 ≤ E ∧ ∀ {N : ℕ}, 0 < N →
      Measurable (fun ω => fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t N ω i j -
        fieldStochSumMul (1 / 2) (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t N ω i j) ∧ ∀ {η : ℝ},
      (∀ a ≤ t, ∀ b ≤ t, dist a b ≤ ((t - s : ℝ≥0) : ℝ) / N →
        |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) → ((t - s : ℝ≥0) : ℝ) / N ≤ 1 →
      ∫⁻ ω, ‖fieldStochSumMul 1 (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t N ω i j -
        fieldStochSumMul (1 / 2) (fun u => Real.sqrt (g u)) (fun u ω => compE φ u t ω x)
          (fun u ω y => (jacobian (fun z => (W u ω z : Fin d → ℝ)) y)ᵀ)
          (fun u ω => compInvFlow φ u t ω x) s t N ω i j‖ₑ ∂P ≤
        ENNReal.ofReal (A * (Real.sqrt (((t - s : ℝ≥0) : ℝ) / N) +
          Real.sqrt (R * (((t - s : ℝ≥0) : ℝ) / N + η ^ 2)) +
          Real.sqrt (R' * (((t - s : ℝ≥0) : ℝ) / N + η ^ 2)) +
          Real.sqrt (E * Real.sqrt (((t - s : ℝ≥0) : ℝ) / N)))) := by
  have hdrv : IsFlowDriver P (fun v => compSigma P W (t - v) t) 0 t
      (fun v ω y => -revNoise W t v ω y) := (hW.isFlowDriver_rev hd hQ t).neg
  have hκ : Continuous fun u => Real.sqrt (g u) := Real.continuous_sqrt.comp hg
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hκ.continuousOn
  obtain ⟨C₁, hC₁, hstep⟩ := compFlow_exists_back_step_sq_le hd hQ hW hg hφ t
  obtain ⟨K₁₀, hK₁₀, hdisp⟩ := compFlow_exists_back_lintegral_displacement_le hd hQ hW hg hφ t
    (m := 5) (by norm_num)
  obtain ⟨Kz, Cz, hKz, hCz, hrow⟩ := compFlow_exists_back_row_step_le hd hQ hW hg hφ t x i
  obtain ⟨M, hM0, hM⟩ := compFlow_exists_lintegral_row_le hd hQ hW hg hφ t x i
  obtain ⟨C, hC, hmain⟩ := hdrv.exists_lintegral_jac_strat_le
    (fun _ huu' _ x a b => jacHalf_drift hQ hW huu' x a b)
  obtain ⟨C₃, hC₃, hRem⟩ := hdrv.exists_remainder_bound
  set L : ℝ := ((t - s : ℝ≥0) : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le⟩)
  refine ⟨C * (1 + B ^ 4 * L * (1 + M) + (B + B ^ 2) * L * (1 + Kz + M)), C₁, Cz,
    C₃ * (1 + K₁₀), by positivity, hC₁, hCz, by positivity, fun {N} hN => ⟨?_, fun {η} hη hδ1 => ?_⟩⟩
  · have hWd : ∀ u ω, Differentiable ℝ (W u ω) := fun u ω => (hW.smooth u ω).differentiable (by simp)
    have := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hdrv.measurable_jac_sum
      (N := N) (τ := kunitaGrid 0 (t - s) N) (fun k => Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1))))
      (X := fun k ω => compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x)
      (z := fun k ω => (WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N k) t ω x i) :
        EuclideanSpace ℝ (Fin d)))
      (fun k _ => ((measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1).mono (hdrv.le _) le_rfl)
      (fun k _ => (jacHalf_measurable_row hd hQ hW hg hφ tsub_le_self x i).mono (hdrv.le _) le_rfl))
    convert this using 1
    ext ω
    exact fieldStochSumMul_one_sub_half_apply_rev hst hN _ _ _ hWd _ ω i j
  set δ : ℝ := L / N with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  set sn : ℝ := Real.sqrt δ with hsn
  have hsn2 : sn ^ 2 = δ := Real.sq_sqrt hδ0
  have hsn1 : sn ≤ 1 := Real.sqrt_le_one.mpr hδ1
  rcases eq_or_lt_of_le hst with rfl | hlt
  · refine le_trans (le_of_eq ?_) zero_le
    simp [fieldStochSumMul]
  have hLpos : 0 < L := by simpa [hL] using hlt
  have hspos : 0 < sn := Real.sqrt_pos.2 (by positivity)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hgrid : ∀ k < N, t - kunitaGrid 0 (t - s) N (k + 1) ≤ t - kunitaGrid 0 (t - s) N k :=
    fun k _ => tsub_le_tsub_left (kunitaGrid_mono k.le_succ) t
  have hτ : ∀ k < N, 0 ≤ kunitaGrid 0 (t - s) N k ∧
      kunitaGrid 0 (t - s) N k ≤ kunitaGrid 0 (t - s) N (k + 1) ∧
      kunitaGrid 0 (t - s) N (k + 1) ≤ t := fun k hk =>
    ⟨zero_le, kunitaGrid_mono k.le_succ,
      (kunitaGrid_le zero_le (Nat.succ_le_of_lt hk)).trans tsub_le_self⟩
  have hstepδ : ∀ k < N, ((t - kunitaGrid 0 (t - s) N k -
      (t - kunitaGrid 0 (t - s) N (k + 1)) : ℝ≥0) : ℝ) = δ := fun k hk => by
    rw [kunitaBack_sub_sub_succ hk]
    simp [hδdef, hL]
  have hτs : ∀ k < N, ((kunitaGrid 0 (t - s) N (k + 1) - kunitaGrid 0 (t - s) N k : ℝ≥0) : ℝ) =
      sn ^ 2 := fun k hk => by
    rw [hsn2, kunitaBack_grid_succ, add_tsub_cancel_left, tsub_zero]
    simp [hδdef, hL]
  have hdelta : ∀ k < N, ∀ a ∈ Set.Icc (t - kunitaGrid 0 (t - s) N (k + 1))
      (t - kunitaGrid 0 (t - s) N k), ∀ b ∈ Set.Icc (t - kunitaGrid 0 (t - s) N (k + 1))
      (t - kunitaGrid 0 (t - s) N k), |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η :=
    fun k hk a ha b hb => hη a (ha.2.trans tsub_le_self) b (hb.2.trans tsub_le_self) (by
      rw [NNReal.dist_eq]
      have h5 := hstepδ k hk
      rw [NNReal.coe_sub (hgrid k hk)] at h5
      have h1 : ((a : ℝ≥0) : ℝ) ≤ ((t - kunitaGrid 0 (t - s) N k : ℝ≥0) : ℝ) := ha.2
      have h2 : ((a : ℝ≥0) : ℝ) ≥ ((t - kunitaGrid 0 (t - s) N (k + 1) : ℝ≥0) : ℝ) := ha.1
      have h3 : ((b : ℝ≥0) : ℝ) ≤ ((t - kunitaGrid 0 (t - s) N k : ℝ≥0) : ℝ) := hb.2
      have h4 : ((b : ℝ≥0) : ℝ) ≥ ((t - kunitaGrid 0 (t - s) N (k + 1) : ℝ≥0) : ℝ) := hb.1
      rw [abs_le]
      constructor <;> linarith)
  have hfreeze : ∀ k < N, ∀ (c : ℝ) (m : ℕ) (w : ℝ≥0∞),
      (∀ y, ∫⁻ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) N (k + 1))
        (t - kunitaGrid 0 (t - s) N k) ω y - y -
          c • (W (t - kunitaGrid 0 (t - s) N k) ω y -
            W (t - kunitaGrid 0 (t - s) N (k + 1)) ω y)‖ₑ ^ m ∂P ≤ w) →
      ∫⁻ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) N (k + 1)) t ω x -
        compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x -
        c • (W (t - kunitaGrid 0 (t - s) N k) ω
              (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x) -
            W (t - kunitaGrid 0 (t - s) N (k + 1)) ω
              (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x))‖ₑ ^ m ∂P ≤ w :=
    fun k hk c m w hw => compFlow_back_step_lintegral_le hd hQ hW hg hφ (hgrid k hk) tsub_le_self x c hw
  have hXm : ∀ k ≤ N, Measurable[compSigma P W (t - kunitaGrid 0 (t - s) N k) t]
      fun ω => compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x := fun k _ =>
    (measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1
  have hρ : ∀ k < N, ∫⁻ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) N (k + 1)) t ω x -
      compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x +
      Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1))) •
        (-revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω
            (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x) -
          -revNoise W t (kunitaGrid 0 (t - s) N k) ω
            (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x))‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal ((C₁ * (δ + η ^ 2)) * sn ^ 2) := fun k hk => by
    have h := hfreeze k hk (Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1)))) 2
      (ENNReal.ofReal (C₁ * (δ + η ^ 2) * δ)) (fun y => by
        have := hstep (hgrid k hk) tsub_le_self (hdelta k hk) y
        rwa [hstepδ k hk] at this)
    rw [hsn2]
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
    simp only [revNoise]
    congr 2
    module
  have hρ' : ∀ k < N, ∫⁻ ω, ‖(WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N (k + 1)) t ω x i) :
        EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N k) t ω x i) +
      Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1))) •
        fderiv ℝ (fun y => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω y -
          -revNoise W t (kunitaGrid 0 (t - s) N k) ω y)
          (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x)
          (WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N k) t ω x i))‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal ((Cz * (δ + η ^ 2)) * sn ^ 2) := fun k hk => by
    have h := (hrow (hgrid k hk) tsub_le_self).2 (hdelta k hk)
    rw [hstepδ k hk] at h
    rw [hsn2]
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
    rw [jacHalf_fderiv_negRev, _root_.neg_apply, smul_neg, ← sub_eq_add_neg, sub_sub]
  have hz4 : ∀ k < N, ∫⁻ ω, ‖(WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N (k + 1)) t ω x i) :
        EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N k) t ω x i)‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal (Kz * sn ^ 4) := fun k hk => by
    have h := (hrow (hgrid k hk) tsub_le_self).1
    rw [hstepδ k hk] at h
    rwa [show sn ^ 4 = δ ^ 2 by rw [← hsn2]; ring]
  have hc : ∀ k < N, |Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1)))| ≤ B := fun k _ => by
    have := hB (t - kunitaGrid 0 (t - s) N (k + 1)) ⟨zero_le, tsub_le_self⟩
    rwa [Real.norm_eq_abs] at this
  have hRem' : ∀ k < N, ∃ gR : Ω → ℝ≥0∞, Measurable gR ∧
      (∀ ω, ‖fderiv ℝ (fun y => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω y -
          -revNoise W t (kunitaGrid 0 (t - s) N k) ω y) (compInvFlow φ (t - kunitaGrid 0 (t - s) N (k + 1)) t ω x) -
        fderiv ℝ (fun y => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω y -
          -revNoise W t (kunitaGrid 0 (t - s) N k) ω y) (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x) -
        fderiv ℝ (fderiv ℝ (fun y => -revNoise W t (kunitaGrid 0 (t - s) N (k + 1)) ω y -
          -revNoise W t (kunitaGrid 0 (t - s) N k) ω y)) (compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x)
          (compInvFlow φ (t - kunitaGrid 0 (t - s) N (k + 1)) t ω x -
            compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x)‖ₑ ≤ gR ω) ∧
      ∫⁻ ω, gR ω ^ 2 ∂P ≤ ENNReal.ofReal (Real.sqrt (C₃ * (1 + K₁₀) * sn) ^ 2 * sn ^ 4) := fun k hk => by
    have h10 := hfreeze k hk 0 10 (ENNReal.ofReal (K₁₀ * δ ^ 5)) (fun y => by
      have := hdisp (hgrid k hk) tsub_le_self y
      rw [hstepδ k hk] at this
      simpa using this)
    refine hRem (u := kunitaGrid 0 (t - s) N k) (u' := kunitaGrid 0 (t - s) N (k + 1))
      (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 hspos hsn1 (hτs k hk) hK₁₀
      (le_of_eq (Real.sq_sqrt (by positivity)).symm) (hXm k hk.le)
      (((hXm (k + 1) hk).mono (hdrv.le _) le_rfl)) ?_
    rw [show sn ^ 10 = δ ^ 5 by rw [← hsn2]; ring]
    simpa using h10
  have hWd : ∀ u ω, Differentiable ℝ (W u ω) := fun u ω => (hW.smooth u ω).differentiable (by simp)
  have key := hmain (N := N) (τ := kunitaGrid 0 (t - s) N) (s := sn) (L := L) hτ hspos hτs
    (by rw [hsn2, hδdef]; field_simp) (B := B) (K := Kz) (M := M)
    (r := Real.sqrt (C₁ * (δ + η ^ 2))) (r' := Real.sqrt (Cz * (δ + η ^ 2)))
    (ε := Real.sqrt (C₃ * (1 + K₁₀) * sn))
    (c := fun k => Real.sqrt (g (t - kunitaGrid 0 (t - s) N (k + 1)))) hc hKz hM0 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (X := fun k ω => compInvFlow φ (t - kunitaGrid 0 (t - s) N k) t ω x)
    (z := fun k ω => (WithLp.toLp 2 (compE φ (t - kunitaGrid 0 (t - s) N k) t ω x i) :
      EuclideanSpace ℝ (Fin d))) hXm
    (fun k _ => jacHalf_measurable_row hd hQ hW hg hφ tsub_le_self x i)
    (fun k hk => by
      rw [Real.sq_sqrt (by positivity)]; exact hρ k hk)
    (fun k hk => by
      rw [Real.sq_sqrt (by positivity)]; exact hρ' k hk)
    hz4 (fun k _ => hM tsub_le_self (by norm_num)) hRem'
  refine le_trans (lintegral_mono fun ω => ?_) (key.trans (le_of_eq ?_))
  · rw [fieldStochSumMul_one_sub_half_apply_rev hst hN _ _ _ hWd _ ω i j]
    exact PiLp.enorm_apply_le _ _
  · congr 1

end MatrixChaos
