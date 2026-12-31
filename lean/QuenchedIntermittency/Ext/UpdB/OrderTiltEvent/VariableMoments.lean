module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Variables
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Count.AnnularMoments
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellMoments
import IntermittentField.Inviscid.Selection.Moment
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.MeanInequalities
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Transfer
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The moment bound `E_K Y_i ≤ C_Y`

Section 11, Step 6c (`12-order.tex:296`). The `L²` norm of `Y_i` under the model law is at most a constant
depending only on `d` and `c*`, for `γ` small depending on `ε_hom`; and `Y_i` meets the ball of the tilt only
in the shells `i - r - 2 < k ≤ i - N` and `k = i - D_*`. By (T2) the expectation under the tilted law is
bounded by a constant depending only on `d`, `c*`, `r` and `K`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.OrderTilt QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ}

section Norm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The `L²` norm of a nonnegative variable. -/
private noncomputable def norm2 (μ : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)

private theorem norm2_mono {f g : Ω → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) : norm2 μ f ≤ norm2 μ g :=
  ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (h ω) zero_le_two)
    (by norm_num)

private theorem norm2_add {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    norm2 μ (fun ω ↦ f ω + g ω) ≤ norm2 μ f + norm2 μ g :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable one_le_two

private theorem norm2_const_mul (c : ℝ≥0∞) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    norm2 μ (fun ω ↦ c * f ω) = c * norm2 μ f := by
  unfold norm2
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ))]
  rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]

private theorem norm2_div {f : Ω → ℝ≥0∞} (hf : Measurable f) {g : ℝ} (hg : 0 < g) {C : ℝ}
    (h : norm2 μ f ≤ ENNReal.ofReal (C * g)) :
    norm2 μ (fun ω ↦ f ω / ENNReal.ofReal g) ≤ ENNReal.ofReal C := by
  have h1 : (fun ω ↦ f ω / ENNReal.ofReal g) = fun ω ↦ (ENNReal.ofReal g)⁻¹ * f ω :=
    funext fun ω ↦ by rw [div_eq_mul_inv, mul_comm]
  rw [h1, norm2_const_mul _ hf, mul_comm, ← div_eq_mul_inv]
  refine (ENNReal.div_le_div_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hg, mul_div_cancel_right₀ _ hg.ne']

end Norm

/-- The series of the annulus terms. -/
private theorem exists_series_le (d : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n)))) *
      ENNReal.ofReal (a + b * n) ≤ ENNReal.ofReal B := by
  set ρ : ℝ := (3 : ℝ) ^ (-qibS) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos three_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [qibS])
  have hs : Summable fun n : ℕ ↦ (a + b * n) * ρ ^ n := by
    have h1 := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left a
    have h2 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
      (by rwa [Real.norm_of_nonneg hρ0.le])).mul_left b
    refine (h1.add h2).congr fun n ↦ ?_
    ring
  have h0 (n : ℕ) : 0 ≤ (a + b * n) * ρ ^ n := by positivity
  refine ⟨∑' n : ℕ, (a + b * n) * ρ ^ n, tsum_nonneg h0, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hρ, ← Real.rpow_mul_natCast three_pos.le]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hD : (0 : ℝ) ≤ qibDs d := by unfold qibDs; push_cast; positivity
  have hs0 : (0 : ℝ) ≤ qibS := by norm_num [qibS]
  linarith only [mul_nonneg hs0 hD]

/-- The `L²` norm of the variable of Lemma 10.1. -/
private theorem exists_qibY_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₂ : ℝ, 0 ≤ C ∧ 0 < γ₂ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₂ → ∀ i : ℤ,
        norm2 M.P.toMeasure (fun ω ↦ qibY M ω i) ≤ ENNReal.ofReal C := by
  obtain ⟨H, A, δ, hH, hA, hδ, hZ⟩ := pre_count_annular_column_moment_s d cstar hcstar qibS
    (by norm_num [qibS]) (by norm_num [qibS])
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  set q : ℝ := 4096 * d with hq
  have hq0 : 0 < q := by linarith only [hq, hd]
  set c₀ : ℝ := gammaMomentConst 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := (gammaMomentConst_pos (by norm_num)).le
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set b : ℝ := d * Real.log 3 with hb
  have hb0 : 0 ≤ b := by positivity
  set a : ℝ := 1 + b * ((qibN d : ℝ) + 3) + c₀ * 2 with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨B, hB0, hB⟩ := exists_series_le d a b ha0 hb0
  refine ⟨A * q + a + B, min δ (2 * q * H)⁻¹, by positivity, lt_min hδ (by positivity), ?_⟩
  intro γ M hM hR hγ i
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain rfl := hM.1
  have hγq : 2 * q ≤ (H * M.gamma)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    calc H * M.gamma ≤ H * (2 * q * H)⁻¹ := by gcongr; exact hγ.trans (min_le_right _ _)
      _ = _ := by field_simp
  set μ := M.P.toMeasure with hμ
  let ζ (l k : ℤ) (ω : ℤ → ShellField d) := countZeta M.gamma ∅ ω (0 : Vec d) l k ^ 2
  have hζm (l k : ℤ) : Measurable (ζ l k) := (measurable_countZeta M.gamma ∅ 0 l k).pow_const 2
  have hζ (l k : ℤ) (n : ℕ) (hn : l - k ≤ qibN d + 3 + n) :
      norm2 μ (ζ l k) ≤ ENNReal.ofReal (a + b * n) := by
    refine (countZeta_square_moment M ∅ 0 l k one_le_two).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (((l - k).toNat : ℕ) : ℝ) ≤ qibN d + 3 + n := by
      have : (l - k).toNat ≤ qibN d + 3 + n := by lia
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_left h1 hb0
    rw [ha]
    linarith only [h2]
  let Z (ω : ℤ → ShellField d) := countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 i
  have hZm : Measurable Z := measurable_countZ_s M (by norm_num [qibS]) qibCd_ge_hundred ∅ 0 i
  have hZ2 : norm2 μ Z ≤ ENNReal.ofReal (A * q * M.gamma) := by
    have h1 := hZ M.gamma M hM hR (hγ.trans (min_le_left _ _)) (qibCd d) qibCd_ge_hundred ∅ 0 i q
      (by linarith only [hq, hd]) (by rw [hq, qibS]; linarith only [hd]) hγq
    have h2 := IntermittentField.ivselA_lintegral_le_rpow
      ((hZm.pow_const (2 : ℝ)).aemeasurable (μ := μ)) (p := q / 2) (by linarith only [hq, hd])
    simp only [← ENNReal.rpow_mul, one_div_div, mul_div_cancel₀ q (two_ne_zero' ℝ)] at h2
    refine le_trans (ENNReal.rpow_le_rpow h2 (by norm_num)) ?_
    rwa [← ENNReal.rpow_mul, show 2 / q * (1 / 2) = 1 / q by ring]
  let w (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n))))
  have hann : qibAnn d i ⊆ cube (0 : Vec d) (i + 1) := fun z hz ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_add_one₀ three_ne_zero]
    linarith only [hz.2, zpow_pos (three_pos (α := ℝ)) i]
  have hcube (l : ℤ) : cube (pathCentre ∅ l (0 : Vec d)) l = cube 0 l := by simp
  have hle (ω : ℤ → ShellField d) : qibY M ω i ≤ Z ω / ENNReal.ofReal M.gamma +
      ζ i (i - qibDs d) ω + ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω := by
    unfold qibY
    refine add_le_add (add_le_add le_rfl (le_of_eq ?_)) (ENNReal.tsum_le_tsum fun n ↦
      mul_le_mul_right (pow_le_pow_left' ?_ 2) _)
    · simp only [ζ, countZeta, hcube]
    · exact countShellSup_mono (hann.trans (hcube _).ge) _
  have hD : qibDs d = qibN d + 2 := rfl
  have hwm (n : ℕ) : Measurable fun ω ↦ w n * ζ (i + 1) (i - qibDs d - n) ω :=
    measurable_const.mul (hζm _ _)
  have h1 := norm2_div (μ := μ) hZm hγ0 hZ2
  have h2 := hζ i (i - qibDs d) 0 (by push_cast; lia)
  rw [Nat.cast_zero, mul_zero, add_zero] at h2
  have h3 : norm2 μ (fun ω ↦ ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω) ≤
      ENNReal.ofReal B := by
    refine (lintegral_sq_tsum_le μ hwm).trans (le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_) hB)
    refine (norm2_const_mul (μ := μ) (w n) (hζm (i + 1) (i - qibDs d - n))).trans_le ?_
    exact mul_le_mul_right (hζ _ _ n (by lia)) _
  have hZd := hZm.div_const (ENNReal.ofReal M.gamma)
  calc _ ≤ _ := norm2_mono hle
    _ ≤ _ := norm2_add (hZd.add (hζm i (i - qibDs d))) (Measurable.tsum hwm)
    _ ≤ _ := add_le_add (norm2_add hZd (hζm i (i - qibDs d))) le_rfl
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) ha0, ← ENNReal.ofReal_add (by positivity) hB0]

/-- **The second moment of `Y_i` under the model law**, with a constant independent of `ε_hom`. -/
private theorem exists_tiltY_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C Chom : ℝ, 0 ≤ C ∧ 8 ≤ Chom ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > 0,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
        ∀ L : ℤ, Chom * |Real.log ε| ≤ L → ∀ i : ℤ,
          norm2 M.P.toMeasure (fun ω ↦ tiltY M ε L ω i) ≤ ENNReal.ofReal C := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hq : (1 : ℝ) ≤ 4096 * d := by linarith only [hd]
  obtain ⟨C₀, γ₂, hC₀, hγ₂, h₀⟩ := exists_qibY_moment d cstar hcstar
  obtain ⟨C₁, Chom, γ₃, hC₁, hChom, hγ₃, h₁⟩ := exists_cutoffResponse_hom d cstar hcstar _ hq
  obtain ⟨C₂, γ₄, hC₂, hγ₄, h₂⟩ := exists_cutoffResponse_mid d cstar hcstar _ hq
  obtain ⟨A, hA, h₃⟩ := exists_annularColumn_moment d
  have hC₁0 := zero_lt_one.trans_le hC₁
  refine ⟨C₀ + A * C₂ + A * C₁, Chom, by positivity, hChom, fun ε hε ↦
    ⟨min (min γ₂ γ₃) (min γ₄ (ε / C₁)), lt_min (lt_min hγ₂ hγ₃.1) (lt_min hγ₄
      (div_pos hε.1 hC₁0)), ?_⟩⟩
  intro γ M hM hR hγ L hL i
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain rfl := hM.1
  have g₀ := h₀ M.gamma M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) i
  have g₁ := h₃ M.P.toMeasure (cutoffResponse M L) _ (measurable_cutoffResponse M L)
    (h₁ M.gamma M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) ε hε
      (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) L hL) i
  have g₂ := h₃ M.P.toMeasure (cutoffResponse M 2) _ (measurable_cutoffResponse M 2)
    (h₂ M.gamma M hM hR (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) 2 zero_le_two) i
  rw [← ENNReal.ofReal_mul hA.le] at g₁ g₂
  have m (L : ℤ) : Measurable (annularColumn (cutoffResponse M L) i) :=
    measurable_annularColumn i fun j _ y _ ↦ measurable_cutoffResponse M L j y
  have g₁' := norm2_div (μ := M.P.toMeasure) (m L) (mul_pos hε.1 hγ0) (C := A * C₁)
    (g₁.trans_eq (by congr 1; ring))
  have g₂' := norm2_div (μ := M.P.toMeasure) (m 2) hγ0 (C := A * C₂)
    (g₂.trans_eq (by congr 1; ring))
  have m₁ := (qibY_measurable M i).add ((m 2).div_const (ENNReal.ofReal M.gamma))
  calc _ ≤ _ := norm2_add m₁ ((m L).div_const (ENNReal.ofReal (ε * M.gamma)))
    _ ≤ _ := add_le_add (norm2_add (qibY_measurable M i)
        ((m 2).div_const (ENNReal.ofReal M.gamma))) le_rfl
    _ ≤ _ := add_le_add (add_le_add g₀ g₂') g₁'
    _ = _ := by
        rw [← ENNReal.ofReal_add hC₀ (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- A point of the annulus `R_i` is at distance `√d 3^k`, `k ≤ i - N`, from the cube of radius
`3^{i-2}`. -/
theorem qibAnn_far [NeZero d] {i k : ℤ} (hkN : k ≤ i - qibN d) {x y : Vec d}
    (hx : x ∈ qibAnn d i) (hy : ‖y‖ ≤ 3 ^ (i - 2)) : Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := by
  have h3 (n : ℤ) : (0 : ℝ) < 3 ^ n := zpow_pos three_pos n
  have hN := qibCd_ge d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hs : 100 * Real.sqrt d ≤ 3 ^ qibN d := by
    have : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ hd two_ne_zero⟩
    unfold qibCd at hN
    linarith only [this, hN]
  have hk : 100 * (Real.sqrt d * 3 ^ k) ≤ 3 ^ i := by
    calc _ = 100 * Real.sqrt d * 3 ^ k := by ring
      _ ≤ 3 ^ qibN d * 3 ^ (i - qibN d) := mul_le_mul hs
          (zpow_le_zpow_right₀ (by norm_num) hkN) (h3 _).le (by positivity)
      _ = _ := by rw [← zpow_natCast, ← zpow_add₀ three_ne_zero]; congr 1; ring
  have h1 : (3 : ℝ) ^ i = 9 * 3 ^ (i - 2) := by
    rw [show i = i - 2 + 2 by ring, zpow_add₀ three_ne_zero, add_sub_cancel_right]
    norm_num
    ring
  have h2 : (3 : ℝ) ^ (i - 1) = 3 * 3 ^ (i - 2) := by
    rw [show i - 1 = i - 2 + 1 by ring, zpow_add_one₀ three_ne_zero, mul_comm]
  have h4 := norm_sub_norm_le x y
  have h5 := ShellField.norm_vec_le_vecNorm (x - y)
  linarith only [h4, h5, hx.1, hy, hk, h1, h2, h3 (i - 2)]

/-- The annulus `R_i` is at distance `√d 3^k` from the ball of radius `3^{k+r}` if `k ≤ i - r - 2` and
`k ≤ i - N`. -/
theorem qibAnn_far_ball [NeZero d] {i k : ℤ} {r : ℕ} (hkr : k ≤ i - r - 2) (hkN : k ≤ i - qibN d)
    {x y : Vec d} (hx : x ∈ qibAnn d i) (hy : y ∈ euclideanBall (0 : Vec d) ((3 : ℝ) ^ (k + r))) :
    Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := by
  refine qibAnn_far hkN hx ?_
  have h1 : vecNormSq (y - 0) < (3 ^ (k + r)) ^ 2 := hy
  rw [sub_zero, ← vecNorm_sq_eq_vecNormSq] at h1
  have h2 := (ShellField.norm_vec_le_vecNorm y).trans
    (lt_of_pow_lt_pow_left₀ 2 (by positivity) h1).le
  exact h2.trans (zpow_le_zpow_right₀ (by norm_num) (by lia))

/-- **The first moment under the tilted law**: `E_K Y_i ≤ C_Y`, with `C_Y` depending only on `d`,
`c*`, `r` and an upper bound of `|K|`; the threshold for `γ` depends also on `ε_hom`. -/
theorem exists_lintegral_tiltY_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (r : ℕ)
    (K₁ : ℝ) :
    ∃ CY Chom : ℝ, 0 < CY ∧ 8 ≤ Chom ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ γ₁ > 0,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
        ∀ L : ℤ, Chom * |Real.log ε| ≤ L → ∀ (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ → ∀ i : ℤ,
          ∫⁻ ω, tiltY M ε L ω i ∂shellTilt M cstar r 0 I K ≤ ENNReal.ofReal CY := by
  obtain ⟨C, Chom, hC, hChom, h⟩ := exists_tiltY_moment d cstar hcstar
  obtain ⟨b, hb, h'⟩ := exists_lintegral_shellTilt_le d cstar hcstar
  let n := r + 4
  refine ⟨Real.exp (2 * n * b ^ 2 * K₁ ^ 2) * (C + 1), Chom, by positivity, hChom, fun ε hε ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h ε hε
  refine ⟨γ₁, hγ₁, fun γ M hM hR hγ L hL I K hK i ↦ ?_⟩
  have hL0 : 0 ≤ L := by
    have : (0 : ℝ) ≤ L := (mul_nonneg (by linarith only [hChom]) (abs_nonneg _)).trans hL
    exact_mod_cast this
  let I' := I.filter fun k ↦ k = i - qibDs d ∨ (i - r - 2 < k ∧ k ≤ i)
  have hcard : I'.card ≤ n := by
    have hsub : I' ⊆ insert (i - qibDs d) (Finset.Ioc (i - r - 2) i) := fun k hk ↦ by
      rw [Finset.mem_insert, Finset.mem_Ioc]
      exact (Finset.mem_filter.1 hk).2
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [Int.card_Ioc]
    lia
  have hfar : ∀ k ∈ I, k ∉ I' → ∀ x ∈ qibRead d i k,
      ∀ y ∈ euclideanBall (0 : Vec d) ((3 : ℝ) ^ (k + r)),
        Real.sqrt d * 3 ^ k ≤ vecNorm (x - y) := by
    intro k hk hk' x hx y hy
    have h1 : ¬(k = i - qibDs d ∨ (i - r - 2 < k ∧ k ≤ i)) := fun h1 ↦
      hk' (Finset.mem_filter.2 ⟨hk, h1⟩)
    rcases hx with ⟨hkN, hx⟩ | ⟨hkD, -⟩
    · have hkN' : k ≤ i - qibN d := hkN
      exact qibAnn_far_ball (by lia) hkN' hx hy
    · exact absurd (Or.inl hkD) h1
  have h2 := h' M γ hM r 0 I K I' n (Finset.filter_subset _ _) hcard (qibRead d i)
    (qibRead_measurable i) hfar (fun ω ↦ tiltY M ε L ω i) (measurable_tiltY M ε L i)
    (measurable_tiltY_shellObs M ε hL0 i)
  refine h2.trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    ((h₁ γ M hM hR hγ L hL i).trans (ENNReal.ofReal_le_ofReal (by linarith only)))
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hK).1 (abs_le.1 hK).2) (by positivity)

end QuenchedIntermittency.OrderTiltEvent
