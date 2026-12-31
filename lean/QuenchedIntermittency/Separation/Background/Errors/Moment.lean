module

public import QuenchedIntermittency.Separation.Background.Errors.Meas
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Count.AnnularMoments
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellMoments
import AnomalousScaling.Prelim.CountGeo.Summation
import IntermittentField.Inviscid.Selection.Moment
import IntermittentField.Exponents.Conventions.Step.Short

/-!
# The moment bound `E Y_i ≤ C_Y` (`l.sep.background`)

`sections/08-separation.tex:20`: `E Y_i ≤ C_Y`, with `C_Y` depending only on `d` and `c*`, for `γ ≤ γ₂`.
The three terms of `Y_i` are bounded in `L¹`: `Z_i/γ` through the moment of order `q = 2048 d` of AZ's
`pre_count_annular_column_moment_s` at `s = 2^{-10}`; the central term and the annulus terms through
the second moments of the shell sizes `countZeta_square_moment`, `R_i ⊆ □_{i+1}`, and the geometric decay
`3^{-s(D_*+n)}` against the linear growth `d log 3 · n` of those moments.
-/

public section

open MeasureTheory Homogenization IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The annulus terms: `∑_n 3^{-s(D_*+n)} (1 + d log 3 (D_*+1+n) + c) ≤ B`, `B` depending only on `d`, `c`. -/
private theorem qib_annulus_series (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n)))) *
      ENNReal.ofReal (1 + (d : ℝ) * Real.log 3 * (((qibDs d + 1 + n : ℤ).toNat : ℕ) : ℝ) + c) ≤
        ENNReal.ofReal B := by
  have hs : qibS = 1 / 1024 := rfl
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ (d : ℝ) * Real.log 3 := by positivity
  have hD : (0 : ℝ) ≤ qibDs d := by unfold qibDs; push_cast; positivity
  set K : ℝ := 1 + c + (d : ℝ) * Real.log 3 * ((qibDs d : ℝ) + 2) with hK
  set ρ : ℝ := (3 : ℝ) ^ (-(qibS / 2)) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [hs]; norm_num)
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K * 2048 * (1 - ρ)⁻¹, mul_nonneg (by positivity) (inv_nonneg.2 (sub_pos.2 hρ1).le),
    tsum_ofReal_geometric_le (B := K * 2048) (by positivity) hρ0 hρ1 fun n ↦ ?_⟩
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcast : (((qibDs d + 1 + n : ℤ).toNat : ℕ) : ℝ) = (qibDs d : ℝ) + 1 + n := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by unfold qibDs; positivity)]
    push_cast; ring
  rw [hcast]
  have h1 : 1 + n ≤ 2048 * (3 : ℝ) ^ (qibS * n / 2) := by
    have := IntermittentField.exconv_one_add_le_rpow (x := qibS * n / 2) (by rw [hs]; positivity)
    rw [hs] at this ⊢
    linarith only [this]
  have hL : 1 + (d : ℝ) * Real.log 3 * ((qibDs d : ℝ) + 1 + n) + c ≤ K * (1 + n) := by
    rw [hK]
    nlinarith only [hb, hD, hn, hc, mul_nonneg hb hD, mul_nonneg hb hn, mul_nonneg hb (mul_nonneg hD hn)]
  have hw : (3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n))) ≤ (3 : ℝ) ^ (-(qibS * n)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hs]; nlinarith only [hD])
  have hρn : ρ ^ n = (3 : ℝ) ^ (-(qibS * n / 2)) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hmul : (3 : ℝ) ^ (-(qibS * n)) * (3 : ℝ) ^ (qibS * n / 2) = ρ ^ n := by
    rw [hρn, ← Real.rpow_add (by norm_num)]; congr 1; ring
  calc (3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n))) * (1 + (d : ℝ) * Real.log 3 * ((qibDs d : ℝ) + 1 + n) + c)
      ≤ (3 : ℝ) ^ (-(qibS * n)) * (K * (2048 * (3 : ℝ) ^ (qibS * n / 2))) := by
        refine mul_le_mul hw (hL.trans ?_) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by rw [hK]; positivity)
    _ = K * 2048 * ρ ^ n := by rw [← hmul]; ring

/-- **(Lemma 10.1, the moment of `Y_i`.)** There are `C_Y` and `γ₂ > 0`, depending only on `d` and `c*`, such
that `E Y_i ≤ C_Y` for `γ ≤ γ₂`, every law `M` with the properties of Assumption 1.1 and every `i ∈ ℤ`. -/
theorem qibackA_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₂ : ℝ, 0 ≤ C ∧ 0 < γ₂ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₂ → ∀ i : ℤ,
        ∫⁻ ω, qibY M ω i ∂M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨H, A, δ, hH, hA, hδ, hZ⟩ := pre_count_annular_column_moment_s d cstar hcstar qibS
    (by norm_num [qibS]) (by norm_num [qibS])
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set q : ℝ := 2048 * d with hq
  have hq1 : 1 < q := by rw [hq]; linarith only [hd1]
  have hqd : 2 * (d : ℝ) / qibS ≤ q := by rw [hq]; norm_num [qibS]; linarith only [hd1]
  set c₀ : ℝ := gammaMomentConst 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := (gammaMomentConst_pos (by norm_num)).le
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  obtain ⟨B, hB0, hB⟩ := qib_annulus_series d hc₀0
  set Lc : ℝ := 1 + (d : ℝ) * Real.log 3 * ((qibDs d).toNat : ℕ) + c₀ * 1 with hLc
  refine ⟨A * q + Lc + B, min δ (1 / (2 * q * H)), by positivity, lt_min hδ (by positivity), ?_⟩
  intro γ M hM hR hγ i
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain rfl := hM.1
  have hγδ : M.gamma ≤ δ := hγ.trans (min_le_left _ _)
  have hγq : 2 * q ≤ (H * M.gamma)⁻¹ := by
    have h : M.gamma ≤ 1 / (2 * q * H) := hγ.trans (min_le_right _ _)
    have hH0 : 0 < H := zero_lt_one.trans_le hH
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    calc H * M.gamma ≤ H * (1 / (2 * q * H)) := mul_le_mul_of_nonneg_left h hH0.le
      _ = (2 * q)⁻¹ := by field_simp
  set μ := M.P.toMeasure with hμ
  have hζ : ∀ l k : ℤ, ∫⁻ ω, countZeta M.gamma ∅ ω (0 : Vec d) l k ^ 2 ∂μ ≤
      ENNReal.ofReal (1 + (d : ℝ) * Real.log 3 * ((l - k).toNat : ℕ) + c₀ * 1) := fun l k ↦ by
    have h := countZeta_square_moment M ∅ 0 l k (q := 1) le_rfl
    simpa using h
  -- the pointwise reduction to `countZeta`
  let Z : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 i
  let w : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n))))
  let ζ : ℤ → ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun l k ω ↦ countZeta M.gamma ∅ ω (0 : Vec d) l k
  have hζm : ∀ l k, Measurable (ζ l k) := fun l k ↦ measurable_countZeta M.gamma ∅ 0 l k
  have hann : qibAnn d i ⊆ cube (0 : Vec d) (i + 1) := fun z hz ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero]
    have h3 : (3 : ℝ) ^ (i + 1) = 3 * 3 ^ i := by rw [zpow_add_one₀ (by norm_num)]; ring
    have := hz.2
    have h0 : (0 : ℝ) < 3 ^ i := zpow_pos (by norm_num) _
    linarith only [this, h3, h0]
  have hle : ∀ ω, qibY M ω i ≤ Z ω / ENNReal.ofReal M.gamma + ζ i (i - qibDs d) ω ^ 2 +
      ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω ^ 2 := fun ω ↦ by
    unfold qibY
    refine add_le_add (add_le_add le_rfl (le_of_eq ?_)) (ENNReal.tsum_le_tsum fun n ↦
      mul_le_mul_right (pow_le_pow_left' ?_ 2) _)
    · simp [ζ, countZeta]
    · exact countShellSup_mono (hann.trans (by simp)) _
  have hZm : Measurable Z := measurable_countZ_s M (by norm_num [qibS]) qibCd_ge_hundred ∅ 0 i
  have hI1 : ∫⁻ ω, Z ω / ENNReal.ofReal M.gamma ∂μ ≤ ENNReal.ofReal (A * q) := by
    have h1 := hZ M.gamma M hM hR hγδ (qibCd d) qibCd_ge_hundred ∅ 0 i q hq1.le hqd hγq
    have h2 := IntermittentField.ivselA_lintegral_le_rpow hZm.aemeasurable hq1 (μ := μ)
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by simpa using hγ0))]
    calc (∫⁻ ω, Z ω ∂μ) * (ENNReal.ofReal M.gamma)⁻¹
        ≤ ENNReal.ofReal (A * q * M.gamma) * (ENNReal.ofReal M.gamma)⁻¹ :=
          mul_le_mul_left (h2.trans h1) _
      _ = ENNReal.ofReal (A * q) := by
          rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hγ0]
          congr 1; field_simp
  have hI2 : ∫⁻ ω, ζ i (i - qibDs d) ω ^ 2 ∂μ ≤ ENNReal.ofReal Lc := by
    refine (hζ i (i - qibDs d)).trans (le_of_eq ?_)
    rw [hLc, sub_sub_cancel]
  have hI3 : ∫⁻ ω, ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω ^ 2 ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_tsum (f := fun (n : ℕ) ω ↦ w n * ζ (i + 1) (i - qibDs d - n) ω ^ 2)
      fun n ↦ (measurable_const.mul ((hζm _ _).pow_const 2)).aemeasurable]
    refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_) hB
    rw [lintegral_const_mul _ ((hζm _ _).pow_const 2)]
    refine mul_le_mul_right ((hζ (i + 1) (i - qibDs d - n)).trans (le_of_eq ?_)) _
    rw [show i + 1 - (i - qibDs d - n) = qibDs d + 1 + n by ring, mul_one]
  calc ∫⁻ ω, qibY M ω i ∂μ ≤ ∫⁻ ω, (Z ω / ENNReal.ofReal M.gamma + ζ i (i - qibDs d) ω ^ 2 +
        ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω ^ 2) ∂μ := lintegral_mono hle
    _ = ∫⁻ ω, Z ω / ENNReal.ofReal M.gamma ∂μ + ∫⁻ ω, ζ i (i - qibDs d) ω ^ 2 ∂μ +
        ∫⁻ ω, ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω ^ 2 ∂μ := by
        have h1 := lintegral_add_left (μ := μ) (hZm.div_const (ENNReal.ofReal M.gamma))
          (fun ω ↦ ζ i (i - qibDs d) ω ^ 2)
        exact (lintegral_add_left (μ := μ) ((hZm.div_const (ENNReal.ofReal M.gamma)).add
          ((hζm i (i - qibDs d)).pow_const 2))
          (fun ω ↦ ∑' n : ℕ, w n * ζ (i + 1) (i - qibDs d - n) ω ^ 2)).trans
          (congrArg (fun x ↦ x + _) h1)
    _ ≤ ENNReal.ofReal (A * q) + ENNReal.ofReal Lc + ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (A * q + Lc + B) := by
        have hLc0 : 0 ≤ Lc := by
          have := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hlog) (Nat.cast_nonneg (α := ℝ) (qibDs d).toNat)
          rw [hLc]; linarith only [this, hc₀0]
        have hAq : 0 ≤ A * q := by positivity
        rw [ENNReal.ofReal_add (add_nonneg hAq hLc0) hB0, ENNReal.ofReal_add hAq hLc0]

end QuenchedIntermittency.Separation
