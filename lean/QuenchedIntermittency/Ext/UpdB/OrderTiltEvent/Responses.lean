module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.CountGeo.Variables
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.AnnularMoments
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.HomogModel.ResponseTail
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The responses of a cube below a cutoff

Section 11, Step 6c (`12-order.tex:292–298`): the variable `sup_{b ≤ j - L} 𝔍(Q; a_b, σ̄_b)` of a
cube `Q` of side `3^j`. In every `L^q`, its norm is at most `C ε γ` if `L ≥ C_hom |log ε|`, for `γ`
small depending on `ε`, and at most `C γ` for every `L ≥ 0`. In the second bound the levels
`j - C_hom log 2 < b ≤ j` are controlled by the average of the responses of the subcubes of side
`3^b`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ} [NeZero d]

/-- `sup_{b ≤ j - L} 𝔍(Q; a_b, σ̄_b)` for the cube `Q` of side `3^j` about `y`. -/
@[expose] noncomputable def cutoffResponse (M : ABKModel d) (L : ℤ) (j : ℤ) (y : Vec d)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ b : ℤ, ⨆ _ : b ≤ j - L, ENNReal.ofReal (coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b))

/-- The response is measurable for every `σ`-algebra which makes the values of the field on the
closed cube measurable. -/
theorem measurable_coarseJ_coeffField {mΩ : MeasurableSpace (ℤ → ShellField d)} (M : ABKModel d)
    (b j : ℤ) (y : Vec d)
    (h : ∀ x ∈ closure (cube y j), ∀ k m, Measurable fun ω ↦ coeffField M.nu b ω x k m) :
    Measurable fun ω ↦ coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b) := by
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hU := isOpenBoundedConvexDomain_rotCube hR y j
  have hne := (rotCube_isDomain hR y j).2.2
  rw [compare_rotCube_one] at hU hne
  exact measurable_coarseJ_of M.nu_pos hU hne
    (fun ω k m ↦ (continuous_coeffField M.nu b ω).matrix_elem k m)
    (fun ω x k m ↦ coeffField_add_swap M.nu b ω x k m) h _

theorem measurable_cutoffResponse_of {mΩ : MeasurableSpace (ℤ → ShellField d)} (M : ABKModel d)
    (L j : ℤ) (y : Vec d)
    (h : ∀ b ≤ j - L, ∀ x ∈ closure (cube y j), ∀ k m,
      Measurable fun ω ↦ coeffField M.nu b ω x k m) : Measurable (cutoffResponse M L j y) :=
  .iSup fun b ↦ .iSup fun hb ↦ (measurable_coarseJ_coeffField M b j y (h b hb)).ennreal_ofReal

omit [NeZero d] in
theorem measurable_coeffField_apply (M : ABKModel d) (b : ℤ) (x : Vec d) (k m : Fin d) :
    Measurable fun ω : ℤ → ShellField d ↦ coeffField M.nu b ω x k m :=
  measurable_coeffField_entry_of M.nu b x (Cutoff.measurableSet_lowerTailGoodSet d)
    (fun L _ a c ↦ (ShellField.measurable_eval_entry x a c).comp (measurable_pi_apply L)) k m

theorem measurable_cutoffResponse (M : ABKModel d) (L j : ℤ) (y : Vec d) :
    Measurable (cutoffResponse M L j y) :=
  measurable_cutoffResponse_of M L j y fun b _ x _ k m ↦ measurable_coeffField_apply M b x k m

/-- Powers of a stretched exponential tail, as a bound for the positive part. -/
private theorem lintegral_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ K q : ℝ} (hσ : 0 < σ) (hK : 0 < K) (hq : 1 ≤ q) {Y : Ω → ℝ}
    (hYm : Measurable Y) (hY : IsBigOWith μ (gammaSigma σ) Y K) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ^ q ∂μ ≤
      ENNReal.ofReal (gammaMomentConst σ * q ^ σ⁻¹ * K) ^ q := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have h1 : IsBigOWith μ (gammaSigma σ) (fun ω ↦ max (Y ω) 0) K := by
    rw [isBigOWith_gammaSigma_iff] at hY ⊢
    intro t ht
    refine le_trans (measureReal_mono fun ω hω ↦ ?_) (hY ht)
    have h2 : K * t < max (Y ω) 0 := hω
    exact (lt_max_iff.1 h2).resolve_right (not_lt.2 (by positivity))
  have h := lintegral_rpow_le_of_isBigOWith_gammaSigma hσ hK hq (fun ω ↦ le_max_right (Y ω) 0)
    (hYm.max measurable_const).aemeasurable h1
  have hc : 0 ≤ gammaMomentConst σ := (gammaMomentConst_pos hσ).le
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0] at h
  refine le_trans (lintegral_mono fun ω ↦ ?_) h
  rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hq0]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hq0

/-- The bound of the levels `b ≤ j - C_hom |log ε|`. -/
theorem exists_cutoffResponse_hom (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (q : ℝ)
    (hq : 1 ≤ q) :
    ∃ C Chom γ₀ : ℝ, 1 ≤ C ∧ 8 ≤ Chom ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), γ ≤ ε / C → ∀ L : ℤ, Chom * |Real.log ε| ≤ L →
          ∀ (j : ℤ) (y : Vec d), ∫⁻ ω, cutoffResponse M L j y ω ^ q ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * ε * γ) ^ q := by
  obtain ⟨C, Chom, γ₀, hC, hChom, hγ₀, h⟩ := Prelim.homog_coarseJ_sup_tail d cstar hcstar
  have hC0 := zero_lt_one.trans_le hC
  have hc1 := gammaMomentConst_pos (show (0 : ℝ) < 1 by norm_num)
  have hc4 := gammaMomentConst_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  have hq0 := zero_lt_one.trans_le hq
  set G : ℝ := gammaMomentConst 1 * q ^ (1 : ℝ)⁻¹ * C + gammaMomentConst (1 / 4) * q ^ (1 / 4 : ℝ)⁻¹ * C ^ 2
    with hG
  have hG0 : 0 < G := by positivity
  refine ⟨max C G, Chom, γ₀, hC.trans (le_max_left _ _), hChom, hγ₀, ?_⟩
  intro γ M hM hR hγ ε hε hγε L hL j y
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hε0 : 0 < ε := hε.1
  obtain ⟨Y, Z, hY, hZ, hYZ, hYt, hZt⟩ := h γ M hM hR hγ j ε hε
    (hγε.trans (div_le_div_of_nonneg_left hε0.le hC0 (le_max_left _ _))) 1 (one_mem _) y
  have h1 : ∀ᵐ ω ∂M.P.toMeasure,
      cutoffResponse M L j y ω ≤ ENNReal.ofReal (Y ω) + ENNReal.ofReal (Z ω) := by
    filter_upwards [hYZ] with ω hω
    refine iSup₂_le fun b hb ↦ (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have h2 := hω b (by
      have : (b : ℝ) ≤ j - L := by exact_mod_cast hb
      linarith only [this, hL])
    rwa [compare_rotCube_one] at h2
  have he : Real.exp (-1 / (C * γ)) ≤ C * γ := by
    have h2 := Prelim.homog_exp_neg_inv_le (a := C⁻¹) (by positivity) hγ0 1
    rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, inv_inv] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1
    field_simp
  have hY1 := lintegral_tail_le one_pos (by positivity) hq hY hYt
  have hZ1 := lintegral_tail_le (by norm_num) (by positivity) hq hZ hZt
  have h3 : (∫⁻ ω, cutoffResponse M L j y ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (max C G * ε * γ) := by
    have h4 {f : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞}
        (hf : ∫⁻ ω, f ω ^ q ∂M.P.toMeasure ≤ B ^ q) :
        (∫⁻ ω, f ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ B := by
      rwa [one_div, ENNReal.rpow_inv_le_iff hq0]
    calc _ ≤ (∫⁻ ω, ((fun ω ↦ ENNReal.ofReal (Y ω)) + fun ω ↦ ENNReal.ofReal (Z ω)) ω ^ q
            ∂M.P.toMeasure) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae (h1.mono fun ω hω ↦
            ENNReal.rpow_le_rpow hω hq0.le)) (by positivity)
      _ ≤ _ := ENNReal.lintegral_Lp_add_le hY.ennreal_ofReal.aemeasurable
            hZ.ennreal_ofReal.aemeasurable hq
      _ ≤ _ := add_le_add (h4 hY1) (h4 hZ1)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ gammaMomentConst 1 * q ^ (1 : ℝ)⁻¹ * (C * ε * γ) +
                gammaMomentConst (1 / 4) * q ^ (1 / 4 : ℝ)⁻¹ * (C * ε * (C * γ)) := by gcongr
            _ = G * ε * γ := by rw [hG]; ring
            _ ≤ _ := by gcongr; exact le_max_right _ _
  rwa [one_div, ENNReal.rpow_inv_le_iff hq0] at h3

/-- The response of a cube at a cutoff below its side: it is at most one of the responses of the
subcubes of the size of the cutoff. -/
private theorem exists_coarseJ_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (q : ℝ)
    (hq : 1 ≤ q) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (j : ℤ) (n : ℕ) (y : Vec d),
          ∫⁻ ω, ENNReal.ofReal (coarseJ (cube y j) (coeffField M.nu (j - n) ω)
            (sigmaBar M (j - n))) ^ q ∂M.P.toMeasure ≤
              (3 : ℝ≥0∞) ^ (d * n) * ENNReal.ofReal (C * γ) ^ q := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  have hC0 := zero_lt_one.trans_le hC
  have hq0 := zero_lt_one.trans_le hq
  refine ⟨2 * q * C ^ 2, min (min γ₀ (1 / 8)) (2 * q * C)⁻¹, by positivity,
    lt_min (lt_min hγ₀.1 (by norm_num)) (by positivity), ?_⟩
  intro γ M hM hR hγ j n y
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  set b : ℤ := j - n with hb
  have hγ8 : γ ≤ 1 / 8 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h2q : 2 * q ≤ (C * γ)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    calc C * γ ≤ C * (2 * q * C)⁻¹ := by gcongr; exact hγ.trans (min_le_right _ _)
      _ = _ := by field_simp
  let E (z : Vec d) (ω : ℤ → ShellField d) := homogErrorS 1 1 z b (coeffField M.nu b ω) (sigmaBar M b)
  have hEm (z : Vec d) : ∫⁻ ω, ENNReal.ofReal (E z ω ^ 2) ^ q ∂M.P.toMeasure ≤
      ENNReal.ofReal (2 * q * C ^ 2 * γ) ^ q := by
    have h1 := (h γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) b 1
      ⟨by linarith only [hγ8], le_rfl⟩ 1 hI z).2 (2 * q) (by linarith only [hq]) h2q
    rw [inv_one, mul_one, ENNReal.rpow_mul, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)] at h1
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h1.trans_eq ?_)
    · rw [ENNReal.rpow_mul, ENNReal.rpow_two, ← ENNReal.ofReal_pow (homogErrorS_nonneg one_pos ..)]
      rfl
    · congr 2
      ring
  let hfin := finite_cellIndex d b j
  let F := hfin.toFinset
  let c (z : Fin d → ℤ) : Vec d := y + (3 : ℝ) ^ b • fun i ↦ (z i : ℝ)
  have hcard : F.card = 3 ^ (d * n) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, TwoLevel.ncard_cellIndex_eq_pow (by lia)]
    congr 2
    lia
  have hpt (ω : ℤ → ShellField d) :
      ENNReal.ofReal (coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b)) ^ q ≤
        ∑ z ∈ F, ENNReal.ofReal (E (c z) ω ^ 2) ^ q := by
    set r := coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b) with hr
    have hσ : 0 < sigmaBar M b := (Annealed.sigmaBar M b).2
    by_cases h0 : r ≤ 0
    · rw [ENNReal.ofReal_of_nonpos h0, ENNReal.zero_rpow_of_pos hq0]
      exact zero_le
    suffices hz : ∃ z ∈ F, r ≤ E (c z) ω ^ 2 by
      obtain ⟨z, hz, hrz⟩ := hz
      exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hrz) hq0.le).trans
        (Finset.single_le_sum (f := fun z ↦ ENNReal.ofReal (E (c z) ω ^ 2) ^ q)
          (fun _ _ ↦ zero_le) hz)
    by_contra hcon
    push Not at hcon
    classical
    have h1 := coarseJ_rotCube_le_average hI
      (coeffField_isUniformlyElliptic M.nu_pos b ω (rotCube_isDomain hI y j).2.1) hσ n
    rw [compare_rotCube_one, ← hr, ← hb] at h1
    have himg : triadicSubcubes (1 : Mat d) y j b = ↑(F.image fun z ↦ rotCube (1 : Mat d) (c z) b) := by
      ext Q
      simp only [triadicSubcubes, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, F,
        Set.Finite.coe_toFinset, eq_comm, c]
    rw [himg, finsum_mem_coe_finset] at h1
    have h2 : ∀ Q ∈ F.image fun z ↦ rotCube (1 : Mat d) (c z) b,
        coarseJ Q (coeffField M.nu b ω) (sigmaBar M b) < r := fun Q hQ ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hQ
      exact (coarseJ_le_homogErrorS_sq hI (coeffField_isUniformlyElliptic M.nu_pos b ω
        (rotCube_isDomain hI _ b).2.1) one_pos hσ).trans_lt (hcon z hz)
    have hne : (F.image fun z ↦ rotCube (1 : Mat d) (c z) b).Nonempty := by
      refine Finset.Nonempty.image (Finset.card_pos.1 ?_) _
      rw [hcard]
      positivity
    have h3 := Finset.sum_lt_sum_of_nonempty hne h2
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((F.image fun z ↦ rotCube (1 : Mat d) (c z) b).card : ℝ) ≤ 3 ^ (d * n) := by
      have := (Finset.card_image_le (s := F) (f := fun z ↦ rotCube (1 : Mat d) (c z) b)).trans_eq hcard
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)] at h1
    have h5 := mul_le_mul_of_nonneg_right h4 (not_le.1 h0).le
    linarith only [h1, h3, h5]
  refine (lintegral_mono hpt).trans ?_
  have hEmeas (z : Vec d) : Measurable (E z) := count_cutoff_error_measurable M z b b one_pos
  rw [lintegral_finsetSum _ fun z _ ↦ ((hEmeas _).pow_const 2).ennreal_ofReal.pow_const q]
  refine (Finset.sum_le_card_nsmul _ _ _ fun z _ ↦ hEm _).trans_eq ?_
  rw [hcard, nsmul_eq_mul]
  push_cast
  rfl

/-- The bound of all levels `b ≤ j`, with a constant independent of `ε`. -/
theorem exists_cutoffResponse_mid (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (q : ℝ)
    (hq : 1 ≤ q) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (L : ℤ), 0 ≤ L → ∀ (j : ℤ) (y : Vec d),
          ∫⁻ ω, cutoffResponse M L j y ω ^ q ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ) ^ q := by
  obtain ⟨C₁, Chom, γ₁, hC₁, hChom, hγ₁, h₁⟩ := exists_cutoffResponse_hom d cstar hcstar q hq
  obtain ⟨C₂, γ₂, hC₂, hγ₂, h₂⟩ := exists_coarseJ_moment d cstar hcstar q hq
  have hq0 := zero_lt_one.trans_le hq
  have hC₁0 := zero_lt_one.trans_le hC₁
  set N := ⌈Chom * |Real.log (1 / 2)|⌉₊ with hN
  set A : ℝ := 1 + ∑ n ∈ Finset.range N, (3 : ℝ) ^ (d * n) with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ by positivity)
  set C := max C₁ C₂ with hC
  have hC0 : 0 < C := lt_max_of_lt_left hC₁0
  refine ⟨A * C, min (min γ₁ γ₂) (1 / 2 / C₁), by positivity,
    lt_min (lt_min hγ₁.1 hγ₂) (by positivity), ?_⟩
  intro γ M hM hR hγ L hL j y
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have h3 := h₁ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) (1 / 2)
    ⟨by norm_num, le_rfl⟩ (hγ.trans (min_le_right _ _)) N (by exact_mod_cast Nat.le_ceil _) j y
  have h4 := h₂ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) j
  let J (n : ℕ) (ω : ℤ → ShellField d) := ENNReal.ofReal (coarseJ (cube y j)
    (coeffField M.nu (j - n) ω) (sigmaBar M (j - n)))
  have hJ (n : ℕ) : Measurable (J n) := (measurable_coarseJ_coeffField M (j - n) j y
    fun x _ k m ↦ measurable_coeffField_apply M (j - n) x k m).ennreal_ofReal
  have hpt (ω : ℤ → ShellField d) : cutoffResponse M L j y ω ^ q ≤
      cutoffResponse M N j y ω ^ q + ∑ n ∈ Finset.range N, J n ω ^ q := by
    rw [← ENNReal.le_rpow_inv_iff hq0]
    refine iSup₂_le fun b hb ↦ ?_
    rw [ENNReal.le_rpow_inv_iff hq0]
    by_cases hbN : b ≤ j - N
    · exact (ENNReal.rpow_le_rpow (le_iSup₂ (f := fun (b : ℤ) (_ : b ≤ j - N) ↦ ENNReal.ofReal
        (coarseJ (cube y j) (coeffField M.nu b ω) (sigmaBar M b))) b hbN) hq0.le).trans le_self_add
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - b by lia)
      obtain rfl : b = j - n := by lia
      exact (Finset.single_le_sum (f := fun n ↦ J n ω ^ q) (fun _ _ ↦ zero_le)
        (Finset.mem_range.2 (show n < N by lia))).trans le_add_self
  have hG : ENNReal.ofReal (C₁ * (1 / 2) * γ) ^ q ≤ ENNReal.ofReal (C * γ) ^ q := by
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq0.le
    have := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hγ0.le
    have h0 := mul_pos hC₁0 hγ0
    linarith only [this, h0]
  have hG' : ENNReal.ofReal (C₂ * γ) ^ q ≤ ENNReal.ofReal (C * γ) ^ q :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ0.le)) hq0.le
  calc _ ≤ ∫⁻ ω, (cutoffResponse M N j y ω ^ q + ∑ n ∈ Finset.range N, J n ω ^ q)
          ∂M.P.toMeasure := lintegral_mono hpt
    _ = ∫⁻ ω, cutoffResponse M N j y ω ^ q ∂M.P.toMeasure +
          ∑ n ∈ Finset.range N, ∫⁻ ω, J n ω ^ q ∂M.P.toMeasure := by
        rw [lintegral_add_left ((measurable_cutoffResponse M N j y).pow_const q),
          lintegral_finsetSum _ fun n _ ↦ (hJ n).pow_const q]
    _ ≤ ENNReal.ofReal (C * γ) ^ q +
          ∑ n ∈ Finset.range N, (3 : ℝ≥0∞) ^ (d * n) * ENNReal.ofReal (C * γ) ^ q :=
        add_le_add (h3.trans hG) (Finset.sum_le_sum fun n _ ↦ (h4 n y).trans (mul_le_mul_right hG' _))
    _ = ENNReal.ofReal A * ENNReal.ofReal (C * γ) ^ q := by
        rw [← Finset.sum_mul, ← one_add_mul, hA, ENNReal.ofReal_add zero_le_one
          (Finset.sum_nonneg fun n _ ↦ by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
        simp only [ENNReal.ofReal_pow (zero_le_three (α := ℝ)), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal A ^ q * ENNReal.ofReal (C * γ) ^ q :=
        mul_le_mul_left (ENNReal.le_rpow_self_of_one_le (ENNReal.one_le_ofReal.2 hA1) hq) _
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

end QuenchedIntermittency.OrderTiltEvent
