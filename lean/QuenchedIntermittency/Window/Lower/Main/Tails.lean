module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Prelim.Count.ExcessTail
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.Shells.Tails
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Tails for the local comparison

The homogenization error, upper shell sum and bad-scale count in the local comparison
have uniform tails at the thresholds used to make the forcing small. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Window

/-- At fixed positive tolerance the matching-cutoff homogenization error is exponentially
unlikely at speed `γ ^ (-3/4)`, uniformly in the cube center and scale, for the error of any fixed index
`s ≤ 1/16`. -/
theorem qiwinlowB_error_tail_of_index (d : ℕ) [NeZero d] {cstar ε s : ℝ} (hcstar : 0 < cstar)
    (hε : 0 < ε) (hs : 0 < s) (hs' : s ≤ 1 / 16) :
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (x : Vec d) (k : ℤ),
      M.P.toMeasure {ω | ε < homogErrorS s 1 x k (coeffField M.nu k ω) (sigmaBar M k)} ≤
        ENNReal.ofReal (Real.exp (-(Real.log 2 * γ ^ (-3 / 4 : ℝ)))) := by
  obtain ⟨C, δ, hC, hδ, ht⟩ := homogErrorS_tail_and_moment d cstar hcstar
  let a := min C⁻¹ (ε * s / (2 * C))
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have ha : 0 < a := lt_min (inv_pos.2 hCpos) (by positivity)
  refine ⟨min δ (min (min (1 / 128) (s / 8)) (a ^ (8 : ℕ))), lt_min hδ.1 (lt_min (lt_min (by norm_num)
    (by positivity)) (pow_pos ha _)), ?_⟩
  intro γ hγ hsmall M hM hR x k
  simp only [le_min_iff] at hsmall
  have hγ1 : γ ≤ 1 := hsmall.2.1.1.trans (by norm_num)
  let q := γ ^ (-3 / 4 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ hγ1 (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpow : γ ^ (1 / 8 : ℝ) ≤ a := by
    refine (Real.rpow_le_rpow hγ.le hsmall.2.2 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  have hqγ : q * γ = γ ^ (1 / 4 : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_add_one hγ.ne']
    norm_num
  have hquart : γ ^ (1 / 4 : ℝ) ≤ γ ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
  have hqC : q ≤ (C * γ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (mul_pos hCpos hγ)]
    rw [mul_left_comm, hqγ]
    exact (mul_le_mul_of_nonneg_left (hquart.trans (hpow.trans (min_le_left _ _))) hCpos.le).trans_eq
      (mul_inv_cancel₀ hCpos.ne')
  have hsqrt : Real.sqrt (q * γ) = γ ^ (1 / 8 : ℝ) := by
    rw [hqγ, Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]
    norm_num
  let E (ω : ℤ → ShellField d) := homogErrorS s 1 x k (coeffField M.nu k ω) (sigmaBar M k)
  have hE : Measurable E := FirstOrder.foMeasurable_homogErrorS M k x k hs
    (Annealed.sigmaBar M k).2
  have hsub : {ω | ε < E ω} ⊆ {ω | ENNReal.ofReal ε ^ q ≤ ENNReal.ofReal (E ω) ^ q} :=
    fun ω hω ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hω)) hq0.le
  have hmoment := (ht γ M hM hR hsmall.1 k s
    ⟨by linarith only [hsmall.2.1.2], hs'.trans (by norm_num)⟩ 1 (one_mem _) x).2 q hq hqC
  have hsize : C * s⁻¹ * Real.sqrt (q * γ) ≤ ε / 2 := by
    rw [hsqrt]
    refine (mul_le_mul_of_nonneg_left (hpow.trans (min_le_right _ _)) (by positivity)).trans_eq ?_
    field_simp
  have hε₀ : ENNReal.ofReal ε ^ q ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε)
    ENNReal.ofReal_ne_top).ne'
  calc
    _ ≤ (∫⁻ ω, ENNReal.ofReal (E ω) ^ q ∂M.P.toMeasure) / ENNReal.ofReal ε ^ q :=
      (measure_mono hsub).trans (meas_ge_le_lintegral_div (hE.ennreal_ofReal.pow_const q).aemeasurable
        hε₀ (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top).ne)
    _ ≤ ENNReal.ofReal (ε / 2) ^ q / ENNReal.ofReal ε ^ q :=
      ENNReal.div_le_div_right ((hmoment : _ ≤ _).trans
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsize) hq0.le)) _
    _ = _ := by
      rw [← ENNReal.div_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_div_of_pos hε,
        show ε / 2 / ε = 2⁻¹ by field_simp, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq0.le,
        Real.rpow_def_of_pos (by norm_num), Real.log_inv, neg_mul]

/-- At fixed positive tolerance the matching-cutoff homogenization error is exponentially
unlikely at speed `γ ^ (-3/4)`, uniformly in the cube center and scale. -/
theorem qiwinlowB_error_tail (d : ℕ) [NeZero d] {cstar ε : ℝ} (hcstar : 0 < cstar)
    (hε : 0 < ε) :
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (x : Vec d) (k : ℤ),
      M.P.toMeasure {ω | ε < homogErrorS (1 / 16) 1 x k (coeffField M.nu k ω) (sigmaBar M k)} ≤
        ENNReal.ofReal (Real.exp (-(Real.log 2 * γ ^ (-3 / 4 : ℝ)))) := by
  exact qiwinlowB_error_tail_of_index d hcstar hε (by norm_num) le_rfl

/-- The window shell sum at the band cutoff has a Gaussian tail at the threshold
`γ ^ (-3/8)`. -/
theorem qiwinlowB_shell_tail (d : ℕ) :
    ∃ c > (0 : ℝ), ∀ (M : ABKModel d) (V : Window d) (l : ℤ),
      M.P.toMeasure {ω | M.gamma ^ (-3 / 8 : ℝ) < windowShellSum M.gamma l V ω} ≤
        ENNReal.ofReal (2 * Real.exp (-(c * M.gamma ^ (-3 / 4 : ℝ)))) := by
  obtain ⟨c, hc, _, H⟩ := windowShellSum_gaussian d
  refine ⟨c, hc, fun M V l ↦ ?_⟩
  have ht := (H M V).2 l |>.2 (M.gamma ^ (-3 / 8 : ℝ)) (Real.rpow_nonneg M.shellPrefix.gamma_pos.le _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul M.shellPrefix.gamma_pos.le,
    show (-3 / 8 : ℝ) * (↑(2 : ℕ) : ℝ) = -3 / 4 by norm_num] at ht
  exact ht

/-- The empty-marked-set regularity count of a comparison window has an exponential
tail with rate proportional to `γ⁻¹`. The observation region is the neighbourhood
used by the localized drift estimate. -/
theorem qiwinlowB_count_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt : ℝ}
    (hcstar : 0 < cstar) (hε₀ : 0 < ε₀) (hδcnt : δcnt ∈ Set.Ioc 0 1) :
    ∃ γ₀ K c : ℝ, 0 < γ₀ ∧ 0 < K ∧ 0 < c ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (V : Window d), V.rot = 1 → ∀ (l : ℤ), V.scale ≤ l → ∀ (h : ℕ) (t : ℝ), 0 ≤ t →
        M.P.toMeasure {ω | ENNReal.ofReal t < windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V l ω} ≤
          ENNReal.ofReal (K * Real.exp (-(c * t / γ))) := by
  obtain ⟨C, δ, hC, hδ, H⟩ := pre_count_excess_tail d hd cstar ε₀ hcstar hε₀
  let a := rhoC d
  have ha : 0 < a := by
    unfold a rhoC rho2
    positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * ((2 * a + 1) * Real.sqrt d))
    (show (1 : ℝ) < 3 by norm_num)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min δ (δcnt / C), C * (3 : ℝ) ^ ((d : ℤ) * (N : ℤ)), C⁻¹,
    lt_min hδ (div_pos hδcnt.1 hCpos), by positivity, inv_pos.2 hCpos, ?_⟩
  intro γ hγ hsmall M hM hR V hV l hl h t ht
  have hrot : (V.rot : Mat d) = 1 := congrArg Subtype.val hV
  have hone (x : Vec d) : matVecMul (1 : Mat d) x = x := Matrix.one_mulVec x
  have hc : V.centre ∈ V.carrier := by
    simpa only [hrot, hone] using V.centre_mem_carrier
  have hn : V.centre ∈ V.nbhd a := by
    refine ⟨V.centre, hc, ?_⟩
    rw [sub_self, show vecNorm (0 : Vec d) = 0 by simp [vecNorm]]
    exact mul_pos (mul_pos ha (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_neZero d))) (by positivity)
  have hsub : V.nbhd a ⊆ cube V.centre (V.scale + N) := by
    intro x hx
    apply mem_cube_iff_norm_sub_lt.2
    rw [zpow_add₀ three_ne_zero, zpow_natCast]
    have hb := (ShellField.norm_vec_le_vecNorm (x - V.centre)).trans
      (rootNear_vecNorm_sub_le_of_mem_nbhd V hx hn)
    have h := mul_lt_mul_of_pos_right hN (zpow_pos (show (0 : ℝ) < 3 by norm_num) V.scale)
    linarith only [hb, h, show (3 : ℝ) ^ N * (3 : ℝ) ^ V.scale =
      (3 : ℝ) ^ V.scale * (3 : ℝ) ^ N by ring]
  have hϑ : δcnt ∈ Set.Icc (C * γ) 1 :=
    ⟨by linarith only [(le_div_iff₀ hCpos).1 (hsmall.trans (min_le_right _ _))], hδcnt.2⟩
  have hb := H γ M hM hR (hsmall.trans (min_le_left _ _)) ∅ V.scale (V.scale + N) l
    (by omega) hl V.centre (V.nbhd a) hsub δcnt hϑ (fun _ ↦ ε₀) (fun _ _ ↦ le_rfl) t ht
  have he : -t / (C * γ) = -(C⁻¹ * t / γ) := by ring
  have hid : matVecMul (1 : Mat d) = id := funext hone
  have hthreshold : countThreshold ε₀ h ∅ V.scale = fun _ ↦ ε₀ := by
    funext j
    simp [countThreshold]
  simpa only [windowCount, hrot, hid, Set.preimage_id, hthreshold, add_sub_cancel_left, he] using hb

end QuenchedIntermittency.Window
