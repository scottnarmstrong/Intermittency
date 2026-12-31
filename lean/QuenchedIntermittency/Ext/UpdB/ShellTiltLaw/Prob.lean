module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Events
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Size

/-! # The probabilities of the events of Step D5.1

Step D5.1 of `sections/13-bshells.tex`: with large constants, the complements of `A_base`, `A_unmod(r)`,
`A_sh(k)` and `A_fl(r)` have probability at most `(404 L)⁻¹` under the tilted law. For the errors,
which do not see the tilt, this follows from the moment of order `L` under the model law. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling AnomalousScaling.Root
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-! ### The scaling of the shells -/

private theorem shellWeight_normalizedShell (γ : ℝ) (k : ℤ) (j : ShellField d) (y : Vec d) :
    shellWeight 0 (normalizedShell γ k 0 j) y =
      ((3 : ℝ) ^ (γ * (k : ℝ)))⁻¹ * shellWeight k j ((3 : ℝ) ^ k • y) := by
  have h : ShellField.triadicScale γ k (normalizedShell γ k 0 j) = j := ShellField.ext fun x ↦ by
    rw [ShellField.triadicScale_apply, normalizedShell_apply, zero_add,
      smul_inv_smul₀ (by positivity)]
    exact smul_inv_smul₀ (Real.rpow_pos_of_pos three_pos _).ne' _
  have h1 := shellWeight_triadicScale γ k (normalizedShell γ k 0 j) ((3 : ℝ) ^ k • y)
  rw [h, inv_smul_smul₀ (by positivity)] at h1
  rw [h1, inv_mul_cancel_left₀ (by positivity)]

/-- The size of a shell on `□_l` is the size of the normalized shell on `□_{l-k}`. -/
theorem shellSize_eq_normalizedShell (γ : ℝ) (k l : ℤ) (j : ShellField d) :
    shellSize γ k (cube 0 l) j = shellSize γ 0 (cube 0 (l - k)) (normalizedShell γ k 0 j) := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h (x : Vec d) : x ∈ cube 0 l ↔ ((3 : ℝ) ^ k)⁻¹ • x ∈ cube (0 : Vec d) (l - k) := by
    rw [mem_cube_iff_norm_sub_lt, mem_cube_iff_norm_sub_lt, sub_zero, sub_zero, norm_smul, norm_inv,
      Real.norm_of_nonneg h3.le, inv_mul_lt_iff₀ h3, zpow_sub₀ (by norm_num)]
    field_simp
  have hw (y : Vec d) := shellWeight_normalizedShell γ k j y
  have h1 : (3 : ℝ) ^ (-(γ * (k : ℝ))) = ((3 : ℝ) ^ (γ * (k : ℝ)))⁻¹ := Real.rpow_neg (by norm_num) _
  rw [shellSize, shellSize, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  simp only [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ le_iSup₂_of_le _ ((h x).1 hx) (le_of_eq ?_)
    rw [hw, smul_inv_smul₀ h3.ne', h1, ENNReal.ofReal_mul (by positivity)]
  · refine iSup₂_le fun y hy ↦ le_iSup₂_of_le ((3 : ℝ) ^ k • y)
      ((h _).2 (by rwa [inv_smul_smul₀ h3.ne'])) (le_of_eq ?_)
    rw [hw, h1, ENNReal.ofReal_mul (by positivity)]

/-! ### The powers of the constants -/

/-- `D^L (808 D)^{-L} ≤ (404 L)⁻¹`. -/
private theorem pow_mul_inv_le {D : ℝ} (hD : 0 < D) {L : ℕ} (hL : 1 ≤ L) :
    D ^ L * (808 * D)⁻¹ ^ L ≤ (404 * L : ℝ)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← mul_pow, mul_inv, mul_comm (808 : ℝ)⁻¹, mul_inv_cancel_left₀ hD.ne', inv_pow]
  refine inv_anti₀ (by positivity) ?_
  have h1 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : (404 : ℝ) ≤ 404 ^ L := le_self_pow₀ (by norm_num) (by omega)
  calc (404 : ℝ) * L ≤ 404 ^ L * 2 ^ L := by gcongr
    _ = 808 ^ L := by rw [← mul_pow]; norm_num

variable [NeZero d]

/-! ### The errors -/

/-- **The tail of the errors at the matching cutoff**, from the moment of order `L`. -/
private theorem exists_error_tail_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 2048 ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ L : ℕ, 1 ≤ L → C * (L * γ) ≤ 1 →
      ∀ s ∈ Set.Icc (1 / 256 : ℝ) 1, ∀ (y : Vec d) (l : ℤ) (B : ℝ), 0 < B →
      M.P.toMeasure.real {ω | ¬homogErrorS s 1 y l (coeffField M.nu l ω).toFun (sigmaBar M l) ≤
        256 * C * B * Real.sqrt (L * γ)} ≤ B⁻¹ ^ L := by
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := Prelim.homogErrorS_tail_and_moment d cstar hc
  refine ⟨C, min γ₀ (1 / 2048), hC, lt_min hγ₀.1 (by norm_num), min_le_right _ _, ?_⟩
  intro M γ hM hR hγ L hL hCL s hs y l B hB
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hγ' : γ ≤ 1 / 2048 := hγ.trans (min_le_right _ _)
  have h1 := (h γ M hM hR (hγ.trans (min_le_left _ _)) l s ⟨by linarith [hs.1], hs.2⟩ 1 (one_mem _) y).2
    L hL1 (by rw [le_inv_comm₀ hL0 (by positivity), ← one_div, le_div_iff₀ hL0]; linarith)
  set E := fun ω ↦ homogErrorS s 1 y l (coeffField M.nu l ω).toFun (sigmaBar M l) with hE
  have hEm : Measurable E := FirstOrder.foMeasurable_homogErrorS M l y l hs0 (Annealed.sigmaBar M l).2
  have hr : 0 < Real.sqrt (L * γ) := Real.sqrt_pos.2 (by positivity)
  set T := 256 * C * B * Real.sqrt (L * γ) with hT
  have hT0 : 0 < T := by positivity
  have h2 : M.P.toMeasure {ω | ¬E ω ≤ T} ≤ ENNReal.ofReal (B⁻¹ ^ L) := by
    have h3 : {ω | ¬E ω ≤ T} ⊆ {ω | ENNReal.ofReal T ^ (L : ℝ) ≤ ENNReal.ofReal (E ω) ^ (L : ℝ)} :=
      fun ω hω ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (not_le.1 hω).le) hL0.le
    have hT' : ENNReal.ofReal T ^ (L : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hT0) ENNReal.ofReal_ne_top).ne'
    refine (measure_mono h3).trans ((meas_ge_le_lintegral_div
      (hEm.ennreal_ofReal.pow_const _).aemeasurable hT'
      (ENNReal.rpow_ne_top_of_nonneg hL0.le ENNReal.ofReal_ne_top)).trans ?_)
    refine (ENNReal.div_le_div_right h1 _).trans ?_
    rw [← ENNReal.div_rpow_of_nonneg _ _ hL0.le, ← ENNReal.ofReal_div_of_pos hT0, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ L)
    have h4 : s⁻¹ ≤ 256 := by
      rw [inv_le_comm₀ hs0 (by norm_num)]
      linarith [hs.1]
    rw [div_le_iff₀ hT0, hT]
    calc C * s⁻¹ * Real.sqrt (L * γ) ≤ C * 256 * Real.sqrt (L * γ) := by gcongr
      _ = B⁻¹ * (256 * C * B * Real.sqrt (L * γ)) := by field_simp
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

/-- **The probability of `A_base` and of `A_unmod(r)`** under the model law. -/
private theorem exists_error_events_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ Cu C₆ γ₀ : ℝ, 1 ≤ Cu ∧ 1 ≤ C₆ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 2048 ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ L : ℕ, 1 ≤ L → C₆ * (L * γ) ≤ 1 → ∀ r : ℤ,
      M.P.toMeasure.real (baseEvent M L (Cu * Real.sqrt (L * γ)) r)ᶜ ≤ (404 * L : ℝ)⁻¹ ∧
      M.P.toMeasure.real (unmodEvent M L (Cu * Real.sqrt (L * γ)) r)ᶜ ≤ (404 * L : ℝ)⁻¹ := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₁, h⟩ := exists_error_tail_le d hc
  let D : ℝ := 3 ^ (6 * d)
  have hd : 0 < d := NeZero.pos d
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hB : 0 < 808 * D := by positivity
  refine ⟨256 * C * (808 * D), C, γ₀, by nlinarith, hC, hγ₀, hγ₁, fun M γ hM hR hγ L hL hCL r ↦ ?_⟩
  have key {ι : Type} (T : Finset ι) (hT : (T.card : ℝ) ≤ D ^ L) (E : ι → Set (ℤ → ShellField d))
      (hE : ∀ i ∈ T, M.P.toMeasure.real (E i) ≤ (808 * D)⁻¹ ^ L) {U : Set (ℤ → ShellField d)}
      (hU : U ⊆ ⋃ i ∈ T, E i) : M.P.toMeasure.real U ≤ (404 * L : ℝ)⁻¹ := by
    refine (measureReal_mono hU (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le T E).trans ?_)
    refine (Finset.sum_le_card_nsmul T _ _ hE).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hT (by positivity)).trans (pow_mul_inv_le (by positivity) hL)
  constructor
  · refine key (Finset.Ico (r - 2 * L) r) ?_ (fun i ↦ {ω | ¬homogErrorS (1 / 128) 1 0 i
      (coeffField M.nu i ω).toFun (sigmaBar M i) ≤ 256 * C * (808 * D) * Real.sqrt (L * γ)})
      (fun i _ ↦ h M γ hM hR hγ L hL hCL _ ⟨by norm_num, by norm_num⟩ 0 i _ hB) fun ω hω ↦ ?_
    · rw [Int.card_Ico, show (r - (r - 2 * L)).toNat = 2 * L by omega]
      have h1 : 2 * L ≤ 4 ^ L := by
        have h2 : L < 2 ^ L := Nat.lt_two_pow_self
        have h3 : 2 ≤ 2 ^ L := le_self_pow₀ (by norm_num) (by omega)
        calc 2 * L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul h3 h2.le
          _ = 4 ^ L := by rw [← mul_pow]; norm_num
      have h4 : (4 : ℝ) ≤ D := by
        calc (4 : ℝ) ≤ 3 ^ 6 := by norm_num
          _ ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 * L : ℕ) : ℝ) ≤ 4 ^ L := by exact_mod_cast h1
        _ ≤ D ^ L := by gcongr
    · simp only [baseEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨i, h1, h2, h3⟩ := hω
      exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_Ico.2 ⟨h1, h2⟩, h3⟩
  · have hfin := finite_cellIndex d (r - 3 * L - 3) r
    refine key hfin.toFinset ?_ (fun z ↦ {ω | ¬tileError M L r z ω ≤ 256 * C * (808 * D) * Real.sqrt (L * γ)})
      (fun i _ ↦ h M γ hM hR hγ L hL hCL _ ⟨by norm_num, by norm_num⟩ _ _ _ hB) fun ω hω ↦ ?_
    · rw [← Set.ncard_eq_toFinset_card _ hfin, TwoLevel.ncard_cellIndex_eq_pow (by omega),
        show (r - (r - 3 * L - 3)).toNat = 3 * L + 3 by omega, ← pow_mul]
      push_cast
      refine pow_le_pow_right₀ (by norm_num) ?_
      nlinarith
    · simp only [unmodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨z, h1, h3⟩ := hω
      exact Set.mem_iUnion₂.2 ⟨z, hfin.mem_toFinset.2 h1.1, h3⟩

variable {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

/-- **The probability of `A_sh(k)`** under the tilted law. -/
private theorem exists_shellEvent_le (d : ℕ) [NeZero d] : ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ M : ABKModel d, PointRangeDependence M → ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d),
      (∀ z ∈ Z, IsTiltMatrix (A z)) → ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Finset ℤ) (L : ℕ), 1 ≤ L →
      ∀ k : ℤ, (stackTilt M β Z A S).real (shellEvent M L (Cs * Real.sqrt L) k)ᶜ ≤ (404 * L : ℝ)⁻¹ := by
  let K : ℝ := 13 * d * Real.log 3 + momentConst + Real.log 808
  have hK : 0 ≤ K := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 808)
    have := momentConst_pos
    positivity
  refine ⟨Real.sqrt (2 * K) + 1, le_add_of_nonneg_left (Real.sqrt_nonneg _),
    fun M hs Z A hA β hβ hβ₁ S L hL k ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set t := (Real.sqrt (2 * K) + 1) * Real.sqrt L with ht
  have ht1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (Real.one_le_sqrt.2 hL1)
  have ht2 : K * L ≤ t ^ 2 / 2 := by
    rw [ht, mul_pow, Real.sq_sqrt (by linarith)]
    have h1 : 2 * K ≤ (Real.sqrt (2 * K) + 1) ^ 2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 2 * K)
      nlinarith [Real.sqrt_nonneg (2 * K)]
    nlinarith
  obtain ⟨z, hz⟩ := exists_countA_cube_cover (0 : Vec d) (3 * L + 10) 0
  have hA' : ∀ z ∈ (if k ∈ S then Z else ∅), IsTiltMatrix (A z) := fun z hz ↦ by
    split_ifs at hz
    · exact hA z hz
    · simp at hz
  have h1 := shellTilt_lt_shellSize_le (M := M) hs hA' hβ hβ₁ z hz ht1
  have h2 : stackTilt M β Z A S (shellEvent M L t k)ᶜ ≤
      (3 ^ (d * (3 * L + 10 - 0 : ℤ).toNat) : ℕ) *
        ENNReal.ofReal (Real.exp momentConst * Real.exp (-(t ^ 2 / 2))) := by
    refine le_trans (le_of_eq ?_) h1
    rw [← map_normalizedCoord_stackTilt hs hA hβ hβ₁ S k, Measure.map_apply (measurable_normalizedCoord M k)
      (measurableSet_lt measurable_const (measurable_shellSize _ _ _))]
    congr 1
    ext ω
    simp only [shellEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, not_le]
    rw [shellSize_eq_normalizedShell, show k + 3 * (L : ℤ) + 10 - k = 3 * L + 10 by ring]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (b := (3 : ℝ) ^ (13 * d * L) *
    (Real.exp momentConst * Real.exp (-(t ^ 2 / 2)))) (h2.trans ?_)).trans ?_
  · rw [ENNReal.ofReal_mul (p := (3 : ℝ) ^ (13 * d * L)) (by positivity)]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [show (3 * (L : ℤ) + 10 - 0).toNat = 3 * L + 10 by omega]
    nlinarith [NeZero.pos d]
  · have h3 : (3 : ℝ) ^ (13 * d * L) = Real.exp (13 * d * Real.log 3 * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      push_cast
      ring_nf
    have h4 := pow_mul_inv_le one_pos hL
    refine le_trans ?_ h4
    rw [h3, ← Real.exp_add, ← Real.exp_add, one_pow, one_mul, mul_one]
    have h5 : ((808 : ℝ)⁻¹) ^ L = Real.exp (-(Real.log 808 * L)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_inv, neg_mul]
    rw [h5]
    refine Real.exp_le_exp.2 ?_
    have h6 : momentConst ≤ momentConst * L := le_mul_of_one_le_right momentConst_pos.le hL1
    have h7 : K * L = 13 * d * Real.log 3 * L + momentConst * L + Real.log 808 * L := by
      simp only [K]; ring
    linarith

/-- **The probability of `A_fl(r)`** under the tilted law. -/
private theorem exists_flucEvent_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ Cf γ₀ : ℝ, 1 ≤ Cf ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Finset ℤ) (F : ℤ → ShellField d),
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S) →
      ∀ J L : ℕ, 2 ≤ J → 1 ≤ L → γ * (3 * L + 10) ≤ 1 → ∀ r : ℤ,
      (stackTilt M β Z A S).real (flucEvent M F J L (Cf * Real.sqrt (J * L * γ)) r)ᶜ ≤
        (404 * L : ℝ)⁻¹ := by
  obtain ⟨C₄, γ₀, hC₄, hγ₀, h⟩ := exists_sum_shellOsc_moment_le d hd hc
  refine ⟨Real.sqrt (2424 * d * C₄) + 1, γ₀, le_add_of_nonneg_left (Real.sqrt_nonneg _), hγ₀,
    fun M γ hM hγ Z A hA β hβ hβ₁ S F hF J L hJ hL hγL r ↦ ?_⟩
  have hprob := isProbabilityMeasure_stackTilt hM.2.2 hA hβ hβ₁ S
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hJ1 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  set Cf := Real.sqrt (2424 * d * C₄) + 1 with hCf
  have hCf1 : 1 ≤ Cf := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hCf2 : 2424 * d * C₄ ≤ Cf ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ 2424 * d * C₄)
    nlinarith [Real.sqrt_nonneg (2424 * d * C₄)]
  set T := Cf * Real.sqrt (J * L * γ) with hT
  have hT0 : 0 < T := mul_pos (by linarith) (Real.sqrt_pos.2 (by positivity))
  have hT2 : T ^ 2 = Cf ^ 2 * (J * L * γ) := by rw [hT, mul_pow, Real.sq_sqrt (by positivity)]
  let I : Finset (Fin d × ℤ) := Finset.univ ×ˢ {r - J, r - J + 2, r}
  let Y (p : Fin d × ℤ) (ω : ℤ → ShellField d) : ℝ := if hp : p.2 ≤ r then
    (sigmaBar M (r - 3 * L - 3))⁻¹ * ‖∑ k ∈ Finset.Ioc (r - 3 * L - 3) r,
      shellOsc hp (Pi.single p.1 1) (subShell (ω k) (F k))‖ else 0
  have hY (p : Fin d × ℤ) (hp : p ∈ I) :
      (stackTilt M β Z A S).real {ω | T ^ 2 ≤ Y p ω ^ 2} ≤ (1212 * d * L : ℝ)⁻¹ := by
    obtain ⟨-, hp⟩ := Finset.mem_product.1 hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hpr : p.2 ≤ r := by omega
    have hpJ : ((r - J : ℤ) : ℝ) ≤ p.2 := by exact_mod_cast (by omega : r - J ≤ p.2)
    obtain ⟨h1, h2⟩ := h M γ hM hγ Z A hA β hβ hβ₁ S F hF (r - 3 * L - 3) p.2 r hpr (by omega)
      (by push_cast; nlinarith) (Pi.single p.1 1) (by simp [Homogenization.Book.Ch02.vecNorm])
    have he : Y p = fun ω ↦ (sigmaBar M (r - 3 * L - 3))⁻¹ * ‖∑ k ∈ Finset.Ioc (r - 3 * L - 3) r,
        shellOsc hpr (Pi.single p.1 1) (subShell (ω k) (F k))‖ := funext fun ω ↦ dite_eq_left hpr
    rw [← he] at h1
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := stackTilt M β Z A S)
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Y p ω)) h1.integrable_sq (T ^ 2)
    have h4 : ∫ ω, Y p ω ^ 2 ∂stackTilt M β Z A S ≤ C₄ * (2 * J) * γ := by
      rw [he]
      refine h2.trans ?_
      push_cast at hpJ
      gcongr
      linarith
    have h5 : 0 < T ^ 2 := by positivity
    rw [← one_div, le_div_iff₀ (by positivity)]
    have h6 : T ^ 2 * (stackTilt M β Z A S).real {ω | T ^ 2 ≤ Y p ω ^ 2} ≤ C₄ * (2 * J) * γ := h3.trans h4
    have h7 : C₄ * (2 * J) * γ * (1212 * d * L) ≤ T ^ 2 := by
      rw [hT2]
      calc C₄ * (2 * J) * γ * (1212 * d * L) = 2424 * d * C₄ * (J * L * γ) := by ring
        _ ≤ _ := by gcongr
    have h8 : 0 ≤ (1212 * d * L : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    calc _ = T ^ 2 * (stackTilt M β Z A S).real {ω | T ^ 2 ≤ Y p ω ^ 2} * (1212 * d * L) := by ring
      _ ≤ C₄ * (2 * J) * γ * (1212 * d * L) := mul_le_mul_of_nonneg_right h6 h8
      _ ≤ T ^ 2 * 1 := by rwa [mul_one]
  have hsub : (flucEvent M F J L T r)ᶜ ⊆ ⋃ p ∈ I, {ω | T ^ 2 ≤ Y p ω ^ 2} := by
    intro ω hω
    rw [Set.mem_compl_iff, mem_flucEvent_iff hJ] at hω
    simp only [not_forall, not_le] at hω
    obtain ⟨a, l, hl, hl', h1⟩ := hω
    refine Set.mem_iUnion₂.2 ⟨(a, l), Finset.mem_product.2 ⟨Finset.mem_univ a, ?_⟩, ?_⟩
    · simpa only [Finset.mem_insert, Finset.mem_singleton] using hl'
    · refine pow_le_pow_left₀ hT0.le ?_ 2
      simp only [Y, dite_eq_left hl]
      exact h1.le
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le I _).trans ?_)
  refine (Finset.sum_le_card_nsmul I _ _ hY).trans ?_
  have hI : (I.card : ℝ) ≤ d * 3 := by
    have h1 : I.card ≤ d * 3 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left d Finset.card_le_three
    exact_mod_cast h1
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hI (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- **The probabilities of Step D5.1.** For large constants `C_u`, `C_s` and `C_fl`, the event of every
vertex fails with probability at most `(404 L)⁻¹` under the tilted law. -/
theorem exists_goodVertex_compl_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ Cu Cs Cf C₆ γ₀ : ℝ, 1 ≤ Cu ∧ 1 ≤ Cs ∧ 1 ≤ Cf ∧ 1 ≤ C₆ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 2048 ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ J L : ℕ, 2 ≤ J → 1 ≤ L → Real.sqrt d ≤ 3 ^ L →
      siteUnion Z ⊆ cube 0 L → γ * (3 * L + 10) ≤ 1 → C₆ * (L * γ) ≤ 1 →
      ∀ (S : Finset ℤ) (q : ℤ), (∀ k ∈ S, q ≤ k) → ∀ F : ℤ → ShellField d,
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S) → ∀ v : Vertex,
      (stackTilt M β Z A S).real (goodVertex M F J L (Cu * Real.sqrt (L * γ)) (Cs * Real.sqrt L)
        (Cf * Real.sqrt (J * L * γ)) q v)ᶜ ≤ (404 * L : ℝ)⁻¹ := by
  obtain ⟨Cu, C₆, γ₁, hCu, hC₆, hγ₁, hγ₁', hu⟩ := exists_error_events_le d hc
  obtain ⟨Cs, hCs, hsh⟩ := exists_shellEvent_le d
  obtain ⟨Cf, γ₂, hCf, hγ₂, hf⟩ := exists_flucEvent_le d hd hc
  refine ⟨Cu, Cs, Cf, C₆, min γ₁ γ₂, hCu, hCs, hCf, hC₆, lt_min hγ₁ hγ₂, (min_le_left _ _).trans hγ₁',
    fun M γ hM hR hγ Z A hA β hβ hβ₁ J L hJ hL hdL hZ hγL hCL S q hS F hF v ↦ ?_⟩
  have h1 := hu M γ hM hR (hγ.trans (min_le_left _ _)) L hL hCL
  have hm := (measurableSet_goodVertex_read M F hJ L (Cu * Real.sqrt (L * γ)) (Cs * Real.sqrt L)
    (Cf * Real.sqrt (J * L * γ)) q v).compl
  cases v with
  | base =>
    rw [measureReal_def, stackTilt_apply_eq_of_far hM hA hβ hβ₁ S (Vertex.measurableSet_read L q .base)
      (fun k x hx y hy ↦ ?_) hm]
    · exact (h1 q).1
    · have := hx.1
      have := hS k hy.1
      omega
  | unmod r =>
    rw [measureReal_def, stackTilt_apply_eq_of_far hM hA hβ hβ₁ S
      (Vertex.measurableSet_read L q (.unmod r)) (Vertex.farSets_unmod_tiltedSet hdL hZ S q r) hm]
    exact (h1 r).2
  | shell k => exact hsh M hM.2.2 Z A hA β hβ hβ₁ S L hL k
  | fluc r => exact hf M γ hM (hγ.trans (min_le_right _ _)) Z A hA β hβ hβ₁ S F hF J L hJ hL hγL r

end QuenchedIntermittency.ShellTiltLaw
