module

public import MatrixChaos.Spectra.EndTilt.Weight
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import MatrixChaos.Spectra.EndTilt.Convergence
import MatrixChaos.Spectra.EndTilt.Increments
import MatrixChaos.Spectra.Variational.Geometry
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Tilts at the end of the spectrum (`12-spectra.tex:173`)

For a tilt `θ` with rate `(k/2)|θ|² ≤ d` the tilts `(1 - ε_i) θ` for `i ≥ m`, and `0` for `i < m`,
with `ε_i = (i + 1)^{-1/4}`, have summable increments, uniformly in `m`. Their random measures
charge each open set with probability tending to one as `m → ∞`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {d : ℕ}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {R : Matrix (Fin d) (Fin d) ℝ} {θ : Fin d → ℝ}

/-- `ε_i = (i + 1)^{-1/4}`. -/
@[expose] noncomputable def endGap (i : ℕ) : ℝ := (Real.sqrt (Real.sqrt (i + 1)))⁻¹

/-- The tilts `0` before the time `m` and `(1 - ε_i) θ` from `m` on. -/
@[expose] noncomputable def endTilt (θ : Fin d → ℝ) (m i : ℕ) : Fin d → ℝ :=
  if i < m then 0 else (1 - endGap i) • θ

private theorem endGap_pos (i : ℕ) : 0 < endGap i := by unfold endGap; positivity

private theorem endGap_le_one (i : ℕ) : endGap i ≤ 1 := by
  have h : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (Real.one_le_sqrt.2 h))

private theorem endGap_anti {i j : ℕ} (h : i ≤ j) : endGap j ≤ endGap i := by
  have h' : (i : ℝ) ≤ j := Nat.cast_le.2 h
  unfold endGap
  gcongr

private theorem endGap_sq_mul (j : ℕ) : endGap j ^ 2 * ((j : ℝ) + 1) = Real.sqrt (j + 1) := by
  have h : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [endGap, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), inv_mul_eq_div, Real.div_sqrt]

theorem endTilt_mem_sumZero {θ : Fin d → ℝ} (hθ : θ ∈ sumZero d) (m i : ℕ) :
    endTilt θ m i ∈ sumZero d := by
  change ∑ a, endTilt θ m i a = 0
  unfold endTilt
  split_ifs
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, show ∑ a, θ a = 0 from hθ, mul_zero]

theorem tendsto_endTilt (θ : Fin d → ℝ) (m : ℕ) : Tendsto (endTilt θ m) atTop (𝓝 θ) := by
  have h : Tendsto endGap atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ?_))
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h' := (h.const_sub 1).smul_const θ
  rw [sub_zero, one_smul] at h'
  refine h'.congr' ((eventually_ge_atTop m).mono fun i hi => ?_)
  rw [endTilt, ite_eq_right (not_lt.2 hi)]

theorem endTilt_dot_self_le (θ : Fin d → ℝ) (m i : ℕ) :
    endTilt θ m i ⬝ᵥ endTilt θ m i ≤ θ ⬝ᵥ θ := by
  have h0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun a _ => mul_self_nonneg (θ a)
  unfold endTilt
  split_ifs
  · simpa using h0
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
    have h1 := endGap_pos i
    have h2 := endGap_le_one i
    exact mul_le_of_le_one_left h0 (by nlinarith)

/-- The cost of the first `j + 1` bands. -/
private theorem tiltCost_endTilt_le (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) {θ : Fin d → ℝ}
    (hI : spectraK d hd v / 2 * (θ ⬝ᵥ θ) ≤ d) (m j : ℕ) :
    tiltCost d hd v (endTilt θ m) (j + 1) ≤ (j + 1) * ((1 - endGap j) * d) := by
  have h0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun a _ => mul_self_nonneg (θ a)
  have hk := spectraK_pos hd hv
  refine (Finset.sum_le_card_nsmul _ _ ((1 - endGap j) * d) fun i hi => ?_).trans_eq (by simp)
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := endGap_anti hij
  have h2 := endGap_le_one j
  have h3 := endGap_le_one i
  have h4 := endGap_pos i
  have h5 := endGap_pos j
  unfold endTilt
  split_ifs
  · simp only [dotProduct_zero, mul_zero]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg d)
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    calc
      _ = (1 - endGap i) * (1 - endGap i) * (spectraK d hd v / 2 * (θ ⬝ᵥ θ)) := by ring
      _ ≤ (1 - endGap j) * d := by
        refine mul_le_mul (by nlinarith) hI (by positivity) (by linarith)

/-- The numerical bound for the increments. -/
private theorem end_increment_bound (hd : 2 ≤ d) {S a : ℝ} (ha : 0 ≤ a) (j : ℕ)
    (hS : S ≤ (j + 1) * ((1 - endGap j) * d)) :
    let q := 1 + endGap j / 4
    (a * Real.exp (-((q - 1) * (d * j - q * S)))) ^ (1 / q) ≤
      (a + 1) * Real.exp d * (24 * 16 ^ 4) / ((j : ℝ) + 1) ^ 2 := by
  intro q
  have h1 := endGap_pos j
  have h2 := endGap_le_one j
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hs := endGap_sq_mul j
  let s := Real.sqrt ((j : ℝ) + 1)
  have hs0 : 0 < s := Real.sqrt_pos.2 hj
  have hq1 : 1 < q := by simp only [q]; linarith
  have hq2 : q ≤ 2 := by simp only [q]; linarith
  have hqS : q * S ≤ (j + 1) * ((1 - 3 / 4 * endGap j) * d) := by
    have h3 : q * (1 - endGap j) ≤ 1 - 3 / 4 * endGap j := by simp only [q]; nlinarith
    calc
      _ ≤ q * ((j + 1) * ((1 - endGap j) * d)) := by gcongr
      _ = (j + 1) * (q * (1 - endGap j) * d) := by ring
      _ ≤ _ := by gcongr
  have hexp : -((q - 1) * (d * j - q * S)) ≤ d - 2 * (s / 16) := by
    have h3 : endGap j / 4 * (3 / 4 * endGap j * (j + 1) * d - d) ≤ (q - 1) * (d * j - q * S) := by
      simp only [show q - 1 = endGap j / 4 by simp only [q]; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : endGap j / 4 * (3 / 4 * endGap j * (j + 1) * d - d) =
        3 / 16 * d * s - endGap j * d / 4 := by
      rw [show s = _ from hs.symm]
      ring
    nlinarith
  have hq0 : 0 < q := by linarith
  have hb : (a * Real.exp (-((q - 1) * (d * j - q * S)))) ^ (1 / q) ≤
      ((a + 1) * Real.exp d * Real.exp (-(2 * (s / 16)))) ^ (1 / q) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (by linarith)
  have hone : 1 ≤ (a + 1) * Real.exp d :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by linarith))
  refine hb.trans ?_
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_div_assoc]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · exact (Real.rpow_le_rpow_of_exponent_le hone ((div_le_one hq0).2 hq1.le)).trans_eq
      (Real.rpow_one _)
  · have h5 : -(2 * (s / 16)) * (1 / q) ≤ -(s / 16) := by
      have h6 : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
      nlinarith
    refine (Real.exp_le_exp.2 h5).trans ?_
    have h7 := Real.pow_div_factorial_le_exp (s / 16) (by positivity) 4
    have h8 : s ^ 4 = ((j : ℝ) + 1) ^ 2 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt hj.le]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) h7
    rw [div_pow, h8, inv_div]
    norm_num [Nat.factorial]
    ring

/-- The increments of the test integrals, uniformly in the starting time `m`. -/
private theorem exists_increment_endTilt_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hθ : θ ∈ sumZero d)
    (hI : spectraK d hd (energyExponent d σS2 β) / 2 * (θ ⬝ᵥ θ) ≤ d)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m j, eLpNorm (fun ω =>
      (∫ x, f x * rootWeight hd hE' (fun _ => hR) (endTilt θ m) (j + 1) ω x) -
        ∫ x, f x * rootWeight hd hE' (fun _ => hR) (endTilt θ m) j ω x) 1 P ≤
          if j < m then 0 else ENNReal.ofReal (D / ((j : ℝ) + 1) ^ 2) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let M := |C| + 1
  have hM : 0 < M := by positivity
  let a := 2 ^ (d + 3) * (volume K).toReal
  let D := (a + 1) * Real.exp d * (24 * 16 ^ 4)
  have ha : 0 ≤ a := by positivity
  refine ⟨M * D, by positivity, fun m j => ?_⟩
  have hc (n : ℕ) (ω : Ω) := continuous_rootWeight hd hE' hR (endTilt θ m) n ω
  have hi (n : ℕ) (ω : Ω) :
      Integrable fun x => f x * rootWeight hd hE' (fun _ => hR) (endTilt θ m) n ω x :=
    (f.continuous.mul (hc n ω)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  split_ifs with hj
  · have h (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
        rootWeight hd hE' (fun _ => hR) (endTilt θ m) (j + 1) ω x =
          rootWeight hd hE' (fun _ => hR) (endTilt θ m) j ω x := by
      rw [rootWeight, variableTilt_succ, show endTilt θ m j = 0 from ite_eq_left hj]
      simp
    simp only [h, sub_self]
    exact (eLpNorm_fun_zero (ε := ℝ)).le
  · have hqpos := endGap_pos j
    have hq1 := endGap_le_one j
    have hinc := eLpNorm_rootWeight_increment_le hd hS hΩ hk₀ hβ hv hE' measurable_const
      (fun _ => hR) (endTilt_mem_sumZero hθ m) hK.measurableSet hK.isBounded
      (f := fun x => M⁻¹ * f x) (f.continuous.measurable.const_mul _) (fun x => by
        have h := hC x
        rw [Real.norm_eq_abs] at h
        rw [abs_mul, abs_inv, abs_of_pos hM, inv_mul_le_iff₀ hM, mul_one]
        exact h.trans ((le_abs_self C).trans (by simp [M]))) j
      (q := 1 + endGap j / 4) (by linarith) (by linarith)
    have hb := hinc.trans (ENNReal.ofReal_le_ofReal
      (end_increment_bound hd ha j (tiltCost_endTilt_le hd hv0 hI m j)))
    have he : (fun ω => (∫ x, f x * rootWeight hd hE' (fun _ => hR) (endTilt θ m) (j + 1) ω x) -
        ∫ x, f x * rootWeight hd hE' (fun _ => hR) (endTilt θ m) j ω x) =
        M • fun ω => ∫ x in K, M⁻¹ * f x * (rootWeight hd hE' (fun _ => hR) (endTilt θ m) (j + 1) ω x -
          rootWeight hd hE' (fun _ => hR) (endTilt θ m) j ω x) := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul, ← integral_sub (hi _ ω) (hi _ ω),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, sub_zero]]
      refine integral_congr_ae (.of_forall fun x => ?_)
      field_simp
    rw [he, eLpNorm_const_smul, mul_div_assoc, ENNReal.ofReal_mul hM.le,
      Real.enorm_eq_ofReal hM.le]
    refine mul_le_mul_right ((eLpNorm_le_eLpNorm_of_exponent_le ?_).trans hb) _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem summable_div_sq (D : ℝ) : Summable fun j : ℕ => D / ((j : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 2 by norm_num))
  simpa only [mul_one_div, Nat.cast_add, Nat.cast_one] using h.mul_left D

/-- **The random measures at the end of the spectrum** (`12-spectra.tex:173`): each restarts at
every integer time, and almost surely every nonempty open set is charged by one of them. -/
theorem exists_endTilt_measures (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hθ : θ ∈ sumZero d)
    (hI : spectraK d hd (energyExponent d σS2 β) / 2 * (θ ⬝ᵥ θ) ≤ d) :
    ∃ σ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ m n, ∃ σn : Ω → Measure (EuclideanSpace ℝ (Fin d)), AEMeasurable σn P ∧
        (∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω)) ∧
        (∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
          MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn ω Q ∂P = P A * volume Q) ∧
        ∀ᵐ ω ∂P, σ m ω = (σn ω).withDensity fun x =>
          ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) (endTilt θ m) n ω x)) ∧
      ∀ᵐ ω ∂P, ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V.Nonempty →
        ∃ m, σ m ω V ≠ 0 := by
  choose D hD hinc using fun f =>
    exists_increment_endTilt_le hd hS hΩ hk₀ hβ hv hE' hR hθ hI (P := P) f
  let b (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (m j : ℕ) : ℝ≥0∞ :=
    if j < m then 0 else ENNReal.ofReal (D f / ((j : ℝ) + 1) ^ 2)
  have hfull (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
      ∑' j : ℕ, ENNReal.ofReal (D f / ((j : ℝ) + 1) ^ 2) ≠ ∞ :=
    (summable_div_sq (D f)).tsum_ofReal_ne_top
  have hb (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (m : ℕ) : ∑' j, b f m j =
      ∑' j, ENNReal.ofReal (D f / (((j + m : ℕ) : ℝ) + 1) ^ 2) := by
    rw [← Summable.sum_add_tsum_nat_add' (f := b f m) (k := m) ENNReal.summable,
      Finset.sum_eq_zero, zero_add]
    · exact tsum_congr fun j => ite_eq_right (by omega)
    · exact fun j hj => ite_eq_left (Finset.mem_range.1 hj)
  have hbt (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : Tendsto (fun m => ∑' j, b f m j) atTop (𝓝 0) := by
    simp only [hb]
    exact ENNReal.tendsto_sum_nat_add _ (hfull f)
  choose σ hσf hσm hσd hσr using fun m => exists_rootMeasure hd hS hΩ hk₀ hβ hv hE' hR
    (endTilt_mem_sumZero hθ m) (P := P) fun f => ne_top_of_le_ne_top (hfull f)
      (ENNReal.tsum_le_tsum fun j => (hinc f m j).trans (by split_ifs <;> simp))
  refine ⟨σ, hσr, ?_⟩
  have key (V : Set (EuclideanSpace ℝ (Fin d))) (hV : IsOpen V) (hne : V.Nonempty) :
      ∀ᵐ ω ∂P, ∃ m, σ m ω V ≠ 0 := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨g, hg1, hgc, hg0, hg⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x)) hV
        (singleton_subset_iff.2 hx)
    let f : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨g, hgc⟩
    have hf0 (y) : 0 ≤ f y := (hg y).1
    let c := ∫ y, f y
    have hc : 0 < c := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      f.hasCompactSupport hf0 (x := x) (by
        rw [show f x = 1 from hg1 rfl]
        exact one_ne_zero)
    have hzero {ω : Ω} {m : ℕ} (h : σ m ω V = 0) : ∫ y, f y ∂σ m ω = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 h] with y hy
      exact image_eq_zero_of_notMem_tsupport fun h' => hy (hg0 h')
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (f := fun m => (ENNReal.ofReal c)⁻¹ * ∑' j, b f m j)
      (x := atTop) ?_ fun m => ?_) zero_le
    · have h := ENNReal.Tendsto.const_mul (hbt f)
        (Or.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
      rwa [mul_zero] at h
    · have hm := (hσd m f).trans (ENNReal.tsum_le_tsum (hinc f m))
      have hsm : AEStronglyMeasurable (fun ω => (∫ y, f y ∂σ m ω) - ∫ y, f y) P := by
        by_contra hn
        rw [eLpNorm_of_not_aestronglyMeasurable hn, top_le_iff] at hm
        exact ne_top_of_le_ne_top (hfull f) (ENNReal.tsum_le_tsum fun j => by
          split_ifs <;> simp) hm
      rw [eLpNorm_one_eq_lintegral_enorm hsm] at hm
      calc
        _ ≤ P {ω | ENNReal.ofReal c ≤ ‖(∫ y, f y ∂σ m ω) - ∫ y, f y‖ₑ} := by
          refine measure_mono fun ω hω => ?_
          simp only [mem_ofPred_eq, not_exists, not_not] at hω
          rw [mem_ofPred_eq, hzero (hω m), zero_sub, enorm_neg, Real.enorm_eq_ofReal hc.le]
        _ ≤ (∫⁻ ω, ‖(∫ y, f y ∂σ m ω) - ∫ y, f y‖ₑ ∂P) / ENNReal.ofReal c :=
          meas_ge_le_lintegral_div hsm.enorm (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
        _ ≤ _ := by
          rw [ENNReal.div_eq_inv_mul]
          exact mul_le_mul_right hm _
  let 𝓑 := TopologicalSpace.countableBasis (EuclideanSpace ℝ (Fin d))
  have h𝓑 : ∀ᵐ ω ∂P, ∀ V ∈ 𝓑, ∃ m, σ m ω V ≠ 0 :=
    (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).2 fun V hV =>
      key V (TopologicalSpace.isOpen_of_mem_countableBasis hV)
        (TopologicalSpace.nonempty_of_mem_countableBasis hV)
  filter_upwards [h𝓑] with ω hω V hV hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨B, hB, _, hBV⟩ :=
    (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open hx hV
  obtain ⟨m, hm⟩ := hω B hB
  exact ⟨m, fun h => hm (measure_mono_null hBV h)⟩

end MatrixChaos.Spectra
