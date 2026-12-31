module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import ScalarMultifractal.Increments.Viscous.Event
import ScalarMultifractal.Increments.Viscous.Translate

/-! # The lower bound in every direction at positive viscosity (Proposition 11.4)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 4: conclusion". The depth of the path is a multiple of
`log (N + 3)`, so that the exceptional event has probability at most a multiple of `(N + 3) ^ (-3)`, and the loss between
the scale of the good cells and the unit scale is a power `C γ A_d(p)` of `N + 3`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- The discarded energy tends to zero with the depth of the path. -/
private theorem tendsto_discarded (C a : ℝ) {Δ : ℕ} (hΔ : 4 ≤ Δ) (hC : 0 ≤ C) (ha : 0 ≤ a) :
    Tendsto (fun j : ℕ ↦ C * ((j : ℝ) + 3) ^ 12 * a * ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(j : ℝ) / 8⌋ : ℝ)) +
      (3 : ℝ) ^ (-((j : ℝ) / (10 * (Δ : ℝ)))))) atTop (𝓝 0) := by
  have hΔ' : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  let r : ℝ := (3 : ℝ) ^ (-(1 / (10 * (Δ : ℝ))))
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 12 (by rwa [abs_of_pos hr0])).comp (tendsto_add_atTop_nat 3)
  have h' := h.const_mul (4 * C * a * (r ^ 3)⁻¹)
  rw [mul_zero] at h'
  refine squeeze_zero (fun j ↦ by positivity) (fun j ↦ ?_) h'
  have hj : (3 : ℝ) ^ (-((j : ℝ) / (10 * (Δ : ℝ)))) = r ^ j := by
    rw [← Real.rpow_natCast r, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hfl : (3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(j : ℝ) / 8⌋ : ℝ)) ≤ 3 * r ^ j := by
    rw [← hj, show (3 : ℝ) * 3 ^ (-((j : ℝ) / (10 * (Δ : ℝ)))) = 3 ^ (1 + -((j : ℝ) / (10 * (Δ : ℝ)))) by
      rw [Real.rpow_add three_pos, Real.rpow_one]]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h₁ := Int.lt_floor_add_one ((j : ℝ) / 8)
    have h₂ : (j : ℝ) / (10 * (Δ : ℝ)) ≤ j / 40 := by gcongr; linarith only [hΔ']
    have h₃ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith only [h₁, h₂, h₃]
  rw [hj]
  calc _ ≤ C * ((j : ℝ) + 3) ^ 12 * a * (3 * r ^ j + r ^ j) := by gcongr
    _ = _ := by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add]
      field_simp
      ring

/-- The depth of the path as a function of `N`, and the first admissible `N`. -/
private theorem exists_start {C a s η : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : 0 < s) (hη : 0 < η) {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (k₀ : ℕ) (R : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ k : ℕ, s * Real.log ((N : ℝ) + 3) ≤ k ∧ (k : ℝ) ≤ s * Real.log ((N : ℝ) + 3) + 1 ∧
      k₀ ≤ k ∧ R + k ≤ N ∧
      C * ((k : ℝ) + 3) ^ 12 * a * ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
        (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η := by
  have hN : Tendsto (fun N : ℕ ↦ (N : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun N : ℕ ↦ ⌈s * Real.log ((N : ℝ) + 3)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((Real.tendsto_log_atTop.comp hN).const_mul_atTop hs)
  have h₁ := hk.eventually (((tendsto_discarded C a hΔ hC ha).eventually_le_const hη).and (eventually_ge_atTop k₀))
  have h₂ : ∀ᶠ N : ℕ in atTop, 2 * (R + 3 + s * Real.log (2 * s)) ≤ N := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max 2 N₀, le_max_left .., fun N hN' ↦ ?_⟩
  obtain ⟨⟨h₃, h₄⟩, h₅⟩ := h N ((le_max_right ..).trans hN')
  have hx : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have hx1 : (1 : ℝ) ≤ (N : ℝ) + 3 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hlog : 0 ≤ s * Real.log ((N : ℝ) + 3) := mul_nonneg hs.le (Real.log_nonneg hx1)
  have hceil := (Nat.ceil_lt_add_one hlog).le
  refine ⟨_, Nat.le_ceil _, hceil, h₄, ?_, h₃⟩
  have h₆ : s * Real.log ((N : ℝ) + 3) ≤ ((N : ℝ) + 3) / 2 - s + s * Real.log (2 * s) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 3) / (2 * s) by positivity)
    rw [Real.log_div hx.ne' (by positivity)] at h
    have h' := mul_le_mul_of_nonneg_left h hs.le
    have h'' : s * (((N : ℝ) + 3) / (2 * s)) = ((N : ℝ) + 3) / 2 := by field_simp
    linarith only [h', h'']
  linarith only [h₅, h₆, hceil, hs]

/-- The loss between the scale of the good cells and the unit scale. -/
private theorem loss_le {γ A t k b s x Cv : ℝ} (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hb : 0 ≤ b) (hs : 0 ≤ s) (hx : 1 ≤ Real.log x)
    (hx0 : 0 < x) (ht : γ * Real.log 3 * t ≤ 1) (hk : k ≤ s * Real.log x + 1) (hC : 4 * (s + 1 + b) ≤ Cv) :
    Real.exp (-(2 * A)) * x ^ (-(Cv * γ * A)) ≤ (3 : ℝ) ^ (-(2 * γ * A * (k + t + b))) := by
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos three_pos, ← Real.exp_add, Real.exp_le_exp]
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h32 : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h₁ : k + b ≤ (s + 1 + b) * Real.log x := by nlinarith only [hk, hx, hb]
  have h₂ : Real.log 3 * (2 * (k + b)) ≤ Cv * Real.log x := by
    have h : 0 ≤ 2 * ((s + 1 + b) * Real.log x) := by positivity
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ zero_le_two) h3.le
    have h₄ := mul_le_mul_of_nonneg_right h32 h
    have h₅ := mul_le_mul_of_nonneg_right hC (zero_le_one.trans hx)
    linarith only [h₃, h₄, h₅]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hγ hA)
  have h₄ := mul_le_mul_of_nonneg_left ht (mul_nonneg zero_le_two hA)
  linarith only [h₃, h₄]

/-- Proposition 11.4 (positive viscosity, `11-increments.tex:80–171`). `γ_dir`, `δ ∈ (0, 1]`, `c_v ∈ (0, 1]`,
`C_v ≥ 1` and `c_♭` are existential constants of the data. For `γ ≤ γ_dir` and `η ∈ (0, 1]` there is `N₀ ≥ 2` (data,
`γ`, `η`) such that for every unit `e`, `e'`, every law, `N ≥ N₀`, `p ∈ [2, p_♭]` and `ν > 0` with `ϱ_{2−N} ≤ 1/h`,
there is an event of probability at least `1 − C_v(N + 3)^{−3}` on which, for all unit `ξ` with `ξ·𝕐^ν_{A_*}ξ ≥ η` and
all unit `v` with `|v − e| ≤ δ`,
`⨍_{Q ∈ 𝒞_{−N}(A_*)} |v·𝔹^ν_Q ξ|^p ≥ c_v^p η^{p/2} e^{−2A_d(p)} (N + 3)^{−C_v γ A_d(p)} 𝓢_p(0; −N)`. -/
theorem viscous_direction_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γdir δ cv Cv cflat : ℝ, 0 < γdir ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < cv ∧ cv ≤ 1 ∧ 1 ≤ Cv ∧ 0 < cflat ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      let h : ℤ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ N0 : ℕ, ∃ _hN0 : 2 ≤ N0,
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ N : ℕ, ∀ hN : N0 ≤ N, ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      molecularRatio M.nu γ cstar (2 - (N : ℤ)) ≤ 1 / (h : ℝ) →
      ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
        ENNReal.ofReal (1 - Cv * ((N : ℝ) + 3) ^ (-3 : ℝ)) ≤ M.P.toMeasure G ∧
        ∀ ω ∈ G, ∀ ξ v : Vec d, Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm v = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M 0 (cube 0 (-2)) ω) ξ) →
          Book.Ch02.vecNorm (v - e) ≤ δ →
          ENNReal.ofReal (cv ^ p * η ^ (p / 2) * Real.exp (-(2 * growthExponent d p)) *
              ((N : ℝ) + 3) ^ (-(Cv * γ * growthExponent d p))) *
              structureFn M e' p 0 (-(N : ℤ)) (by omega) ≤
            ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
              |vecDot v (matVecMul (cellMatrix M.nu_pos (by omega : -(N : ℤ) + 2 ≤ 0) (z := 0)
                (z' := y) (by simp) ω) ξ)| ^ p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ, c, cflat, c₀, C₁, Cα, K₆, Δ, k₀, b, hδ, hδ1, hc, hc1, hcf, hc₀, hC₁, hCα, hK₆, hΔ, γ₀, hγ₀, H⟩ :=
    Viscous.exists_direction_event d hd hcstar hκ
  let s : ℝ := 3 / c₀
  have hs : 0 < s := by positivity
  have hCv : C₁ + 4 * (s + 1 + b) ≥ 1 := by
    have : 0 ≤ 4 * (s + 1 + b) := by positivity
    linarith only [hC₁, this]
  refine ⟨γ₀, δ, c, C₁ + 4 * (s + 1 + b), cflat, hγ₀, hδ, hδ1, hc, hc1, hCv, hcf, ?_⟩
  intro γ hγ hγ' h pflat η hη _
  obtain ⟨hh, H⟩ := H γ hγ hγ'
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  let t : ℤ := ⌊(γ * Real.log 3)⁻¹⌋
  obtain ⟨N₀, hN₀, hstart⟩ := exists_start (C := C₁) (a := (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * 2)) (s := s) (η := η / 5)
    (zero_le_one.trans hC₁) (by positivity) hs (by positivity) hΔ k₀ (K₆ * pflat + 2 * h + 2 + t + b)
  refine ⟨N₀, hN₀, ?_⟩
  intro e e' he he' M hM hR N hN p hp hpf hν
  obtain ⟨k, hk₁, hk₂, hk₀, hkN, hbud⟩ := hstart N hN
  have hx : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  have hdepth : -(N : ℤ) + (max 2 ⌈K₆ * p / h⌉ * h + 2) + (k + t + b) ≤ 0 := by
    have h₁ : ((max 2 ⌈K₆ * p / h⌉ : ℤ) : ℝ) ≤ K₆ * p / h + 2 := by
      have h₀ : 0 ≤ K₆ * p / h := by positivity
      push_cast
      exact max_le (by linarith only [h₀]) (by linarith only [Int.ceil_lt_add_one (K₆ * p / h)])
    have h₂ := mul_le_mul_of_nonneg_right h₁ hh0.le
    rw [add_mul, div_mul_cancel₀ _ hh0.ne'] at h₂
    have h₃ := mul_le_mul_of_nonneg_left hpf hK₆.le
    have h₄ : (-(N : ℝ)) + (((max 2 ⌈K₆ * p / h⌉ : ℤ) : ℝ) * h + 2) + (k + t + b) ≤ 0 := by
      linarith only [h₂, h₃, hkN]
    exact_mod_cast h₄
  obtain ⟨G, hG, HG⟩ := H M hM hR p hp hpf (-(N : ℤ)) (by omega) (by rwa [neg_add_eq_sub]) e e' he he' k
    (by exact_mod_cast hk₀) hdepth
  have hprob : IsProbabilityMeasure M.P.toMeasure := inferInstance
  refine ⟨(toMeasurable M.P.toMeasure Gᶜ)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub (measurableSet_toMeasurable _ _), measure_toMeasurable,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    refine tsub_le_tsub_left (hG.trans (ENNReal.ofReal_le_ofReal ?_)) _
    have h₁ : Real.exp (-(c₀ * (k : ℤ))) ≤ ((N : ℝ) + 3) ^ (-3 : ℝ) := by
      rw [Real.rpow_def_of_pos hx, Real.exp_le_exp, Int.cast_natCast]
      have h₂ := mul_le_mul_of_nonneg_left hk₁ hc₀.le
      have h₃ : c₀ * (s * Real.log ((N : ℝ) + 3)) = 3 * Real.log ((N : ℝ) + 3) := by
        simp only [s]
        field_simp
      linarith only [h₂, h₃]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) h₁ (Real.exp_nonneg _) (by linarith only [hCv])
  intro ω hω ξ v hξ hv hηξ hve
  have hωG : ω ∈ G := by
    by_contra h₀
    exact hω (subset_toMeasurable _ _ h₀)
  have key := HG ω hωG ξ v hξ hv hve η hη (by simpa only [Int.cast_natCast] using hbud) hηξ
  have hzero (n : ℤ) : latticePt n (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePt]
  have hsc : dcScale (-(N : ℤ)) (-2) (0 : Fin d → ℤ) = 0 := by
    have h := latticePt_dcScale (show -(N : ℤ) ≤ -2 by omega) (0 : Fin d → ℤ)
    rw [hzero] at h
    funext i
    have h' := congrFun h i
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h'
    exact_mod_cast (mul_eq_zero.1 h').resolve_left (zpow_ne_zero _ three_ne_zero)
  rw [Viscous.cellAvg_lowCellsOf (by omega) 0 fun z ↦
    |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) ω) ξ)| ^ p, hsc] at key
  simp only [add_zero] at key
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (key.trans_eq ?_)
  · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have ht : γ * Real.log 3 * (t : ℝ) ≤ 1 := by
      have h₁ : (t : ℝ) ≤ (γ * Real.log 3)⁻¹ := Int.floor_le _
      exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    have hx1 : 1 ≤ Real.log ((N : ℝ) + 3) :=
      (Real.le_log_iff_exp_le hx).2 (by linarith only [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) N])
    have h := loss_le (Cv := C₁ + 4 * (s + 1 + b)) hγ.le (show 0 ≤ growthExponent d p by unfold growthExponent; positivity)
      (Nat.cast_nonneg b) hs.le hx1 hx ht hk₂ (by linarith only [hC₁])
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (by positivity)
    push_cast
    rfl
  · refine congrArg (fun F ↦ ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) F)) (funext fun y ↦ ?_)
    have h := cubeMatrix_eq_cellMatrix M.nu_pos (by omega : -(N : ℤ) + 2 ≤ 0) (z := 0) (z' := y) (by simp) ω
    rw [hzero] at h
    rw [h]

end

end ScalarMultifractal
