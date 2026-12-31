module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.tau_properties
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Frozen.inviscidStructureFn_eq
import IntermittentField.Frozen.log_structureFn_sub_height_le
import IntermittentField.Frozen.structureFn_eq_structureFunction
import IntermittentField.Inviscid.Limit.Dict

/-!
# Theorem 3.4(a), (e.B.moments) (08:31-33)

At each `ν > 0` with `ϱ_2 ≤ 1`, Proposition 4.1(2) (`log_structureFn_sub_height_le`, with `R = ϱ_2`) and the smallest-scale
bound of AZ Proposition 3.8(c) (`inner_smallest_scale`) bound `|log 𝒮^ν_p(N; 0) - A_d(p) Λ_ν|` where
`Λ_ν = τ_2(N - 2)` is the height; as `ν ↓ 0`, `Λ_ν → γ (N - 2) log 3` (`tau_properties`), `ϱ_2 → 0` and
`𝒮^ν_p(N; 0) → 𝒮⁰_p(N)` (`exconv_limit`).
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(a), (e.B.moments): `|log 𝒮⁰_p(N) − γ A_d(p)(N − 2) log 3| ≤ C p √γ +
(C/h) γ A_d(p)(N − 2)` for `p ∈ [2, p_*]`, `N ≥ 2` (with `0 < 𝒮⁰_p(N) < ∞`). -/
theorem exconv_log_inviscidStructureFn_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (N : ℤ) (hN : 2 ≤ N),
        0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
        |Real.log (inviscidStructureFn M e' p N hN).toReal -
            γ * growthExponent d p * (N - 2) * Real.log 3| ≤
          C * p * Real.sqrt γ + C / blockLength κ γ * γ * growthExponent d p * (N - 2) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, γhat, C1, Hstar, hc0, hc1, hγhat, hγhat1, hC1, hH1, H1⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨-, γ₀, C0, hγ₀, hγ₀1, hC0, H2⟩ := inner_smallest_scale d hd cstar hcstar
  obtain ⟨γL, hγL, HL⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γE, hγE, HE⟩ := inviscidStructureFn_eq d hd cstar hcstar
  have hcrg : 0 < min c 1 := lt_min hc0 one_pos
  obtain ⟨γT, hγT, hγT1, HT⟩ := exconv_blockLength_threshold hκ.1 (max (2 * Hstar) 1)
    (c := (min c 1 / 4) ^ 2) (by positivity)
  refine ⟨min (min (min γhat γ₀) (min γL γE)) γT, min c 1, 2 * (C1 + C0),
    lt_min (lt_min (lt_min hγhat hγ₀) (lt_min hγL hγE)) hγT, hcrg, by positivity, fun γ hγ hle ↦ ?_⟩
  have hγ1 : γ ≤ γhat := hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγ2 : γ ≤ γ₀ := hle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγ3 : γ ≤ γL := hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ4 : γ ≤ γE := hle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hh2, hγh⟩ := HT γ hγ (hle.trans (min_le_right _ _))
  have hh1 : 1 ≤ (blockLength κ γ : ℝ) := (le_max_right _ _).trans hh2
  have hHh : 2 * Hstar ≤ (blockLength κ γ : ℝ) := (le_max_left _ _).trans hh2
  have hh0 : 0 < (blockLength κ γ : ℝ) := by linarith
  have hγh0 : 0 < γ * (blockLength κ γ : ℝ) := by positivity
  have hrpow : (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (γ * blockLength κ γ))⁻¹ := by
    rw [Real.rpow_neg hγh0.le, ← Real.sqrt_eq_rpow]
  refine ⟨?_, fun M hM hrot e' he p hp hpc N hN ↦ ?_⟩
  · have hs : Real.sqrt (γ * blockLength κ γ) ≤ min c 1 / 4 := by
      rw [show min c 1 / 4 = Real.sqrt ((min c 1 / 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hγh
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hγh0)]
    linarith
  have hpc1 : p ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hγh0.le _))
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := by
    refine hpc.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hγh0.le _)).trans ?_)
    rw [one_mul]
    exact Real.rpow_le_rpow_of_nonpos hγ (by nlinarith) (by norm_num)
  have hγ256 : γ ≤ 1 / 256 := hγ1.trans hγhat1
  have hN' : (0 : ℤ) + 2 ≤ N := by omega
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  -- the model at viscosity `ν`
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  have := ivlim_neBot
  set g : ℕ := (N - 2).toNat with hgd
  have hg : (g : ℝ) = N - 2 := by
    have : ((g : ℤ)) = N - 2 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  set ϱ : {v : ℝ // 0 < v} → ℝ := fun ν ↦ molecularRatio ν.1 γ cstar (0 + 2) with hϱd
  have hϱ0 : ∀ ν, 0 ≤ ϱ ν := fun ν ↦ by
    have := hcstar.1
    simp only [hϱd, molecularRatio]
    positivity
  have hϱ : Tendsto ϱ F (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ molecularRatio x γ cstar (0 + 2) := by
      unfold molecularRatio; fun_prop
    have h0 : molecularRatio 0 γ cstar (0 + 2) = 0 := by simp [molecularRatio]
    have hval : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) F (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have := (hc.tendsto 0).comp hval
    rwa [h0] at this
  set Λ : {v : ℝ // 0 < v} → ℝ := fun ν ↦ height ν.1 γ cstar N 0 with hΛd
  set L₀ : ℝ := Real.log 3 * γ * g with hL₀
  have hΛ : Tendsto Λ F (𝓝 L₀) := by
    have hb : ∀ ν : {v : ℝ // 0 < v}, L₀ - ϱ ν * L₀ ≤ Λ ν ∧ Λ ν ≤ L₀ := fun ν ↦ by
      obtain ⟨-, -, h3, -⟩ := tau_properties cstar hcstar γ ⟨hγ, hγ256⟩ ν.1 ν.2
      have h4 := h3 (0 + 2) g
      have h5 : Λ ν = tau ν.1 γ cstar (0 + 2) g := by simp [hΛd, height, hgd]
      have h6 := h4.2.trans (min_le_left _ _)
      rw [h5]
      exact ⟨by linarith [mul_comm (ϱ ν) L₀], by linarith [h4.1]⟩
    have := (tendsto_const_nhds (x := L₀)).sub (hϱ.mul_const L₀)
    rw [zero_mul, sub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le this tendsto_const_nhds (fun ν ↦ (hb ν).1)
      (fun ν ↦ (hb ν).2)
  set x : {v : ℝ // 0 < v} → ℝ := fun ν ↦
    (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p N 0 hN').toReal with hxd
  have hx : Tendsto x F (𝓝 (inviscidStructureFn M e' p N hN).toReal) := by
    have hcongr : ∀ (a b : ℤ) (h : a = b) (ha : 2 ≤ a) (hb : 2 ≤ b),
        inviscidStructureFn M e' p a ha = inviscidStructureFn M e' p b hb := by
      rintro a b rfl _ _
      rfl
    have h1 := HL γ hγ hγ3 M hM hrot e' he p hp N 0 hN'
    have h2 := (HE γ hγ hγ4 M hM hrot e' he p hp N 0 hN').2
    rw [hcongr (N - 0) N (sub_zero N) _ hN] at h1 h2
    exact (ENNReal.tendsto_toReal h2.ne).comp h1
  set K₁ : ℝ := (C1 + C0) * p * Real.sqrt γ with hK₁
  set K₂ : ℝ := C1 * growthExponent d p / (blockLength κ γ : ℝ) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hev : ∀ᶠ ν in F, 0 < x ν ∧ |Real.log (x ν) - growthExponent d p * Λ ν| ≤
      K₁ + K₂ * (Λ ν + 1 / 2 * Real.log (1 + ϱ ν)) := by
    filter_upwards [hϱ.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))] with ν hν1
    have hMν : IsShellModel { M with nu := ν.1, nu_pos := ν.2 } γ cstar := hM
    have hrotν : IsRotationInvariant { M with nu := ν.1, nu_pos := ν.2 } := hrot
    have hH : Hstar * (1 + ϱ ν) ≤ (blockLength κ γ : ℝ) := by nlinarith
    obtain ⟨hpos, hfin, hlog, -⟩ := H1 (ϱ ν) (hϱ0 ν) γ hγ hγ1 hH { M with nu := ν.1, nu_pos := ν.2 }
      hMν hrotν 0 le_rfl p hp hpc1 e' he N hN'
    obtain ⟨-, H2'⟩ := H2 γ hγ hγ2 { M with nu := ν.1, nu_pos := ν.2 } hMν hrotν
    obtain ⟨hpos2, hfin2, hlog2⟩ := (H2' 0 e' e' he he).2 p hp hpγ
    have hbr := structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ256⟩
      { M with nu := ν.1, nu_pos := ν.2 } hMν hrotν 0 e' e' he he p hp (0 + 2) le_rfl
    rw [← hbr] at hlog2 hpos2 hfin2
    have hy : 0 < (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p (0 + 2) 0 le_rfl).toReal :=
      ENNReal.toReal_pos hpos2.ne' hfin2.ne
    have hx0 : 0 < x ν := ENNReal.toReal_pos hpos.ne' hfin.ne
    refine ⟨hx0, ?_⟩
    rw [Real.log_div hx0.ne' hy.ne'] at hlog
    set y := (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p (0 + 2) 0 le_rfl).toReal with hyd
    have hlog' : |Real.log (x ν) - Real.log y - growthExponent d p * Λ ν| ≤ C1 * p * Real.sqrt γ +
        K₂ * min ((1 + ϱ ν) * Λ ν) (Λ ν + 1 / 2 * Real.log (1 + ϱ ν)) := hlog
    have hmin := hlog'.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hK₂0) _)
    calc |Real.log (x ν) - growthExponent d p * Λ ν|
        = |(Real.log (x ν) - Real.log y - growthExponent d p * Λ ν) + Real.log y| := by ring_nf
      _ ≤ |Real.log (x ν) - Real.log y - growthExponent d p * Λ ν| + |Real.log y| := abs_add_le _ _
      _ ≤ _ := by
        have h8 : |Real.log y| ≤ C0 * p * Real.sqrt γ := hlog2
        rw [hK₁]
        nlinarith [hmin, h8]
  have hE : Tendsto (fun ν ↦ K₁ + K₂ * (Λ ν + 1 / 2 * Real.log (1 + ϱ ν))) F
      (𝓝 (K₁ + K₂ * (L₀ + 1 / 2 * Real.log (1 + 0)))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (hΛ.add (tendsto_const_nhds.mul ?_)))
    exact ((Real.continuousAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).tendsto.comp
      (tendsto_const_nhds.add hϱ))
  obtain ⟨hx0, hbd⟩ := exconv_abs_log_le_of_tendsto hx (hΛ.const_mul (growthExponent d p)) hE hev
  have hpos := ENNReal.toReal_pos_iff.1 hx0
  refine ⟨hpos.1, hpos.2, ?_⟩
  rw [add_zero, Real.log_one, mul_zero, add_zero] at hbd
  have hN0 : (0 : ℝ) ≤ N - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  set T : ℝ := growthExponent d p * γ * (N - 2) / (blockLength κ γ : ℝ) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have e1 : growthExponent d p * L₀ = γ * growthExponent d p * (N - 2) * Real.log 3 := by
    rw [hL₀, hg]; ring
  have e2 : K₂ * L₀ = C1 * Real.log 3 * T := by rw [hK₂, hL₀, hg, hT]; ring
  have e3 : 2 * (C1 + C0) / (blockLength κ γ : ℝ) * γ * growthExponent d p * (N - 2) =
      2 * (C1 + C0) * T := by rw [hT]; ring
  rw [e1, hK₁, e2] at hbd
  rw [e3]
  have hp0 : 0 ≤ p * Real.sqrt γ := by positivity
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ C1 by linarith))
    hT0, mul_nonneg (show (0 : ℝ) ≤ C0 by linarith) hT0, mul_nonneg (show (0 : ℝ) ≤ C1 + C0 by linarith) hp0]

end

end IntermittentField
