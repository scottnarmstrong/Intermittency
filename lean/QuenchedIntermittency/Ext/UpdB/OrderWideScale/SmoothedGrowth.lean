module

public import QuenchedIntermittency.Ext.UpdB.Extended.Root
public import QuenchedIntermittency.Ext.UpdB.OrderWideScale.Floor
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import QuenchedIntermittency.Ext.UpdB.OrderTilt.BoundedGap
import QuenchedIntermittency.Ext.UpdB.Strain.Profile

/-!
# The growth of the smoothed roots

`sections/12-order.tex:450`, Step 8.1 (iii): the smoothed roots `F_v(J)` of the inviscid structure functions grow at
most at the rate of the structure functions, with a constant which does not depend on `γ`, `v` or the law.

* `orderF_le_of_growth`: a growth bound of the structure function at a rate `ρ ≤ 1 / 4` passes to `F_v`.
* `orderF_floor`: case (a), with the rate `b(v)` of `order_structureFn_floor`.
* `orderF_le_of_upper_profile`: case (b), with the rate `(1 + ε) Υ(v √γ) / v`.

The weight of `orderF` is `3 ^ (-1 / 2)`, so the rates have to stay below `1 / 2` by a fixed margin; here
they are at most `1 / 4`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The factor lost by the smoothing at the rates at most `1 / 4`. -/
@[expose] noncomputable def orderSmoothingFactor : ℝ := 3 * (1 - (3 : ℝ) ^ (1 / 4 : ℝ) * orderWeight)⁻¹

theorem one_le_orderSmoothingFactor : 1 ≤ orderSmoothingFactor := by
  have h₁ := orderGrowth_mul_weight_lt_one
  have h₂ : 0 < (3 : ℝ) ^ (1 / 4 : ℝ) * orderWeight := mul_pos (by positivity) orderWeight_pos
  have h₃ : 1 ≤ (1 - (3 : ℝ) ^ (1 / 4 : ℝ) * orderWeight)⁻¹ :=
    (one_le_inv₀ (sub_pos.2 h₁)).2 (by linarith only [h₂])
  unfold orderSmoothingFactor
  linarith only [h₃]

/-- If `𝒮⁰_v(N) ≤ K ^ v 3 ^ (ρ v N)` for `N ≥ 2`, with a rate `0 ≤ ρ ≤ 1 / 4`, then `F_v(J) ≤ c K 3 ^ (ρ J)`. -/
theorem orderF_le_of_growth {M : ABKModel d} {e' : Vec d} {v K ρ : ℝ} (hv : 0 < v) (hK : 0 < K)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4)
    (h : ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' v N hN ≤
      ENNReal.ofReal (K ^ v * (3 : ℝ) ^ (ρ * v * (N : ℝ)))) (J : ℕ) :
    orderF M e' v J ≤ orderSmoothingFactor * K * (3 : ℝ) ^ (ρ * J) := by
  have hw := orderWeight_pos
  have hroot (N : ℕ) : orderRoot M e' v N ≤ K * 3 * ((3 : ℝ) ^ ρ) ^ N := by
    have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h (max (N : ℤ) 2) (le_max_right ..))
    rw [ENNReal.toReal_ofReal (by positivity)] at h₁
    have hN : ((max (N : ℤ) 2 : ℤ) : ℝ) ≤ N + 2 := by
      have : max (N : ℤ) 2 ≤ N + 2 := by omega
      exact_mod_cast this
    calc orderRoot M e' v N ≤ (K ^ v * (3 : ℝ) ^ (ρ * v * ((max (N : ℤ) 2 : ℤ) : ℝ))) ^ (1 / v) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg h₁ (by positivity)
      _ = K * (3 : ℝ) ^ (ρ * ((max (N : ℤ) 2 : ℤ) : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK.le,
            ← Real.rpow_mul (by norm_num), mul_one_div_cancel hv.ne', Real.rpow_one]
          congr 2
          field_simp
      _ ≤ K * (3 * (3 : ℝ) ^ (ρ * N)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          rw [← Real.rpow_one_add' (by norm_num) (by positivity)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := mul_le_mul_of_nonneg_left hN hρ₀
          linarith only [this, hρ]
      _ = K * 3 * ((3 : ℝ) ^ ρ) ^ N := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_assoc]
  have hle : (3 : ℝ) ^ ρ * orderWeight ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * orderWeight :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ) hw.le
  have hlt := orderGrowth_mul_weight_lt_one
  refine (orderSmooth_le_pow (fun n ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hw
    (by positivity) (hle.trans_lt hlt) hroot J).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc K * 3 * (1 - (3 : ℝ) ^ ρ * orderWeight)⁻¹
      ≤ K * 3 * (1 - (3 : ℝ) ^ (1 / 4 : ℝ) * orderWeight)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.2 hlt) ?_) (by positivity)
        linarith only [hle]
    _ = orderSmoothingFactor * K := by unfold orderSmoothingFactor; ring

/-- **Step 8.1 (iii), case (a).** The bounds of `order_structureFn_floor` together with
`F_v(J) ≤ C 3 ^ (b(v) J)`, for the same constant `Creg` (that of the Hölder bound of *Lagrangian intermittency*,
`lifloor_holder`), at the orders `2 ≤ v ≤ 2 (1 + τ) Λ γ ^ (-1/2)`. The constant `C` depends on `d`, `cstar`, `τ` and
`Λ` only. -/
theorem orderF_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ τ : ℝ, 0 < τ → ∀ Λ : ℝ, 0 < Λ →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ v ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))),
        0 < orderFloorRate Creg τ γ v ∧ orderFloorRate Creg τ γ v ≤ 1 / 4 ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, vecNorm e' = 1 →
          (∀ (m n : ℤ) (hl : n + 2 ≤ m), structureFn M e' v m n hl ≤
            ENNReal.ofReal (C ^ v * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * v * ((m : ℝ) - n)))) ∧
          (∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' v N hN ≤
            ENNReal.ofReal (C ^ v * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * v * (N : ℝ)))) ∧
          ∀ J : ℕ, orderF M e' v J ≤ C * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * J) := by
  obtain ⟨Creg, hCreg, H⟩ := order_structureFn_floor d hd cstar hcstar
  refine ⟨Creg, hCreg, fun τ hτ Λ hΛ ↦ ?_⟩
  obtain ⟨C, hC, γ₁, hγ₁, H⟩ := H τ hτ Λ hΛ
  obtain ⟨γ₂, hγ₂, HS⟩ := orderFloorRate_le_of_small hCreg hτ
    (show 0 ≤ 2 * (1 + τ) * Λ by positivity) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hs := one_le_orderSmoothingFactor
  have hCs : C ≤ orderSmoothingFactor * C := le_mul_of_one_le_left hC₀.le hs
  refine ⟨orderSmoothingFactor * C, hC.trans hCs, min γ₁ γ₂, by positivity, fun γ hγ hle v hv ↦ ?_⟩
  have hv₀ : 0 < v := by linarith only [hv.1]
  obtain ⟨hb₀, hb⟩ := HS γ hγ (hle.trans (min_le_right ..)) v hv₀.le hv.2
  refine ⟨hb₀, hb, fun M hM hrot e' he ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := H γ hγ (hle.trans (min_le_left ..)) v hv M hM hrot e' he
  have hpow : C ^ v ≤ (orderSmoothingFactor * C) ^ v := Real.rpow_le_rpow hC₀.le hCs hv₀.le
  exact ⟨fun m n hl ↦ (h₁ m n hl).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpow (by positivity))),
    fun N hN ↦ (h₂ N hN).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpow (by positivity))),
    orderF_le_of_growth hv₀ hC₀ hb₀.le hb h₂⟩

/-- The profile `Υ` is nondecreasing on `[0, ∞)`, being even and convex. -/
theorem strainProfile_mono [NeZero d] {cstar : ℝ} {ρ : ProbabilityMeasure (ShellField d)}
    (hρ : IsModelZeroShellLaw cstar ρ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    strainProfile cstar ρ hρ x ≤ strainProfile cstar ρ hρ y := by
  obtain ⟨-, -, heven, -, hconv, -⟩ := strainProfile_analytic_properties cstar ρ hρ
  have h := hconv.convexOn.le_max_of_mem_Icc (Set.mem_univ (-y)) (Set.mem_univ y)
    (show x ∈ Set.Icc (-y) y from ⟨by linarith only [hx, hxy], hxy⟩)
  rwa [heven, max_self] at h

/-- On a compact interval of positive orders the rate `(1 + ε) Υ(t) / p`, `p = t γ ^ (-1/2)`, is
nonnegative, and at most a given `c > 0` for small `γ`, uniformly in the law. -/
theorem order_profileRate_le_of_small (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    {ε Λ₀ Λ₁ c : ℝ} (hε : 0 ≤ ε) (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hc : 0 < c) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ),
      ∀ t ∈ Set.Icc Λ₀ Λ₁, 0 ≤ strainProfile cstar ρ hρ t ∧
        (1 + ε) * strainProfile cstar ρ hρ t ≤ c * (Λ₀ * γ ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, hC, H⟩ := OrderTilt.exists_profile_constants d cstar hcstar
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hΛ₁ : 0 < Λ₁ := hΛ₀.trans_le hΛ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 + ε) * (C * Λ₁ ^ 2 / Real.log 3) := ⟨_, rfl⟩
  have hB₀ : 0 < B := by rw [hB]; positivity
  have hx : 0 < B / (c * Λ₀) := by positivity
  refine ⟨(B / (c * Λ₀)) ^ (-2 : ℝ), by positivity, fun γ hγ hle ρ hρ t ht ↦ ?_⟩
  obtain ⟨hl₀, hl, -, -, -, -, hup⟩ := H ρ hρ Λ₀ Λ₁ hΛ₀ t ht
  refine ⟨(pos_of_mul_pos_right (hl₀.trans_le hl) hlog.le).le, ?_⟩
  have hγ' : B / (c * Λ₀) ≤ γ ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hγ hle (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul hx.le, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one] at h
  calc (1 + ε) * strainProfile cstar ρ hρ t ≤ B := by
        rw [hB]
        exact mul_le_mul_of_nonneg_left hup (by linarith only [hε])
    _ = c * Λ₀ * (B / (c * Λ₀)) := by field_simp
    _ ≤ c * Λ₀ * γ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hγ' (by positivity)
    _ = _ := by ring

/-- **Step 8.1 (iii), case (b).** The upper profile of Step 5 at one order `p = t γ ^ (-1/2)`,
`t ∈ [Λ₀, Λ₁]`, with a constant `Cp`, gives `F_p(J) ≤ C 3 ^ ((1 + ε) Υ(t) J / p)`. The hypothesis is
the conclusion of Step 5 at this order; `C` depends on `Cp` only, and the threshold for `γ` on the
data, `ε`, `Λ₀` and `Λ₁`. -/
theorem orderF_le_of_upper_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε → ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ ≤ Λ₁ → ∀ Cp : ℝ, 1 ≤ Cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      ∀ t ∈ Set.Icc Λ₀ Λ₁,
        let p : ℝ := t * γ ^ (-(1 / 2 : ℝ))
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        let Υ : ℝ := strainProfile cstar ρ hρ t
        ∀ e' : Vec d, vecNorm e' = 1 →
          ((∀ (m n : ℤ) (hmn : n + 2 ≤ m), structureFn M e' p m n hmn ≤
              ENNReal.ofReal (Cp ^ p * (3 : ℝ) ^ ((1 + ε) * Υ * ((m : ℝ) - n)))) ∧
            ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' p N hN ≤
              ENNReal.ofReal (Cp ^ p * (3 : ℝ) ^ ((1 + ε) * Υ * N))) →
          ∀ J : ℕ, orderF M e' p J ≤ C * (3 : ℝ) ^ ((1 + ε) * Υ / p * J) := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε Λ₀ Λ₁ hΛ₀ hΛ Cp hCp
  obtain ⟨γA, hγA, H⟩ := order_profileRate_le_of_small d cstar hcstar.1 hε.le hΛ₀ hΛ
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨orderSmoothingFactor * Cp, one_le_mul_of_one_le_of_one_le one_le_orderSmoothingFactor hCp,
    γA, hγA, ?_⟩
  intro γ hγ hle M hM hRot t ht p ρ hρ Υ e' _ h J
  obtain ⟨h₀, h₁⟩ := H γ hγ hle ρ hρ t ht
  have hg : 0 < γ ^ (-(1 / 2 : ℝ)) := by positivity
  have hp : 0 < p := mul_pos (hΛ₀.trans_le ht.1) hg
  have hΛp : Λ₀ * γ ^ (-(1 / 2 : ℝ)) ≤ p := mul_le_mul_of_nonneg_right ht.1 hg.le
  refine orderF_le_of_growth hp (zero_lt_one.trans_le hCp)
    (div_nonneg (mul_nonneg (by linarith only [hε]) h₀) hp.le) ((div_le_iff₀ hp).2 ?_) (fun N hN ↦ ?_) J
  · exact h₁.trans (mul_le_mul_of_nonneg_left hΛp (by norm_num))
  · rw [div_mul_cancel₀ _ hp.ne']
    exact h.2 N hN

end QuenchedIntermittency
