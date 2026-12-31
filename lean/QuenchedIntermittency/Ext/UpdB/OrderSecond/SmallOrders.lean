module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import AnomalousScaling.Ext.Roots.Radius
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Ext.Scale.FaceGe
import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
import QuenchedIntermittency.Ext.UpdB.OrderSecond.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderSecond.GrowthMoment
import QuenchedIntermittency.Ext.UpdB.OrderSecond.LevelBounds
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.SmoothedGrowth

/-!
# The second moment of the spatial average at small orders

`sections/12-order.tex`, Step 8.2, (e.ord7.second): in case (a), `Λ < Λ_low`, the second moment of the spatial
average at `ν = 0` is at most `C ^ p` times the square of the structure function, for all
`2 ≤ p ≤ Λ γ ^ (-1/2)`. The class sum converges since
`θ_a = d - (1 + τ) ² max (2 Creg Λ) (2 Creg (log 3) Λ ²) > 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The gap `θ_a > 0` of the class sum. -/
private theorem exists_gap {D m : ℝ} (hm : 0 < m) (hmD : m < D) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ θ : ℝ, 0 < θ ∧ (1 + τ) ^ 2 * m ≤ D - θ := by
  have hD : 0 < D - m := sub_pos.2 hmD
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min 1 ((D - m) / (4 * m)) := ⟨_, rfl⟩
  have hτ₀ : 0 < τ := by rw [hτ]; positivity
  have h₁ : τ ≤ 1 := hτ ▸ min_le_left ..
  have h₂ : τ * (4 * m) ≤ D - m := by
    rw [← le_div_iff₀ (by positivity), hτ]
    exact min_le_right ..
  have h₃ : τ ^ 2 * m ≤ τ * m :=
    mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_of_le_one_left hτ₀.le h₁) hm.le
  exact ⟨τ, hτ₀, (D - m) / 4, by positivity, by linarith only [h₂, h₃]⟩

/-- The rates of the floor: `2 p b(q) ≤ (1 + τ) ² max (2 Creg Λ) (2 Creg (log 3) Λ ²)` for
`0 ≤ q ≤ 2 (1 + τ) p` and `p ≤ Λ γ ^ (-1/2)`. -/
private theorem floorRate_mul_le {Creg τ γ Λ p q : ℝ} (hC : 0 < Creg) (hτ : 0 < τ) (hγ : 0 < γ) (hΛ : 0 < Λ)
    (hp : 0 ≤ p) (hpΛ : p ≤ Λ * γ ^ (-(1 / 2 : ℝ))) (hq : q ≤ 2 * (1 + τ) * p) :
    orderFloorRate Creg τ γ q * (2 * p) ≤
      (1 + τ) ^ 2 * max (2 * Creg * Λ) (2 * Creg * Real.log 3 * Λ ^ 2) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max (2 * Creg * Λ) (2 * Creg * Real.log 3 * Λ ^ 2) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_max_of_lt_left (by positivity)
  have hpg : p * Real.sqrt γ ≤ Λ := by
    have h := mul_le_mul_of_nonneg_right hpΛ (Real.sqrt_nonneg γ)
    rwa [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero, mul_one,
      ← Real.sqrt_eq_rpow] at h
  have hpg₂ : p ^ 2 * γ ≤ Λ ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hp (Real.sqrt_nonneg γ)) hpg 2
    rwa [mul_pow, Real.sq_sqrt hγ.le] at h
  have h₁ : Creg * Real.sqrt γ * (2 * p) ≤ (1 + τ) * m := by
    calc Creg * Real.sqrt γ * (2 * p) = 2 * Creg * (p * Real.sqrt γ) := by ring
      _ ≤ 2 * Creg * Λ := mul_le_mul_of_nonneg_left hpg (by positivity)
      _ ≤ m := hm ▸ le_max_left ..
      _ ≤ _ := le_mul_of_one_le_left hm₀.le (by linarith only [hτ])
  have h₂ : Creg * Real.log 3 * γ * q / 2 * (2 * p) ≤ (1 + τ) * m := by
    calc Creg * Real.log 3 * γ * q / 2 * (2 * p) = Creg * Real.log 3 * γ * p * q := by ring
      _ ≤ Creg * Real.log 3 * γ * p * (2 * (1 + τ) * p) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (1 + τ) * (2 * Creg * Real.log 3 * (p ^ 2 * γ)) := by ring
      _ ≤ (1 + τ) * (2 * Creg * Real.log 3 * Λ ^ 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm ▸ le_max_right ..) (by positivity)
  rw [← hm, orderFloorRate, mul_assoc, max_mul_of_nonneg _ _ (by positivity)]
  calc _ ≤ (1 + τ) * ((1 + τ) * m) := mul_le_mul_of_nonneg_left (max_le h₁ h₂) (by positivity)
    _ = _ := by ring

/-- **(e.ord7.second), case (a).** The constant `Creg` depends on `d` and `cstar`. For
`0 < Λ < min (d / (2 Creg)) (√(d / (2 Creg log 3)))` there are `C` and a threshold for `γ`, which depend
on `d`, `cstar` and `Λ`, such that for all orders `2 ≤ p ≤ Λ γ ^ (-1/2)`, all depths `N ≥ 2` and all unit
vectors `e`, `ξ`, `E[X⁰_N(p; ξ) ^ 2] ≤ C ^ p 𝒮⁰_p(N) ^ 2`. -/
theorem inviscidSpatialAvg_sq_le_of_small_order (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ Λ : ℝ, 0 < Λ →
      Λ < min (d / (2 * Creg)) (Real.sqrt (d / (2 * Creg * Real.log 3))) →
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∀ e ξ : Vec d, vecNorm e = 1 → vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ∫⁻ ω, ENNReal.ofReal (inviscidSpatialAvg p 0 (-N) (by omega) ξ ω) ^ 2 ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p) * inviscidStructureFn M e p N hN ^ 2 := by
  obtain ⟨Creg, hCreg, HF⟩ := orderF_floor d hd cstar hcstar
  refine ⟨Creg, hCreg, fun Λ hΛ hΛlow ↦ ?_⟩
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max (2 * Creg * Λ) (2 * Creg * Real.log 3 * Λ ^ 2) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_max_of_lt_left (by positivity)
  have hmd : m < d := by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hΛlow
    rw [lt_div_iff₀ (by positivity)] at h₁
    rw [Real.lt_sqrt hΛ.le, lt_div_iff₀ (by positivity)] at h₂
    rw [hm]
    exact max_lt (by linarith only [h₁]) (by linarith only [h₂])
  obtain ⟨τ, hτ, θ, hθ, hgap⟩ := exists_gap hm₀ hmd
  obtain ⟨R, hR, hr₀, hr₁, hRτ⟩ := order_exists_holder_index hτ
  obtain ⟨jd, -, hjd'⟩ := exmax_exists_jd d
  have hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 := by
    have h₁ : 0 ≤ rhoC d := by
      rw [rhoC_eq]
      positivity
    have h₂ := Real.sqrt_nonneg (d : ℝ)
    linarith only [hjd', h₁, h₂, mul_nonneg h₁ h₂]
  obtain ⟨CF, hCF, γ₁, hγ₁, HF⟩ := HF τ hτ Λ hΛ
  obtain ⟨CW, hCW, γ₂, hγ₂, HW⟩ := order_secondMoment_of_growth d hd cstar hcstar hjd hR Λ
    (show 0 < 2 * (1 + τ) * Λ by positivity)
  obtain ⟨P, hP, HW⟩ := HW θ hθ
  obtain ⟨CS, hCS, γ₄, hγ₄, HS⟩ := order_spatialAvg_sq_le_of_depth_le d hd cstar hcstar (4 * ((jd + 10 : ℕ) : ℤ))
  obtain ⟨γ₅, hγ₅, HM⟩ := order_mean_cellMoment d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, HA⟩ := order_aemeasurable_cellMoment d hd cstar hcstar
  obtain ⟨γ₇, hγ₇, Hmono⟩ := order_exexistSeq_monotone d hd cstar hcstar
  obtain ⟨γ₈, hγ₈, HL⟩ := scale_face d hd cstar hcstar
  have hCF₀ : 0 < CF := zero_lt_one.trans_le hCF
  have hCW₀ : 0 < CW := zero_lt_one.trans_le hCW
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  refine ⟨CS + (P * (CW * (CW * CF) ^ 2) + P * (d * CF ^ 2 * (4 / 3) ^ 2)),
    hCS.trans (le_add_of_nonneg_right (by positivity)),
    min (min γ₁ γ₂) (min γ₄ (min (min γ₅ γ₆) (min γ₇ γ₈))), by positivity, ?_⟩
  intro γ hγ hle M hM hrot p hp e ξ he hξ N hN
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₄, ⟨hle₅, hle₆⟩, hle₇, hle₈⟩ := hle
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  rcases lt_or_ge N (4 * ((jd + 10 : ℕ) : ℤ)) with hNL | hNL
  · refine (HS γ hγ hle₄ M hM hrot e ξ he hξ p hp₁ N hN hNL.le).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity)) hp₀.le)) le_rfl)
  have inst (n l : ℤ) : Fintype (cellIndex d n l) := (finite_cellIndex d n l).fintype
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = inviscidStructureFn M e p N hN := ⟨_, rfl⟩
  obtain ⟨r₀, hr⟩ : ∃ r₀ : ℝ, r₀ = 1 - 2 / (R : ℝ) := ⟨_, rfl⟩
  rw [← hr] at hr₀ hr₁ hRτ
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 2 * p / r₀ := ⟨_, rfl⟩
  have hvr : v * r₀ = 2 * p := by rw [hv, div_mul_cancel₀ _ hr₀.ne']
  have hvp : v ≤ 2 * (1 + τ) * p := by
    have h := mul_le_mul_of_nonneg_left hRτ (show 0 ≤ 2 * p by positivity)
    rw [hv, div_eq_mul_one_div]
    linarith only [h]
  have h2pv : 2 * p ≤ v := hv ▸ le_div_self (by positivity) hr₀ hr₁
  have hτp : 2 * (1 + τ) * p ≤ 2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ)) := by
    rw [mul_assoc _ Λ]
    exact mul_le_mul_of_nonneg_left hp.2 (by positivity)
  have hvI : v ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))) :=
    ⟨by linarith only [h2pv, hp₁], hvp.trans hτp⟩
  have h2pI : 2 * p ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))) :=
    ⟨by linarith only [hp₁], (h2pv.trans hvp).trans hτp⟩
  have hbv : orderFloorRate Creg τ γ v * (2 * p) ≤ d - θ :=
    (floorRate_mul_le hC₀ hτ hγ hΛ hp₀.le hp.2 hvp).trans (hm ▸ hgap)
  have hb2p : orderFloorRate Creg τ γ (2 * p) * (2 * p) ≤ d - θ :=
    (floorRate_mul_le hC₀ hτ hγ hΛ hp₀.le hp.2 (h2pv.trans hvp)).trans (hm ▸ hgap)
  have hFv := (HF γ hγ hle₁ v hvI).2.2 M hM hrot e he
  have hF2p := ((HF γ hγ hle₁ (2 * p) h2pI).2.2 M hM hrot e he).2.1 N hN
  -- the terminal moment
  have hN₀ : (0 : ℝ) ≤ N := by exact_mod_cast (zero_le_two.trans hN)
  have hS1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((4 / 3 : ℝ) ^ 2) ^ p) * S ^ 2 := by
    have h := pow_le_pow_left' ((HL γ hγ hle₈ M hM hrot e he p hp₁).2 N hN) 2
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (hS ▸ h))
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_pow_comm (by norm_num), ← mul_pow, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hT : ENNReal.ofReal ((d : ℝ) ^ (2 * p / 2)) * inviscidStructureFn M e (2 * p) N hN ≤
      ENNReal.ofReal ((d * CF ^ 2) ^ p * (3 : ℝ) ^ ((d - θ) * N)) := by
    refine (mul_le_mul' le_rfl hF2p).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc, show 2 * p / 2 = p by ring, Real.rpow_mul hCF₀.le, Real.rpow_ofNat,
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hb2p hN₀)) (by positivity)
  have H := HW γ hγ hle₂ p hp p ⟨by linarith only [hp₀], by linarith only [hp₀]⟩ (by rwa [← hr, ← hv]) M hM hrot
    e ξ he hξ CF (orderFloorRate Creg τ γ v) 0 1 hCF₀.le zero_le_one (by linarith only [hbv])
    (by rw [← hr, ← hv]; exact hFv.2.2) N hNL
    (fun y ω ↦ ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p))
    (fun y ↦ HA γ hγ hle₆ M hM hrot ξ p hp₀.le N hN y) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ continuous_const)
    (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) (fun k _ h₁ h₂ y ω ↦ by rw [ENNReal.ofReal_one, one_mul])
    (S ^ 2) (fun k _ s _ ↦ by
      rw [neg_zero, zero_mul, Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_pow, one_mul, one_mul, hS,
        exexistSeq_eq M e p hN (n := N.toNat) (by omega)]
      exact pow_le_pow_left' (Hmono γ hγ hle₇ M hM hrot e he p hp₁ (by omega)) 2)
    (ENNReal.ofReal ((d : ℝ) ^ (2 * p / 2)) * inviscidStructureFn M e (2 * p) N hN) (by
      refine le_trans (le_of_eq ?_) (HM γ hγ hle₅ M hM hrot e ξ he hξ (2 * p) (by linarith only [hp₁]) N hN)
      refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ lintegral_congr fun ω ↦ ?_)
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (vecNorm_nonneg _) p), ← Real.rpow_mul_natCast (vecNorm_nonneg _),
        mul_comm p, Nat.cast_ofNat])
  simp only [order_spatialAvg_eq]
  refine H.trans ?_
  -- the terminal class
  have hterm : ENNReal.ofReal (P * (3 : ℝ) ^ (-(d : ℝ) * N)) *
      (ENNReal.ofReal ((d : ℝ) ^ (2 * p / 2)) * inviscidStructureFn M e (2 * p) N hN) ≤
        ENNReal.ofReal ((P * (d * CF ^ 2 * (4 / 3) ^ 2)) ^ p) * S ^ 2 := by
    refine (mul_le_mul' le_rfl hT).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hexp : (3 : ℝ) ^ (-(d : ℝ) * N) * (3 : ℝ) ^ ((d - θ) * N) ≤ 1 := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      linarith only [mul_nonneg hθ.le hN₀]
    calc ENNReal.ofReal (P * (3 : ℝ) ^ (-(d : ℝ) * N) * ((d * CF ^ 2) ^ p * (3 : ℝ) ^ ((d - θ) * N)))
        ≤ ENNReal.ofReal (P * (d * CF ^ 2) ^ p) * 1 := by
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := mul_le_mul_of_nonneg_left hexp (show 0 ≤ P * (d * CF ^ 2) ^ p by positivity)
          linarith only [h]
      _ ≤ ENNReal.ofReal (P * (d * CF ^ 2) ^ p) * (ENNReal.ofReal (((4 / 3 : ℝ) ^ 2) ^ p) * S ^ 2) :=
          mul_le_mul' le_rfl hS1
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc P,
            ← Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (order_mul_rpow_absorb hP (by positivity) hp₁)) le_rfl
  -- the classes of the levels
  have hlevels : P * (CW ^ p * (CW * CF) ^ (2 * p) * 1) ≤ (P * (CW * (CW * CF) ^ 2)) ^ p := by
    rw [mul_one, Real.rpow_mul (by positivity), Real.rpow_ofNat, ← Real.mul_rpow hCW₀.le (by positivity)]
    exact order_mul_rpow_absorb hP (by positivity) hp₁
  refine (add_le_add hterm (mul_le_mul' (ENNReal.ofReal_le_ofReal hlevels) le_rfl)).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), hS]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [add_comm]
  exact (Real.add_rpow_le_rpow_add (by positivity) (by positivity) hp₁).trans
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) hp₀.le)

end QuenchedIntermittency
