module

public import QuenchedIntermittency.Ext.UpdB.OrderWideScale.ScaleStep
public import QuenchedIntermittency.Ext.UpdB.OrderWideScale.SmoothedGrowth
import IntermittentField.Ext.Scale.FaceGe

/-!
# The scale inequality

`sections/12-order.tex:452-461` (`e.ord7.scale`): for `M ≥ 2` and `0 ≤ s ≤ M - 2`,
`𝒮⁰_p(M) ≤ C ^ p 3 ^ (β s) 𝒮⁰_p(M - s)`.

* `order_scale_of_smoothedGrowth`: every rate `0 ≤ β ≤ p / 2` for which `F_{p/r₀}(J) ≤ K 3 ^ (β J / p)`.
* `order_scale_floor`: case (a), `β = p b(p / r₀)`.
* `order_scale_of_upper_profile`: case (b), `β = (1 + ε) Υ((1 + τ) λ)`, `p = λ γ ^ (-1/2)`.

Each of them has the window bound (e.ord7.win) for one window as the hypothesis `hwindow`; the last
one also has the upper profile of Step 5 at the order `p / r₀`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- **(e.ord7.scale), for a general rate.** If `F_v(J) ≤ K 3 ^ (β J / p)` at the order `v = p / r₀`,
`r₀ = 1 - 2 / R`, with `0 ≤ β ≤ p / 2`, then `𝒮⁰_p(M) ≤ C ^ p 3 ^ (β s) 𝒮⁰_p(M - s)` for all `M ≥ 2` and
`0 ≤ s ≤ M - 2`. The constant `C` is chosen before `γ`, the law, the rate and the scales. -/
theorem order_scale_of_smoothedGrowth (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {R : ℕ} (hR : 10 ≤ R) {Λ : ℝ} (hΛ : 0 < Λ) {jd : ℕ}
    (hwindow : ∃ C ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
      ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
      ∀ (w : Window d) (x : Vec d), w.rot = 1 → ∀ hscale : w.scale = l,
      ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2 →
      ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ hI : cube w.centre (w.scale - 2) ⊆ cube 0 m,
      let r₀ : ℝ := 1 - 2 / R
      (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) *
          (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (p / r₀)
            ∂M.P.toMeasure) ^ r₀)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ β ∈ Set.Icc (0 : ℝ) (p / 2),
        (∀ J : ℕ, orderF M e' (p / (1 - 2 / R)) J ≤ K * (3 : ℝ) ^ (β / p * J)) →
        ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ N - 2,
          inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (C ^ p * (3 : ℝ) ^ (β * s)) *
            inviscidStructureFn M e' p (N - s) (by omega) := by
  obtain ⟨C₁, hC₁, γ₁, hγ₁, HX⟩ := order_scale_step d hd cstar hcstar hR hΛ hwindow
  obtain ⟨Creg, -, HF⟩ := orderF_floor d hd cstar hcstar
  obtain ⟨C₂, hC₂, γ₂, hγ₂, HF⟩ := HF 1 one_pos Λ hΛ
  obtain ⟨γ₃, hγ₃, HM⟩ := order_exexistSeq_monotone d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, HL⟩ := scale_face d hd cstar hcstar
  have hC₁₀ : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = jd + 6 := ⟨_, rfl⟩
  have h3L : (1 : ℝ) ≤ 3 ^ (L + 2) := one_le_pow₀ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₁ * K * 3 ^ (L + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₂ * 3 ^ (L + 2) * (4 / 3) := ⟨_, rfl⟩
  have hA₀ : 0 < A := by rw [hA]; positivity
  have hB₀ : 0 < B := by rw [hB]; positivity
  refine ⟨max 1 (max A B), le_max_left .., min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, ?_⟩
  intro γ hγ hle p hp M hM hrot hrd e' he β hβ hF N hN s hs₀ hs
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (max A B) := ⟨_, rfl⟩
  have hC₀ : 0 < C := zero_lt_one.trans_le (hC ▸ le_max_left ..)
  have hAC : A ^ p ≤ C ^ p := Real.rpow_le_rpow hA₀.le
    (hC ▸ (le_max_left ..).trans (le_max_right ..)) hp₀.le
  have hBC : B ^ p ≤ C ^ p := Real.rpow_le_rpow hB₀.le
    (hC ▸ (le_max_right ..).trans (le_max_right ..)) hp₀.le
  rw [← hC]
  -- the depths as natural numbers
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs₀
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ N - k by omega)
  have hb₂ : 2 ≤ b := by omega
  rw [exexistSeq_eq M e' p (n := k + b) hN (by push_cast; omega), exexistSeq_eq M e' p (n := b) _ hb,
    Int.cast_natCast]
  have hmono := HM γ hγ hle₃ M hM hrot e' he p hp₁
  have hXp := HX γ hγ hle₁ p hp M hM hrot hrd e' he
  have hβ₀ (x : ℕ) : 0 ≤ β * x := mul_nonneg hβ.1 (Nat.cast_nonneg x)
  -- the step, with the growth of the smoothed roots
  have hstep (t c : ℕ) (ht : L ≤ t) (hc : 2 ≤ c) : exexistSeq M e' p (t + c) ≤
      ENNReal.ofReal ((C₁ * K) ^ p * (3 : ℝ) ^ (β * t)) * exexistSeq M e' p c := by
    refine (hXp t c (hL ▸ ht) hc).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hF₀ : 0 ≤ orderF M e' (p / (1 - 2 / R)) t := orderSmooth_nonneg orderWeight_pos
      (fun n ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) t
    calc C₁ ^ p * orderF M e' (p / (1 - 2 / R)) t ^ p
        ≤ C₁ ^ p * (K * (3 : ℝ) ^ (β / p * t)) ^ p := by
          gcongr
          exact hF t
      _ = _ := by
          rw [Real.mul_rpow hK₀.le (by positivity), Real.mul_rpow hC₁₀.le hK₀.le,
            ← Real.rpow_mul (by norm_num), show β / p * t * p = β * t by field_simp, mul_assoc]
  rcases le_or_gt L k with hk | hk
  · -- `s ≥ L`
    refine (hstep k b hk hb₂).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hAC) (by positivity)
    refine Real.rpow_le_rpow (by positivity) ?_ hp₀.le
    rw [hA]
    exact le_mul_of_one_le_right (by positivity) h3L
  · rcases le_or_gt (L + 2) (k + b) with hkb | hkb
    · -- `s < L ≤ N - 2`: the step with `L` in place of `s`
      obtain ⟨c, hc⟩ : ∃ c : ℕ, k + b = L + c := ⟨k + b - L, by omega⟩
      rw [hc]
      refine (hstep L c le_rfl (by omega)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hmono (by omega)))
      have h₁ : (3 : ℝ) ^ (β * L) ≤ ((3 : ℝ) ^ (L + 2)) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hLp : (0 : ℝ) ≤ L * p := by positivity
        have := mul_le_mul_of_nonneg_right hβ.2 (Nat.cast_nonneg (α := ℝ) L)
        push_cast
        linarith only [this, hLp, hp₀]
      calc (C₁ * K) ^ p * (3 : ℝ) ^ (β * L) ≤ (C₁ * K) ^ p * ((3 : ℝ) ^ (L + 2)) ^ p := by gcongr
        _ = A ^ p := by rw [← Real.mul_rpow (by positivity) (by positivity), hA]
        _ ≤ C ^ p * (3 : ℝ) ^ (β * k) := hAC.trans (le_mul_of_one_le_right (by positivity)
            (Real.one_le_rpow (by norm_num) (hβ₀ k)))
    · -- the bounded depths
      have hg : 0 ≤ Λ * γ ^ (-(1 / 2 : ℝ)) := by positivity
      obtain ⟨hr₀, hr, HF⟩ := HF γ hγ hle₂ p ⟨hp.1, by linarith only [hp.2, hg]⟩
      have hup := (HF M hM hrot e' he).2.1 ((k + b : ℕ) : ℤ) (by omega)
      have hlow := (HL γ hγ hle₄ M hM hrot e' he p hp₁).2 (b : ℤ) (by omega)
      rw [exexistSeq_eq M e' p (n := k + b) _ rfl] at hup
      rw [exexistSeq_eq M e' p (n := b) _ rfl] at hlow
      refine hup.trans (le_trans ?_ (mul_le_mul' le_rfl hlow))
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcast : (((k + b : ℕ) : ℤ) : ℝ) ≤ ((L + 2 : ℕ) : ℝ) := by
        rw [Int.cast_natCast]
        exact_mod_cast hkb.le
      have h₁ : (3 : ℝ) ^ (orderFloorRate Creg 1 γ p * p * (((k + b : ℕ) : ℤ) : ℝ)) ≤
          ((3 : ℝ) ^ (L + 2)) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        calc _ ≤ 1 * p * ((L + 2 : ℕ) : ℝ) := by
              gcongr
              linarith only [hr]
          _ = _ := by ring
      calc C₂ ^ p * (3 : ℝ) ^ (orderFloorRate Creg 1 γ p * p * (((k + b : ℕ) : ℤ) : ℝ))
          ≤ C₂ ^ p * ((3 : ℝ) ^ (L + 2)) ^ p := by gcongr
        _ = B ^ p * (3 / 4 : ℝ) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow hB₀.le (by positivity), hB]
            congr 1
            ring
        _ ≤ C ^ p * (3 : ℝ) ^ (β * k) * (3 / 4 : ℝ) ^ p := by
            gcongr
            exact hBC.trans (le_mul_of_one_le_right (by positivity)
              (Real.one_le_rpow (by norm_num) (hβ₀ k)))

private theorem holder_exponent_bounds {R : ℕ} (hR : 10 ≤ R) :
    (0 : ℝ) < 1 - 2 / R ∧ (1 : ℝ) - 2 / R ≤ 1 := by
  have hR' : (10 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : (2 : ℝ) / R ≤ 2 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR'
  have h₂ : 0 ≤ (2 : ℝ) / R := by positivity
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- **(e.ord7.scale), case (a).** With the constant `Creg` of the Hölder bound of *Lagrangian intermittency*,
for every `τ > 0`, `Λ > 0` and every integer `R ≥ 10` with `1 / (1 - 2 / R) ≤ 1 + τ`: the bounds of Step 8.1
(i) and
(iii) at the orders `2 ≤ v ≤ 2 (1 + τ) Λ γ ^ (-1/2)`, and, for `2 ≤ p ≤ Λ γ ^ (-1/2)`, the scale
inequality with `β = p b(p / r₀)`. The three parts have the same `Creg`. -/
theorem order_scale_floor (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ τ : ℝ, 0 < τ → ∀ Λ : ℝ, 0 < Λ →
      ∀ R : ℕ, 10 ≤ R → 1 / (1 - 2 / (R : ℝ)) ≤ 1 + τ → ∀ jd : ℕ,
      (∃ C ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
        ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
        ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
        ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
        ∀ (w : Window d) (x : Vec d), w.rot = 1 → ∀ hscale : w.scale = l,
        ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2 →
        ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
        ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ hI : cube w.centre (w.scale - 2) ⊆ cube 0 m,
        let r₀ : ℝ := 1 - 2 / R
        (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) *
            (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (p / r₀)
              ∂M.P.toMeasure) ^ r₀) →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, vecNorm e' = 1 →
        (∀ v ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))),
          (∀ (m n : ℤ) (hl : n + 2 ≤ m), structureFn M e' v m n hl ≤
            ENNReal.ofReal (C ^ v * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * v * ((m : ℝ) - n)))) ∧
          (∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' v N hN ≤
            ENNReal.ofReal (C ^ v * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * v * (N : ℝ)))) ∧
          ∀ J : ℕ, orderF M e' v J ≤ C * (3 : ℝ) ^ (orderFloorRate Creg τ γ v * J)) ∧
        (PointRangeDependence M → ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2 : ℝ))),
          ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ N - 2,
            inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (C ^ p *
                (3 : ℝ) ^ (p * orderFloorRate Creg τ γ (p / (1 - 2 / R)) * s)) *
              inviscidStructureFn M e' p (N - s) (by omega)) := by
  obtain ⟨Creg, hCreg, HF⟩ := orderF_floor d hd cstar hcstar
  refine ⟨Creg, hCreg, fun τ hτ Λ hΛ R hR hRτ jd hwindow ↦ ?_⟩
  obtain ⟨C₁, hC₁, γ₁, hγ₁, HF⟩ := HF τ hτ Λ hΛ
  obtain ⟨C₂, hC₂, γ₂, hγ₂, HX⟩ := order_scale_of_smoothedGrowth d hd cstar hcstar hR hΛ hwindow hC₁
  obtain ⟨hr₀, hr₁⟩ := holder_exponent_bounds hR
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max C₁ C₂ := ⟨_, rfl⟩
  have h₁C : C₁ ≤ C := hC ▸ le_max_left ..
  have h₂C : C₂ ≤ C := hC ▸ le_max_right ..
  refine ⟨C, hC₁.trans h₁C, min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot e' he ↦ ⟨fun v hv ↦ ?_,
    fun hrd p hp N hN s hs₀ hs ↦ ?_⟩⟩
  · have hv₀ : 0 ≤ v := zero_le_two.trans hv.1
    obtain ⟨h₁, h₂, h₃⟩ := (HF γ hγ (hle.trans (min_le_left ..)) v hv).2.2 M hM hrot e' he
    have hpow : C₁ ^ v ≤ C ^ v := Real.rpow_le_rpow (zero_le_one.trans hC₁) h₁C hv₀
    exact ⟨fun m n hl ↦ (h₁ m n hl).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hpow (by positivity))),
      fun N hN ↦ (h₂ N hN).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hpow (by positivity))),
      fun J ↦ (h₃ J).trans (mul_le_mul_of_nonneg_right h₁C (by positivity))⟩
  · have hp₀ : 0 < p := by linarith only [hp.1]
    have hg : 0 < Λ * γ ^ (-(1 / 2 : ℝ)) := by positivity
    have hv : p / (1 - 2 / R) ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))) := by
      refine ⟨hp.1.trans (le_div_self hp₀.le hr₀ hr₁), ?_⟩
      calc p / (1 - 2 / R) = 1 / (1 - 2 / (R : ℝ)) * p := by ring
        _ ≤ (1 + τ) * (Λ * γ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul hRτ hp.2 hp₀.le (by linarith only [hτ])
        _ ≤ 2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ)) := by
            have : 0 < (1 + τ) * (Λ * γ ^ (-(1 / 2 : ℝ))) := by positivity
            linarith only [this]
    obtain ⟨hb₀, hb, HF⟩ := HF γ hγ (hle.trans (min_le_left ..)) _ hv
    refine (HX γ hγ (hle.trans (min_le_right ..)) p hp M hM hrot hrd e' he
      (p * orderFloorRate Creg τ γ (p / (1 - 2 / R))) ⟨by positivity, ?_⟩ (fun J ↦ ?_) N hN s hs₀
      hs).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (zero_le_one.trans hC₂) h₂C hp₀.le) (by positivity))) le_rfl)
    · have := mul_le_mul_of_nonneg_left hb hp₀.le
      linarith only [this, hp₀]
    · rw [mul_div_cancel_left₀ _ hp₀.ne']
      exact (HF M hM hrot e' he).2.2 J

/-- **(e.ord7.scale), case (b).** Let `0 < τ ≤ 1` and `1 / r₀ ≤ 1 + τ`, `r₀ = 1 - 2 / R`. At the orders
`p = λ γ ^ (-1/2)`, `λ ∈ [Λ₀, Λ]`, the upper profile of Step 5 at the order `p / r₀ = (λ / r₀) γ ^ (-1/2)`,
where `λ / r₀ ∈ [Λ₀, 2 Λ]`, gives the scale inequality with `β = (1 + ε) Υ((1 + τ) λ)`. -/
theorem order_scale_of_upper_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε → ∀ Λ₀ Λ : ℝ, 0 < Λ₀ → Λ₀ ≤ Λ → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ R : ℕ, 10 ≤ R → 1 / (1 - 2 / (R : ℝ)) ≤ 1 + τ → ∀ jd : ℕ,
    (∃ C ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → PointRangeDependence M →
      ∀ n : ℤ, ∀ e : Vec d, vecNorm e = 1 →
      ∀ (m l : ℤ) (hn : n + 2 ≤ l), l ≤ m →
      ∀ (w : Window d) (x : Vec d), w.rot = 1 → ∀ hscale : w.scale = l,
      ‖w.centre - x‖ ≤ (3 : ℝ) ^ l / 2 →
      ∀ hU : closure (cube x (l + jd + 4)) ⊆ cube 0 m,
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ hI : cube w.centre (w.scale - 2) ⊆ cube 0 m,
      let r₀ : ℝ := 1 - 2 / R
      (∫⁻ ω, windowCellAvg M n m p w (hn.trans_eq hscale.symm) hI ξ ω ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) *
          (∫⁻ ω, cubeOscAvg M (l + jd) m x ξ (subset_closure.trans hU) ω ^ (p / r₀)
            ∂M.P.toMeasure) ^ r₀) →
    ∀ Cp : ℝ, 1 ≤ Cp → ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      PointRangeDependence M → ∀ lam ∈ Set.Icc Λ₀ Λ,
        let t : ℝ := lam / (1 - 2 / R)
        let v : ℝ := t * γ ^ (-(1 / 2 : ℝ))
        let p : ℝ := lam * γ ^ (-(1 / 2 : ℝ))
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        t ∈ Set.Icc Λ₀ (2 * Λ) ∧ ∀ e' : Vec d, vecNorm e' = 1 →
          ((∀ (m n : ℤ) (hmn : n + 2 ≤ m), structureFn M e' v m n hmn ≤ ENNReal.ofReal
              (Cp ^ v * (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ t * ((m : ℝ) - n)))) ∧
            ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' v N hN ≤ ENNReal.ofReal
              (Cp ^ v * (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ t * N))) →
          ∀ (N : ℤ) (hN : 2 ≤ N) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ N - 2,
            inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (C ^ p *
                (3 : ℝ) ^ ((1 + ε) * strainProfile cstar ρ hρ ((1 + τ) * lam) * s)) *
              inviscidStructureFn M e' p (N - s) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε Λ₀ Λ hΛ₀ hΛ τ hτ hτ₁ R hR hRτ jd hwindow Cp hCp
  have hΛ' : 0 < Λ := hΛ₀.trans_le hΛ
  obtain ⟨CF, hCF, γ₁, hγ₁, HF⟩ := orderF_le_of_upper_profile d hd cstar hcstar ε hε Λ₀ (2 * Λ) hΛ₀
    (by linarith only [hΛ, hΛ']) Cp hCp
  obtain ⟨C, hC, γ₂, hγ₂, HX⟩ := order_scale_of_smoothedGrowth d hd cstar hcstar hR hΛ' hwindow hCF
  obtain ⟨γ₃, hγ₃, HP⟩ := order_profileRate_le_of_small d cstar hcstar.1 hε.le hΛ₀
    (show Λ₀ ≤ 2 * Λ by linarith only [hΛ, hΛ']) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨hr₀, hr₁⟩ := holder_exponent_bounds hR
  refine ⟨C, hC, min (min γ₁ γ₂) (min γ₃ ((2 / Λ₀) ^ (-2 : ℝ))), by positivity, ?_⟩
  intro γ hγ hle M hM hRot hrd lam hlam t v p ρ hρ
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ := hle
  have hlam₀ : 0 < lam := hΛ₀.trans_le hlam.1
  have hg : 0 < γ ^ (-(1 / 2 : ℝ)) := by positivity
  have hlamt : lam ≤ t := le_div_self hlam₀.le hr₀ hr₁
  have ht₁ : t ≤ (1 + τ) * lam := by
    calc t = 1 / (1 - 2 / (R : ℝ)) * lam := by simp only [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hRτ hlam₀.le
  have h2 : (1 + τ) * lam ≤ 2 * Λ :=
    mul_le_mul (by linarith only [hτ₁]) hlam.2 hlam₀.le (by norm_num)
  refine ⟨⟨hlam.1.trans hlamt, ht₁.trans h2⟩, fun e' he hup N hN s hs₀ hs ↦ ?_⟩
  have hgΛ : 2 / Λ₀ ≤ γ ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hγ hle₄ (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show (-2 : ℝ) * -(1 / 2) = 1 by norm_num,
      Real.rpow_one] at h
  have hp₂ : 2 ≤ p := by
    calc (2 : ℝ) = Λ₀ * (2 / Λ₀) := by field_simp
      _ ≤ p := mul_le_mul hlam.1 hgΛ (by positivity) hlam₀.le
  have hp₀ : 0 < p := by linarith only [hp₂]
  have hv : v = p / (1 - 2 / R) := by simp only [v, p, t]; ring
  obtain ⟨hΥ₀, hΥ⟩ := HP γ hγ hle₃ ρ hρ ((1 + τ) * lam)
    ⟨hlam.1.trans (hlamt.trans ht₁), h2⟩
  have hmono := strainProfile_mono hρ (hlam₀.le.trans hlamt) ht₁
  have hε₁ : 0 ≤ 1 + ε := by linarith only [hε]
  refine HX γ hγ hle₂ p ⟨hp₂, mul_le_mul_of_nonneg_right hlam.2 hg.le⟩ M hM hRot hrd e' he _
    ⟨mul_nonneg hε₁ hΥ₀, hΥ.trans ?_⟩ (fun J ↦ ?_) N hN s hs₀ hs
  · have := mul_le_mul_of_nonneg_right hlam.1 hg.le
    linarith only [this]
  · rw [← hv]
    refine (HF γ hγ hle₁ M hM hRot t ⟨hlam.1.trans hlamt, ht₁.trans h2⟩ e' he hup J).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (zero_le_one.trans hCF)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg J)
    have hpv : p ≤ v := mul_le_mul_of_nonneg_right hlamt hg.le
    exact div_le_div₀ (mul_nonneg hε₁ hΥ₀) (mul_le_mul_of_nonneg_left hmono hε₁) hp₀ hpv

end QuenchedIntermittency
