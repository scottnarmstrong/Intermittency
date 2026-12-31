module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Limit.Dict
import LagrangianIntermittency.Floor.Exponents.Max
import LagrangianIntermittency.Floor.Exponents.Moment
import LagrangianIntermittency.Floor.Exponents.Pow
import QuenchedIntermittency.Frozen.spatialAvg_eq_cellGradientSum

/-!
# The growth of the structure functions with constants independent of `γ`

`sections/12-order.tex:441-446` (`e.ord7.floor`): with `b(q) = (1 + τ) max (Creg √γ) (Creg (log 3) γ q / 2)`,
at the orders `2 ≤ q ≤ 2 (1 + τ) Λ γ ^ (-1/2)` one has `𝒮_q(m; n) ≤ C ^ q 3 ^ (b(q) q (m - n))` for every
viscosity, and the same at `ν = 0`. The constant `C` depends on `d`, `cstar`, `τ` and `Λ` only.

The largest cell gradient is bounded by the floor of *Lagrangian intermittency* (`lifloor_holder`). Its random
scale has the exponential moment with an explicit constant, which is bounded because `b(q) ^ 2 / γ` is bounded
and because the margin `1 + τ` makes the decay rate of the tail at least `τ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- The growth rate `b(q) = (1 + τ) max (Creg √γ) (Creg (log 3) γ q / 2)` of `e.ord7.floor`. -/
@[expose] noncomputable def orderFloorRate (Creg τ γ q : ℝ) : ℝ :=
  (1 + τ) * max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * q / 2)

/-- The structure function at a positive viscosity is at most `d ^ (q / 2)` times the mean of the
largest cell gradient to the power `q`. -/
private theorem structureFn_le_gradMax {d : ℕ} (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {q : ℝ} (hq : 2 ≤ q) {m n : ℤ} (hl : n + 2 ≤ m) {e' : Vec d}
    (he : vecNorm e' = 1) :
    structureFn M e' q m n hl ≤ ENNReal.ofReal ((d : ℝ) ^ (q / 2)) *
      ∫⁻ ω, ENNReal.ofReal (((3 : ℝ) ^ (m - n)) ^ q * lifaceGradMax M m n e' ω ^ q) ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨h₁, -, -, h₂⟩ := columns_signedPerm_moment_bounds hd hcstar M hM hrot hl hq e' he
  have hcancel : ENNReal.ofReal ((d : ℝ) ^ (q / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-q / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd₀,
      show q / 2 + -q / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have h₃ := mul_le_mul' (le_refl (ENNReal.ofReal ((d : ℝ) ^ (q / 2)))) h₁
  rw [← mul_assoc, hcancel, one_mul] at h₃
  refine h₂.trans (h₃.trans (mul_le_mul' le_rfl (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)))
  have h₄ := spatialAvg_eq_cellGradientSum M q m n hl e' ω
  have hcell (y : cellIndex d n (m - 2)) : cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω =
      cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω := by
    have h := cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω
    rwa [TwoLevel.latticePt_zero] at h
  simp only [spatialAvg, hcell] at h₄
  rw [h₄]
  exact mul_le_mul_of_nonneg_left (liface_sum_le_max M (by linarith only [hq]) hl e' ω) (by positivity)

/-- **(e.ord7.floor), the tail with an explicit constant.** For a rate `b < 1` with `Creg √γ ≤ b` whose
decay margin `κ = b ^ 2 / (Creg γ) - q b (log 3) / 2` is positive, the constant is
`(√d (d / 2) Creg) ^ q Creg exp (b ^ 2 / γ) / (1 - exp (-κ))`. -/
private theorem structureFn_le_explicit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ q : ℝ, 2 ≤ q → ∀ b : ℝ, Creg * Real.sqrt γ ≤ b → b < 1 →
      q * b * Real.log 3 / 2 < b ^ 2 / (Creg * γ) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        structureFn M e' q m n hl ≤ ENNReal.ofReal ((d : ℝ) ^ (q / 2) * ((d / 2 * Creg) ^ q *
          (Creg * Real.exp (b ^ 2 / γ) /
            (1 - Real.exp (-(b ^ 2 / (Creg * γ) - q * b * Real.log 3 / 2)))) *
          (3 : ℝ) ^ (b * q * ((m : ℝ) - n)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, γS, hCreg, hγS, -, -, H⟩ := lifloor_holder d cstar hcstar.1
  refine ⟨Creg, hCreg, γS, hγS, fun γ hγ hle q hq b hb hb₁ hκ M hM hrot e' he m n hl ↦ ?_⟩
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  have hq₀ : 0 ≤ q := by linarith only [hq]
  obtain ⟨Z, hZ, htail, hmax⟩ := H γ hle M hM m (1 - b) (sub_pos.2 hb₁) (by linarith only [hb])
  rw [ENNReal.ofReal_mul (by positivity)]
  refine (structureFn_le_gradMax hd hcstar M hM hrot hq hl he).trans (mul_le_mul' le_rfl ?_)
  have hmom := lifloor_expMoment M.P.toMeasure hZ (c := Creg * Real.exp (b ^ 2 / γ)) (by positivity) hκ
    fun N ↦ (htail N).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, sub_sub_cancel]
      congr 3
      field_simp
      ring)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (d / 2 * Creg) ^ q * (3 : ℝ) ^ (b * q * ((m : ℝ) - n)) := ⟨_, rfl⟩
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (q * b * Real.log 3 / 2 * Z ω))
        ∂M.P.toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmax] with ω hω
        have h := hω e' n hl
        rw [sub_sub_cancel, he, mul_one] at h
        have h₀ : 0 ≤ lifaceGradMax M m n e' ω := Real.iSup_nonneg fun _ ↦
          mul_nonneg (by positivity) (vecNorm_nonneg _)
        rw [← ENNReal.ofReal_mul hA₀]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ h hq₀)
          (by positivity)).trans_eq ?_)
        rw [lifloor_pow_eq (by positivity), hA, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
          show b * q * ((m : ℝ) - n) = ((m - n : ℤ) : ℝ) * q + -((1 - b) * q) * ((m : ℝ) - n) by
            push_cast; ring, Real.rpow_add (by norm_num)]
        ring_nf
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (Creg * Real.exp (b ^ 2 / γ) /
        (1 - Real.exp (-(b ^ 2 / (Creg * γ) - q * b * Real.log 3 / 2)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl hmom
    _ = _ := by
        rw [← ENNReal.ofReal_mul hA₀, hA]
        congr 1
        ring

/-- The rate `b(q)` at the orders `q ≤ Q γ ^ (-1/2)`: it is at most `E √γ`, it is at least `Creg √γ`, and
the decay margin of the tail is at least `τ`. -/
theorem orderFloorRate_bounds {Creg τ Q γ q : ℝ} (hC : 1 ≤ Creg) (hτ : 0 < τ)
    (hγ : 0 < γ) (hq₀ : 0 ≤ q) (hq : q ≤ Q * γ ^ (-(1 / 2 : ℝ))) :
    Creg * Real.sqrt γ ≤ orderFloorRate Creg τ γ q ∧
    orderFloorRate Creg τ γ q ≤ (1 + τ) * (Creg * (1 + Real.log 3 * Q)) * Real.sqrt γ ∧
    τ ≤ orderFloorRate Creg τ γ q ^ 2 / (Creg * γ) -
      q * orderFloorRate Creg τ γ q * Real.log 3 / 2 := by
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hC
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
  have hQ : γ * q ≤ Q * Real.sqrt γ := by
    refine (mul_le_mul_of_nonneg_left hq hγ.le).trans_eq ?_
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
    nth_rw 1 [← hsq]
    field_simp
  have hQ₀ : 0 ≤ Q * Real.sqrt γ := (by positivity : 0 ≤ γ * q).trans hQ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * q / 2) := ⟨_, rfl⟩
  have hx₁ : Creg * Real.sqrt γ ≤ x := hx ▸ le_max_left ..
  have hx₂ : Creg * Real.log 3 * γ * q / 2 ≤ x := hx ▸ le_max_right ..
  have hx₀ : 0 < x := (by positivity : 0 < Creg * Real.sqrt γ).trans_le hx₁
  have hb : orderFloorRate Creg τ γ q = (1 + τ) * x := by rw [orderFloorRate, hx]
  rw [hb]
  refine ⟨hx₁.trans (le_mul_of_one_le_left hx₀.le (by linarith only [hτ])), ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ Creg * Real.log 3)
    have h₀ : 0 ≤ Creg * Real.log 3 * (Q * Real.sqrt γ) := mul_nonneg (by positivity) hQ₀
    rw [hx]
    refine max_le ?_ ?_
    · linarith only [h₀]
    · have : 0 ≤ Creg * Real.sqrt γ := by positivity
      linarith only [h, h₀, this]
  · have h₁ : q * ((1 + τ) * x) * Real.log 3 / 2 ≤ (1 + τ) * x ^ 2 / (Creg * γ) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hx₂ (by positivity : 0 ≤ (1 + τ) * x)
      linarith only [this]
    have h₂ : τ ≤ (1 + τ) * τ * x ^ 2 / (Creg * γ) := by
      rw [le_div_iff₀ (by positivity)]
      have h₃ : Creg * γ ≤ x ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hx₁ 2
        rw [mul_pow, Real.sq_sqrt hγ.le] at this
        refine le_trans ?_ this
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by norm_num)) hγ.le
      have h₄ := mul_le_mul_of_nonneg_left h₃ hτ.le
      have h₅ : 0 ≤ τ * τ * x ^ 2 := by positivity
      linarith only [h₄, h₅]
    have h₃ : ((1 + τ) * x) ^ 2 / (Creg * γ) =
        (1 + τ) * x ^ 2 / (Creg * γ) + (1 + τ) * τ * x ^ 2 / (Creg * γ) := by ring
    rw [h₃]
    linarith only [h₁, h₂]

/-- The rate `b(q)` is small for small `γ`, uniformly at the orders `q ≤ Q γ ^ (-1/2)`. -/
theorem orderFloorRate_le_of_small {Creg τ Q c : ℝ} (hC : 1 ≤ Creg) (hτ : 0 < τ) (hQ : 0 ≤ Q)
    (hc : 0 < c) : ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ q : ℝ, 0 ≤ q →
      q ≤ Q * γ ^ (-(1 / 2 : ℝ)) → 0 < orderFloorRate Creg τ γ q ∧ orderFloorRate Creg τ γ q ≤ c := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (1 + τ) * (Creg * (1 + Real.log 3 * Q)) := ⟨_, rfl⟩
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hC
  have hE₀ : 0 < E := by rw [hE]; positivity
  refine ⟨(c / E) ^ 2, by positivity, fun γ hγ hle q hq₀ hq ↦ ?_⟩
  obtain ⟨h₁, h₂, -⟩ := orderFloorRate_bounds hC hτ hγ hq₀ hq
  refine ⟨(mul_pos hC₀ (Real.sqrt_pos.2 hγ)).trans_le h₁, h₂.trans ?_⟩
  rw [← hE]
  have h₃ := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (by positivity)] at h₃
  exact (mul_le_mul_of_nonneg_left h₃ hE₀.le).trans_eq (mul_div_cancel₀ c hE₀.ne')

/-- **(e.ord7.floor).** The growth of the structure functions at the orders
`2 ≤ q ≤ 2 (1 + τ) Λ γ ^ (-1/2)`, with the rate `b(q) = (1 + τ) max (Creg √γ) (Creg (log 3) γ q / 2)`,
at every positive viscosity and at `ν = 0`. The constant `Creg` is the constant of the Hölder estimate of
*Lagrangian intermittency* (`LagrangianIntermittency.lifloor_holder`, the `C_reg` of SS, Proposition 2.2); it
depends on `d` and `cstar`, it is chosen before `τ` and `Λ`, and it is the constant in the threshold
`min (d / (2 Creg)) (√(d / (2 Creg log 3)))` of Step 8. The constant `C` and the threshold for `γ` depend on
`d`, `cstar`, `τ` and `Λ`. -/
theorem order_structureFn_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ τ : ℝ, 0 < τ → ∀ Λ : ℝ, 0 < Λ →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ q ∈ Set.Icc (2 : ℝ) (2 * (1 + τ) * Λ * γ ^ (-(1 / 2 : ℝ))),
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 →
        (∀ (m n : ℤ) (hl : n + 2 ≤ m), structureFn M e' q m n hl ≤
          ENNReal.ofReal (C ^ q * (3 : ℝ) ^ (orderFloorRate Creg τ γ q * q * ((m : ℝ) - n)))) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' q N hN ≤
          ENNReal.ofReal (C ^ q * (3 : ℝ) ^ (orderFloorRate Creg τ γ q * q * (N : ℝ))) := by
  obtain ⟨Creg, hCreg, γ₁, hγ₁, H⟩ := structureFn_le_explicit d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HL⟩ := exconv_limit_of_one_le d hd cstar hcstar
  refine ⟨Creg, hCreg, fun τ hτ Λ hΛ ↦ ?_⟩
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (1 + τ) * Λ := ⟨_, rfl⟩
  have hQ₀ : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨γ₃, hγ₃, HS⟩ := orderFloorRate_le_of_small hCreg hτ hQ₀ (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (1 + τ) * (Creg * (1 + Real.log 3 * Q)) := ⟨_, rfl⟩
  have hτ₁ : 0 < 1 - Real.exp (-τ) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [hτ]))
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = max 1 (Creg * Real.exp (E ^ 2) / (1 - Real.exp (-τ))) := ⟨_, rfl⟩
  have hG₁ : 1 ≤ G := hG ▸ le_max_left ..
  have hG₀ : 0 < G := zero_lt_one.trans_le hG₁
  refine ⟨max 1 ((d : ℝ) ^ (1 / 2 : ℝ) * (d / 2 * Creg * G)), le_max_left .., min γ₁ (min γ₂ γ₃),
    by positivity, ?_⟩
  intro γ hγ hle q hq
  simp only [le_min_iff] at hle
  rw [← hQ] at hq
  have hq₀ : 0 ≤ q := by linarith only [hq.1]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = orderFloorRate Creg τ γ q := ⟨_, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := orderFloorRate_bounds hCreg hτ hγ hq₀ hq.2
  have h₄ := (HS γ hγ hle.2.2 q hq₀ hq.2).2
  have h₀ := (HS γ hγ hle.2.2 q hq₀ hq.2).1
  rw [← hb] at h₁ h₂ h₃ h₄ h₀ ⊢
  rw [← hE] at h₂
  -- the constant of the tail
  have hexp : b ^ 2 / γ ≤ E ^ 2 := by
    rw [div_le_iff₀ hγ]
    have := pow_le_pow_left₀ h₀.le h₂ 2
    rwa [mul_pow, Real.sq_sqrt hγ.le] at this
  have hconst : (d : ℝ) ^ (q / 2) * ((d / 2 * Creg) ^ q * (Creg * Real.exp (b ^ 2 / γ) /
      (1 - Real.exp (-(b ^ 2 / (Creg * γ) - q * b * Real.log 3 / 2))))) ≤
        (max 1 ((d : ℝ) ^ (1 / 2 : ℝ) * (d / 2 * Creg * G))) ^ q := by
    have h₅ : Creg * Real.exp (b ^ 2 / γ) /
        (1 - Real.exp (-(b ^ 2 / (Creg * γ) - q * b * Real.log 3 / 2))) ≤ G ^ q := by
      refine le_trans ?_ (Real.self_le_rpow_of_one_le hG₁ (by linarith only [hq.1] : 1 ≤ q))
      refine le_trans ?_ (hG ▸ le_max_right ..)
      refine div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hC₀.le) hτ₁ ?_
      exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg h₃)) 1
    calc _ ≤ (d : ℝ) ^ (q / 2) * ((d / 2 * Creg) ^ q * G ^ q) := by gcongr
      _ = ((d : ℝ) ^ (1 / 2 : ℝ) * (d / 2 * Creg * G)) ^ q := by
          have h₆ : ((d : ℝ) ^ (1 / 2 : ℝ)) ^ q = (d : ℝ) ^ (q / 2) := by
            rw [← Real.rpow_mul hd₀.le]
            congr 1
            ring
          rw [Real.mul_rpow (x := (d : ℝ) ^ (1 / 2 : ℝ)) (y := d / 2 * Creg * G) (by positivity)
              (by positivity),
            Real.mul_rpow (x := (d / 2 * Creg : ℝ)) (y := G) (by positivity) hG₀.le, h₆]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_max_right ..) hq₀
  have hν : ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (m n : ℤ) (hl : n + 2 ≤ m), structureFn M e' q m n hl ≤
        ENNReal.ofReal ((max 1 ((d : ℝ) ^ (1 / 2 : ℝ) * (d / 2 * Creg * G))) ^ q *
          (3 : ℝ) ^ (b * q * ((m : ℝ) - n))) := fun M hM hrot e' he m n hl ↦ by
    refine (H γ hγ hle.1 q hq.1 b h₁ (by linarith only [h₄]) (by linarith only [h₃, hτ]) M hM hrot e' he
      m n hl).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hconst (by positivity)
  refine fun M hM hrot e' he ↦ ⟨hν M hM hrot e' he, fun N hN ↦ ?_⟩
  have := ivlim_neBot
  have hlim := HL γ hγ hle.2.1 M hM hrot e' he q (by linarith only [hq.1]) N 0 (by omega)
  rw [exexist_inv_congr M e' q (sub_zero N) _ hN] at hlim
  refine le_of_tendsto hlim (Eventually.of_forall fun ν ↦ ?_)
  simpa only [Int.cast_zero, sub_zero] using
    hν { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he N 0 (by omega)

end QuenchedIntermittency
