module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import QuenchedIntermittency.Ext.UpdB.Extended.Range
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.InviscidScale
import QuenchedIntermittency.Ext.UpdB.Extended.Root
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.CellPower
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.Main
import QuenchedIntermittency.Zero.Limits.Bridge

/-! # The lower profile

Step 6 of the proof of the order theorem, Section 11 (`sections/12-order.tex:263–408`): the inequality
between the scales at zero viscosity is `OrderLowerFinal.exists_inviscid_scale_le`; the exponent exists by
Step 4, it is bounded above by Step 5, and below by the inequality with `s = M - 2` (Step 6i).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

private theorem tendsto_rate (A a : ℝ) :
    Tendsto (fun k : ℕ ↦ A / ((k : ℝ) + 2) + a) atTop (𝓝 a) := by
  have h : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using (h.const_div_atTop A).add_const a

/-- A lower bound of the logarithmic rate. -/
private theorem le_rate {z : ℕ → ℝ} {c a x : ℝ} (hc : 0 < c)
    (h : ∀ k : ℕ, c * (3 : ℝ) ^ (a * (k : ℝ)) ≤ z k)
    (hx : Tendsto (fun k : ℕ ↦ Real.logb 3 (z k) / ((k : ℝ) + 2)) atTop (𝓝 x)) : a ≤ x := by
  refine le_of_tendsto_of_tendsto (tendsto_rate (Real.logb 3 c - 2 * a) a) hx (.of_forall fun k ↦ ?_)
  have h2 : (0 : ℝ) < k + 2 := by positivity
  have h1 := Real.logb_le_logb_of_le (b := 3) (by norm_num) (by positivity) (h k)
  rw [Real.logb_mul hc.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at h1
  change (Real.logb 3 c - 2 * a) / ((k : ℝ) + 2) + a ≤ Real.logb 3 (z k) / ((k : ℝ) + 2)
  rw [div_add' _ _ _ h2.ne']
  exact div_le_div_of_nonneg_right (by linarith only [h1]) h2.le

/-- An upper bound of the logarithmic rate, from `le_rate` for the inverses. -/
private theorem rate_le {z : ℕ → ℝ} {c a x : ℝ} (hc : 0 < c) (hz : ∀ k, 0 < z k)
    (h : ∀ k : ℕ, z k ≤ c * (3 : ℝ) ^ (a * ((k : ℝ) + 2)))
    (hx : Tendsto (fun k : ℕ ↦ Real.logb 3 (z k) / ((k : ℝ) + 2)) atTop (𝓝 x)) : x ≤ a := by
  refine neg_le_neg_iff.1 (le_rate (z := fun k ↦ (z k)⁻¹) (c := (c * 3 ^ (a * 2))⁻¹) (by positivity)
    (fun k ↦ ?_) (hx.neg.congr fun k ↦ by rw [Real.logb_inv, neg_div]))
  rw [neg_mul, Real.rpow_neg (by norm_num), ← mul_inv, mul_assoc, ← Real.rpow_add (by norm_num),
    show a * 2 + a * (k : ℝ) = a * ((k : ℝ) + 2) by ring]
  exact inv_anti₀ (hz k) (h k)

/-- The threshold of the orders. -/
private theorem exists_order_threshold {Λ₀ Λ₁ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ₁ : 0 < Λ₁) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → 2 ≤ Λ₀ * γ ^ (-(1 / 2 : ℝ)) ∧
      Λ₁ * γ ^ (-(1 / 2 : ℝ)) ≤ γ ^ (-(3 / 4 : ℝ)) := by
  refine ⟨min 1 (min ((Λ₀ / 2) ^ 2) (Λ₁⁻¹ ^ 4)), by positivity, min_le_left .., fun γ hγ hle ↦ ⟨?_, ?_⟩⟩
  · exact OrderMoment.two_le_order hΛ₀ hγ (hle.trans ((min_le_right ..).trans (min_le_left ..)))
  · have h1 : γ ^ (1 / 4 : ℝ) ≤ Λ₁⁻¹ := by
      refine (Real.rpow_le_rpow hγ.le (hle.trans ((min_le_right ..).trans (min_le_right ..)))
        (by norm_num)).trans_eq ?_
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
    have h2 : Λ₁ * γ ^ (1 / 4 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hΛ₁.le
      rwa [mul_inv_cancel₀ hΛ₁.ne'] at this
    have h3 : γ ^ (-(1 / 2 : ℝ)) = γ ^ (1 / 4 : ℝ) * γ ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hγ]; norm_num
    rw [h3, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) h2

/-- Step 6 of the proof of Theorem 3.19 (`12-order.tex:263–408`): the lower profile. For `0 < Λ₀ < Λ₁` and
`ε ∈ (0, 1/2)` there are `c_− ∈ (0, 1]` and `γ_lo > 0` with `Λ₀γ_lo^{−1/2} ≥ 2` and
`Λ₁γ_lo^{−1/2} ≤ γ_lo^{−3/4}` such that for `γ ≤ γ_lo` and every law (cell moments of `𝒮⁰_p` integrable),
every `λ ∈ [Λ₀, Λ₁]`, `p = λγ^{−1/2}`: `c_−^p 3^{(1−ε)Υ(λ)s} 𝒮⁰_p(M − s) ≤ 𝒮⁰_p(M)` for all `M ≥ 2`,
`0 ≤ s ≤ M − 2` and unit `e′`; the exponent `ξ_p` exists, and every value of it lies in
`[(1−ε)Υ(λ), (1+ε)Υ(λ)]`. -/
theorem structureFn_lower_profile (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ Λ₀ Λ₁ : ℝ, 0 < Λ₀ → Λ₀ < Λ₁ → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ cm : ℝ, 0 < cm ∧ cm ≤ 1 ∧ ∃ γlo : ℝ, 0 < γlo ∧ 2 ≤ Λ₀ * γlo ^ (-(1 / 2 : ℝ)) ∧
      Λ₁ * γlo ^ (-(1 / 2 : ℝ)) ≤ γlo ^ (-(3 / 4 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γlo →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      (∀ (p : ℝ), 2 ≤ p → ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∀ t ∈ Set.Icc Λ₀ Λ₁,
        let p : ℝ := t * γ ^ (-(1 / 2 : ℝ))
        let ρ := ShellField.zeroShellLaw M.P
        have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
        let Υ : ℝ := strainProfile cstar ρ hρ t
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (Mi : ℤ) (hM : 2 ≤ Mi) (s : ℤ), 0 ≤ s →
          ∀ hs : s ≤ Mi - 2,
            ENNReal.ofReal (cm ^ p * (3 : ℝ) ^ ((1 - ε) * Υ * s)) *
                inviscidStructureFn M e' p (Mi - s) (by omega) ≤
              inviscidStructureFn M e' p Mi hM) ∧
        (∃ x : ℝ, IsInviscidExponent M p x) ∧
        ∀ x : ℝ, IsInviscidExponent M p x → (1 - ε) * Υ ≤ x ∧ x ≤ (1 + ε) * Υ := by
  have : NeZero d := ⟨by omega⟩
  intro Λ₀ Λ₁ hΛ₀ hΛ ε hε hε₁
  have hΛ₁ : 0 < Λ₁ := hΛ₀.trans hΛ
  obtain ⟨c, hc, hc1, γ₁, hγ₁, hscale⟩ := OrderLowerFinal.exists_inviscid_scale_le d hd cstar hcstar hΛ₀
    hΛ.le hε (by linarith only [hε₁])
  obtain ⟨Cp, hCp, γ₂, hγ₂, -, hupper⟩ := structureFn_upper_profile d hd cstar hcstar ε hε hε₁ Λ₀ Λ₁ hΛ₀ hΛ.le
  obtain ⟨_, -, hrange⟩ := inviscidExponent_extended_range d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hrange⟩ := hrange (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨γ₄, hγ₄, hroot⟩ := orderRoot_bounds d hd cstar hcstar (δ := 1 / 4) (by norm_num)
  obtain ⟨γ₅, hγ₅, -, horder⟩ := exists_order_threshold hΛ₀ hΛ₁
  have hγlo : 0 < min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)) := by positivity
  refine ⟨c, hc, hc1, min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)), hγlo, ?_, ?_, ?_⟩
  · exact (horder _ hγlo ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))).1
  · exact (horder _ hγlo ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))).2
  intro γ hγ hle M hM hRot
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4, hle5⟩ := hle
  obtain ⟨hint, -, hupper⟩ := hupper γ hγ hle2 M hM hRot
  refine ⟨hint, ?_⟩
  intro t ht p ρ hρ Υ
  have hγ0 : 0 ≤ γ ^ (-(1 / 2 : ℝ)) := by positivity
  have hp2 : 2 ≤ p := (horder γ hγ hle5).1.trans (mul_le_mul_of_nonneg_right ht.1 hγ0)
  have hp3 : p ≤ γ ^ (-(3 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_right ht.2 hγ0).trans (horder γ hγ hle5).2
  have hpR : p ∈ Set.Icc 2 (γ ^ (-1 + 1 / 4 : ℝ)) := ⟨hp2, hp3.trans_eq (by norm_num)⟩
  have hpe : t / Real.sqrt γ = p := by
    change _ = t * γ ^ (-(1 / 2 : ℝ))
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hscale := hscale γ M hle1 hM hRot hρ t ht
  simp only [hpe] at hscale
  have hfin (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (N : ℤ) (hN : 2 ≤ N) :
      inviscidStructureFn M e' p N hN < ⊤ := ((hupper t ht e' he').2 N hN).trans_lt ENNReal.ofReal_lt_top
  have hmain := fun e' he' ↦ hscale hp2 hp3 e' he' (hfin e' he')
  refine ⟨hmain, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨ξ, hξ, -⟩ := ((hrange γ hγ hle3).2 M hM hRot).2
    exact ⟨ξ p, (hξ p hpR (ξ p)).2 rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 :=
    ⟨Pi.single 0 1, by simp [Book.Ch02.vecNorm]⟩
  have hrate := Zero.qizero_tendsto_real_of_logRate (hx e' he')
  obtain ⟨_, -, hroot⟩ := hroot γ hγ hle4 p hpR
  obtain ⟨hseq, -, hlow, -⟩ := hroot M hM hRot e' he'
  have hpos (N : ℤ) (hN : 2 ≤ N) : 0 < inviscidStructureFn M e' p N hN := by
    rw [exexistSeq_eq M e' p (n := N.toNat) hN (by omega), hseq]
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hlow _)) _)
  have hposr (N : ℤ) (hN : 2 ≤ N) : 0 < (inviscidStructureFn M e' p N hN).toReal :=
    ENNReal.toReal_pos (hpos N hN).ne' (hfin e' he' N hN).ne
  constructor
  · refine le_rate (c := c ^ p * (inviscidStructureFn M e' p 2 le_rfl).toReal)
      (mul_pos (by positivity) (hposr 2 le_rfl)) (fun k ↦ ?_) hrate
    have h1 := hmain e' he' ((k : ℤ) + 2) (by omega) k (by omega) (by omega)
    rw [exexist_inv_congr M e' p (show (k : ℤ) + 2 - k = 2 by ring) _ le_rfl] at h1
    have h2 := ENNReal.toReal_mono (hfin e' he' _ _).ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Int.cast_natCast] at h2
    exact (le_of_eq (by ring)).trans h2
  · refine rate_le (c := Cp ^ p) (by positivity) (fun k ↦ hposr _ (by omega)) (fun k ↦ ?_) hrate
    have h1 := (hupper t ht e' he').2 ((k : ℤ) + 2) (by omega)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    push_cast at h2
    exact h2

end

end QuenchedIntermittency
