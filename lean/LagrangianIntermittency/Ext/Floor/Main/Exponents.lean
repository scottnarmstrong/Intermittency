module

public import LagrangianIntermittency.Frozen.Defs.inviscidAnnealedExponent
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import LagrangianIntermittency.Ext.Floor.Main.Regularity
import LagrangianIntermittency.Floor.Exponents.Lower
import LagrangianIntermittency.Floor.Range.Bound

/-! # The regularity lower bounds for the inviscid annealed exponent

Proposition 3.16(c), `sections/06-floor.tex:225`. -/

public section

open MeasureTheory ProbabilityTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- An exponential bound at each sufficiently large depth bounds the inviscid exponent. -/
theorem floorMain_inviscid_le_of_moment (M : ABKModel d) (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (ξ : Vec d) (hξ : vecNorm ξ = 1) {β K : ℝ} (hK : 0 < K)
    (h : ∀ᶠ N : ℕ in atTop,
      haveI := neZero_of_model M
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
        ((3 : ℝ) ^ (-(N : ℤ)) * vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ)) ^ p)
        ∂M.P.toMeasure) ≤ ENNReal.ofReal (K * Real.exp (-β * N * Real.log 3))) :
    (β : EReal) ≤ inviscidAnnealedExponent M hd p hp ξ hξ := by
  have := neZero_of_model M
  let A (N : ℤ) := ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
      ((3 : ℝ) ^ (-N) * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ)) ^ p)
      ∂M.P.toMeasure
  have hβ := lirange_le_liminf 0 A β fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop (N₀ : ℤ)] with m hm
    have hm₀ : (0 : ℤ) ≤ m := (Int.natCast_nonneg N₀).trans hm
    have hcast := Int.toNat_of_nonneg hm₀
    have hm' : N₀ ≤ m.toNat := by exact_mod_cast (hcast.symm ▸ hm)
    have hcastR : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast hcast
    have hA : A m ≤ ENNReal.ofReal (K * Real.exp (-β * (m : ℝ) * Real.log 3)) := calc
      A m = A (m.toNat : ℤ) := congrArg A hcast.symm
      _ ≤ ENNReal.ofReal (K * Real.exp (-β * (m.toNat : ℝ) * Real.log 3)) := hN₀ m.toNat hm'
      _ = _ := by rw [hcastR]
    refine hA.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le))
    simp only [sub_zero]
    have hmR : (0 : ℝ) ≤ m := Int.cast_nonneg hm₀
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hε] : -β ≤ -(β - ε)) hmR) hl3
  let f (k : ℕ) : ℤ := ((k + 2 : ℕ) : ℤ)
  have hf : Tendsto f atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hg := hf.liminf_le_liminf_comp
    (u := fun m : ℤ ↦ -ENNReal.log (A m) * ((((m - 0 : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ))
  exact hβ.trans (by
    simpa only [inviscidAnnealedExponent, Function.comp_def, f, A, sub_zero, Int.cast_natCast] using hg)

/-- The two regularity lower bounds of Proposition 3.16(a) at zero viscosity. -/
theorem floorMain_inviscid_regular_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS γA : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ 0 < γA ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS → γ ≤ γA →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (ξ : Vec d) (hξ : vecNorm ξ = 1),
      (∀ (p : ℝ) (hp : 0 < p), p < 2 / (Creg * γ * Real.log 3) →
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal) ≤
          inviscidAnnealedExponent M hd p hp ξ hξ) ∧
      (∀ (p : ℝ) (hp : 0 < p), (Creg * γ * Real.log 3)⁻¹ ≤ p →
        (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal) ≤ inviscidAnnealedExponent M hd p hp ξ hξ) := by
  obtain ⟨Creg, γSS, γA, hC, hγSS, hγ32, hγA, hcap, H⟩ :=
    floorMain_inviscid_regular_moment d hd cstar hcstar
  refine ⟨Creg, γSS, γA, hC, hγSS, hγ32, hγA, ?_⟩
  intro γ hγ hγle hγAle M hM hrot ξ hξ
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hC
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcap' : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγle) hC₀.le).trans hcap
  have lower (q p δ : ℝ) (hq : 0 < q) (hp : 0 < p) (hqp : q ≤ p)
      (hδ : Creg * Real.sqrt γ ≤ δ) (hδ₁ : δ < 1) (hδq : Creg * Real.log 3 * γ * q / 2 < δ) :
      (((1 - δ) * q : ℝ) : EReal) ≤ inviscidAnnealedExponent M hd p hp ξ hξ := by
    obtain ⟨K, hK, hm⟩ := H γ hγ hγle hγAle M hM hrot ξ hξ q δ hq hδ hδ₁ hδq
    have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact floorMain_inviscid_le_of_moment M hd hp ξ hξ (by positivity)
      ((eventually_ge_atTop 2).mono fun N hN ↦ hm p hqp N hN)
  constructor
  · intro p hp hp₂
    have hs : max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * p / 2) < 1 := by
      refine max_lt (hcap'.trans_lt (by norm_num)) ?_
      rw [lt_div_iff₀ (by positivity)] at hp₂
      linarith only [show p * (Creg * γ * Real.log 3) = Creg * Real.log 3 * γ * p by ring, hp₂]
    have h := lifloor_le_of_forall hp hs fun δ hδ hδ₁ ↦ lower p p δ hp hp le_rfl
      ((le_max_left _ _).trans hδ.le) hδ₁ ((le_max_right _ _).trans_lt hδ)
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [sub_mul, one_mul, max_mul_of_nonneg _ _ hp.le]
    congr 2
    ring
  · intro p hp hpp
    let p₀ := (Creg * γ * Real.log 3)⁻¹
    have hp₀ : 0 < p₀ := by dsimp [p₀]; positivity
    have he : Creg * Real.log 3 * γ * p₀ / 2 = 1 / 2 := by dsimp [p₀]; field_simp
    have h := lifloor_le_of_forall hp₀ (δs := 1 / 2) (by norm_num) fun δ hδ hδ₁ ↦
      lower p₀ p δ hp₀ hp hpp (by linarith only [hcap', hδ]) hδ₁ (he ▸ hδ)
    refine le_trans (le_of_eq ?_) h
    congr 1
    dsimp [p₀]
    field_simp
    norm_num

end LagrangianIntermittency
