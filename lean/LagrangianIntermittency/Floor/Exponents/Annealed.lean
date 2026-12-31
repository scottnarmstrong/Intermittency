module

public import LagrangianIntermittency.Floor.Exponents.Max
public import LagrangianIntermittency.Frozen.Defs.annealedExponent
import LagrangianIntermittency.Floor.Exponents.Lower
import LagrangianIntermittency.Floor.Exponents.Moment
import LagrangianIntermittency.Floor.Exponents.Pow
import LagrangianIntermittency.Floor.Exponents.Scale

/-! # Proposition 3.16 (`sections/06-floor.tex:72-82`)

`lifloor_ann_core`: for `δ ∈ [C_reg √γ, 1)` with `δ > ½ C_reg log 3 γ p`, there is `K > 0` with
`E[I_{m,n}(p;ξ)] ≤ K 3^{-(1-δ)p(m-n)}` for all `m ≥ n + 2` ((e.floor.max) at `α = 1 - δ`, the
exponential moment of `Z_m(1-δ)`). Then `δ ↓ δ_*(p)`, and `p > p₀` from `g ≤ d`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The tail at `α = 1 - δ` in the form `c e^{-aN}`. -/
private theorem lifloor_tail_form' {Creg γ δ : ℝ} (hC : 1 ≤ Creg) (hγ : 0 < γ) (N : ℕ) :
    Creg * Real.exp (-((1 - (1 - δ)) ^ 2 * ((N : ℝ) - Creg)) / (Creg * γ)) =
      Creg * Real.exp (δ ^ 2 / γ) * Real.exp (-(δ ^ 2 / (Creg * γ) * N)) := by
  have h0 : 0 < Creg := zero_lt_one.trans_le hC
  rw [mul_assoc, ← Real.exp_add, sub_sub_cancel]
  congr 2
  field_simp
  ring

/-- **The expectation bound**: for `p > 0` and `δ ∈ [C_reg √γ, 1)` with `δ > ½ C_reg log 3 γ p`,
`E[I_{m,n}(p;ξ)] ≤ K 3^{-(1-δ)p(m-n)}` for every unit `ξ` and every `m ≥ n + 2`. -/
theorem lifloor_ann_core (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS → ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ p δ : ℝ, 0 < p → Creg * Real.sqrt γ ≤ δ → δ < 1 → Creg * Real.log 3 * γ * p / 2 < δ →
    ∃ K : ℝ, 0 < K ∧ ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ m n : ℤ, n + 2 ≤ m →
      ∫⁻ ω, ENNReal.ofReal (cellGradientSum M p m n ξ ω) ∂M.P.toMeasure ≤
        ENNReal.ofReal (K * (3 : ℝ) ^ (-((1 - δ) * p) * ((m : ℝ) - n))) := by
  obtain ⟨Creg, γSS, hC, hγS, hγ32, hcap, H⟩ := lifloor_holder d cstar hc
  refine ⟨Creg, γSS, hC, hγS, hγ32, hcap, fun γ hγ hγγ M hM p δ hp hδ0 hδ1 hδp ↦ ?_⟩
  have hC0 : 0 < Creg := zero_lt_one.trans_le hC
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδpos : 0 < δ := by
    have : 0 < Creg * Real.log 3 * γ * p / 2 := by positivity
    linarith
  have hαC : 1 - δ ≤ 1 - Creg * Real.sqrt γ := by linarith
  have hα : 0 < 1 - δ := by linarith
  have hd0 : (0 : ℝ) < d / 2 * Creg := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hlam : p * δ * Real.log 3 / 2 < δ ^ 2 / (Creg * γ) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hδp hδpos]
  set Kmom : ℝ := Creg * Real.exp (δ ^ 2 / γ) /
    (1 - Real.exp (-(δ ^ 2 / (Creg * γ) - p * δ * Real.log 3 / 2))) with hKmom
  have hKmom0 : 0 < Kmom := by
    have : Real.exp (-(δ ^ 2 / (Creg * γ) - p * δ * Real.log 3 / 2)) < 1 := by
      simpa using Real.exp_lt_exp.2 (neg_neg_of_pos (sub_pos.2 hlam))
    exact div_pos (by positivity) (by linarith)
  refine ⟨(d / 2 * Creg) ^ p * Kmom, by positivity, fun ξ hξ m n hnm ↦ ?_⟩
  obtain ⟨Z, hZm, hZt, hZmax⟩ := H γ hγγ M hM m (1 - δ) hα hαC
  have hmom := lifloor_expMoment M.P.toMeasure hZm (c := Creg * Real.exp (δ ^ 2 / γ))
    (a := δ ^ 2 / (Creg * γ)) (lam := p * δ * Real.log 3 / 2) (by positivity) hlam fun N ↦ by
      rw [← lifloor_tail_form' hC hγ N]; exact hZt N
  set K1 : ℝ := (d / 2 * Creg) ^ p * (3 : ℝ) ^ (-((1 - δ) * p) * ((m : ℝ) - n)) with hK1d
  have hK1 : 0 ≤ K1 := by positivity
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (cellGradientSum M p m n ξ ω) ≤
      ENNReal.ofReal K1 * ENNReal.ofReal (Real.exp (p * δ * Real.log 3 / 2 * Z ω)) := by
    filter_upwards [hZmax] with ω hω
    have hb := hω ξ n hnm
    rw [sub_sub_cancel, hξ, mul_one] at hb
    have hg0 : 0 ≤ lifaceGradMax M m n ξ ω := Real.iSup_nonneg fun _ ↦ by
      have := neZero_of_model M
      exact mul_nonneg (by positivity) (vecNorm_nonneg _)
    rw [← ENNReal.ofReal_mul hK1]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (liface_sum_le_max M hp hnm ξ ω).trans
      ((Real.rpow_le_rpow hg0 hb hp.le).trans (le_of_eq ?_))
    rw [lifloor_pow_eq hd0.le δ _ p, hK1d]
  calc ∫⁻ ω, ENNReal.ofReal (cellGradientSum M p m n ξ ω) ∂M.P.toMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal K1 * ENNReal.ofReal (Real.exp (p * δ * Real.log 3 / 2 * Z ω))
        ∂M.P.toMeasure := lintegral_mono_ae hae
    _ = ENNReal.ofReal K1 * ∫⁻ ω, ENNReal.ofReal (Real.exp (p * δ * Real.log 3 / 2 * Z ω))
        ∂M.P.toMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K1 * ENNReal.ofReal Kmom := mul_le_mul' le_rfl hmom
    _ = _ := by rw [← ENNReal.ofReal_mul hK1, hK1d]; congr 1; ring

/-- **Proposition 3.16**: lower bounds for `ζ^ann_p(n; ξ)`. -/
theorem lifloor_annealed (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n : ℤ,
      (∀ p : ℝ, 0 < p → p < 2 / (Creg * γ * Real.log 3) →
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal) ≤
          annealedExponent M p n ξ) ∧
      (∀ p : ℝ, (Creg * γ * Real.log 3)⁻¹ ≤ p →
        (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal) ≤ annealedExponent M p n ξ) := by
  obtain ⟨Creg, γSS, hC, hγS, hγ32, hcap, core⟩ := lifloor_ann_core d cstar hc
  refine ⟨Creg, γSS, hC, hγS, hγ32, fun γ hγ hγγ M hM ξ hξ n ↦ ?_⟩
  have hC0 : 0 < Creg := zero_lt_one.trans_le hC
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcap' : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγγ) hC0.le).trans hcap
  have lower : ∀ p₀ p δ : ℝ, 0 < p₀ → p₀ ≤ p → Creg * Real.sqrt γ ≤ δ → δ < 1 →
      Creg * Real.log 3 * γ * p₀ / 2 < δ →
      (((1 - δ) * p₀ : ℝ) : EReal) ≤ annealedExponent M p n ξ := by
    intro p₀ p δ hp₀ hpp hδ0 hδ1 hδp
    obtain ⟨K, hK, hb⟩ := core γ hγ hγγ M hM p₀ δ hp₀ hδ0 hδ1 hδp
    have hD : (0 : ℝ) < (d : ℝ) ^ (p - p₀) * K := by
      have : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
      positivity
    refine lifloor_le_liminf n _ (fun _ ↦ Real.log ((d : ℝ) ^ (p - p₀) * K)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      have h1 : ∫⁻ ω, ENNReal.ofReal (cellGradientSum M p m n ξ ω) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((d : ℝ) ^ (p - p₀) * K * (3 : ℝ) ^ (0 : ℝ) *
            (3 : ℝ) ^ (-((1 - δ) * p₀) * ((m : ℝ) - n))) := by
        rw [Real.rpow_zero, mul_one, mul_assoc, ENNReal.ofReal_mul (by positivity)]
        calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p - p₀)) *
              ENNReal.ofReal (cellGradientSum M p₀ m n ξ ω) ∂M.P.toMeasure := by
              refine lintegral_mono fun ω ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (lifloor_sum_le_of_le M hp₀ hpp hm hξ ω)
          _ = ENNReal.ofReal ((d : ℝ) ^ (p - p₀)) *
              ∫⁻ ω, ENNReal.ofReal (cellGradientSum M p₀ m n ξ ω) ∂M.P.toMeasure :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := mul_le_mul' le_rfl (hb ξ hξ m n hm)
      refine (lifloor_log_le hD h1).trans (le_of_eq ?_)
      congr 1
      push_cast
      ring
    · intro ε hε
      simpa using lifloor_error_le (Real.log ((d : ℝ) ^ (p - p₀) * K)) 0 le_rfl n (fun _ ↦ 0)
        (fun δ' hδ' ↦ (eventually_ge_atTop (0 : ℤ)).mono fun m hm ↦ by
          have : (0 : ℝ) ≤ m := by exact_mod_cast hm
          show (0 : ℝ) ≤ δ' * m
          positivity) ε hε
  refine ⟨fun p hp hp2 ↦ ?_, fun p hp ↦ ?_⟩
  · have hlt : Creg * Real.log 3 * γ * p / 2 < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hp2
      linarith
    have hs : max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * p / 2) < 1 :=
      max_lt (by linarith) hlt
    have h := lifloor_le_of_forall hp hs fun δ hδ1 hδ2 ↦ lower p p δ hp le_rfl
      ((le_max_left _ _).trans hδ1.le) hδ2 ((le_max_right _ _).trans_lt hδ1)
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [sub_mul, one_mul, max_mul_of_nonneg _ _ hp.le]
    congr 2
    ring
  · have hp₀ : 0 < (Creg * γ * Real.log 3)⁻¹ := by positivity
    have h := lifloor_le_of_forall hp₀ (δs := 1 / 2) (by norm_num) fun δ hδ1 hδ2 ↦
      lower _ p δ hp₀ hp (by linarith) hδ2 (by
        have : Creg * Real.log 3 * γ * (Creg * γ * Real.log 3)⁻¹ / 2 = 1 / 2 := by
          field_simp
        linarith)
    refine le_trans (le_of_eq ?_) h
    congr 1
    field_simp
    norm_num

end LagrangianIntermittency
