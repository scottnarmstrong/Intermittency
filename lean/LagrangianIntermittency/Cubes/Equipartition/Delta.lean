module

public import LagrangianIntermittency.Cubes.Equipartition.Cells
import LagrangianIntermittency.Frozen.cubeError_eighth_moment_le
import LagrangianIntermittency.Cubes.Equipartition.Moment
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The `L²(ℙ)` norm of `Δ` (`03-cubes.tex:46-47`)

By Lemma 4.1(d) with `r = 2` and `r = 4`, `‖ℰ(V)‖₂ ≤ C √γ` and `‖ℰ(V)²‖₂ = ‖ℰ(V)‖₄² ≤ C γ` for
`V = □_m` and each cell `P`, whence `‖Δ‖₂ ≤ |χ - 1| + (N + 1) C √γ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

variable {d : ℕ}

theorem liequi_delta_L2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n m : ℤ, n ≤ m →
      AEMeasurable (fun ω ↦ liequiDelta M m n ω) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ liequiDelta M m n ω) 2 M.P.toMeasure ≤ ENNReal.ofReal
        (|sigmaBar M n / sigmaBar M m - 1| + ((Nat.card (cellIndex d n m) : ℝ) + 1) * (C * Real.sqrt γ)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, -, hmom⟩ := cubeError_eighth_moment_le d hd cstar hcstar
  refine ⟨4 * C₀ + 8 * C₀ ^ 2, min (c₀ / 4) 1, by positivity, by positivity,
    fun γ hγ hγc M hM hRot n m hnm ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have := (finite_cellIndex d n m).fintype
  have hγ1 : γ ≤ 1 := hγc.trans (min_le_right _ _)
  have hγc0 : γ ≤ c₀ / 4 := hγc.trans (min_le_left _ _)
  -- the moment bounds at `r = 2` and `r = 4`
  have hE (z : Vec d) (k : ℤ) (hk : k ≤ m) : AEMeasurable (fun ω ↦ cubeError M m z k (1 / 8) ω)
        M.P.toMeasure ∧
      eLpNorm (fun ω ↦ cubeError M m z k (1 / 8) ω) 2 M.P.toMeasure ≤
        ENNReal.ofReal (C₀ * Real.sqrt (2 * γ)) ∧
      eLpNorm (fun ω ↦ cubeError M m z k (1 / 8) ω) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C₀ * Real.sqrt (4 * γ)) := by
    have h2 := hmom γ hγ (by linarith) M hM hRot m z k hk 2 (by norm_num)
      (by rw [le_div_iff₀ hγ]; linarith)
    have h4 := hmom γ hγ (by linarith) M hM hRot m z k hk 4 (by norm_num)
      (by rw [le_div_iff₀ hγ]; linarith)
    refine ⟨h2.1, ?_, ?_⟩
    · simpa using h2.2
    · simpa using h4.2
  set P := M.P.toMeasure with hP
  set a := C₀ * Real.sqrt (2 * γ) with ha
  set b := C₀ * Real.sqrt (4 * γ) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set B := 2 * Real.sqrt 2 * a + 2 * b ^ 2 with hB
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hq (z : Vec d) (k : ℤ) (hk : k ≤ m) (α : ℝ) (hα : 0 ≤ α) (hαB : α ≤ 2 * Real.sqrt 2) :
      eLpNorm (fun ω ↦ α * cubeError M m z k (1 / 8) ω + 2 * cubeError M m z k (1 / 8) ω ^ 2) 2 P ≤
        ENNReal.ofReal B := by
    obtain ⟨hm, h2, h4⟩ := hE z k hk
    refine (liequi_L2_quad hm.aestronglyMeasurable (fun ω ↦ liequi_cubeError_nonneg M m z k ω)
      ha0 hb0 h2 h4 hα (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  have hfun : (fun ω ↦ liequiDelta M m n ω) =
      (fun _ ↦ |sigmaBar M n / sigmaBar M m - 1|) +
      (fun ω ↦ 2 * Real.sqrt 2 * cubeError M m 0 m (1 / 8) ω + 2 * cubeError M m 0 m (1 / 8) ω ^ 2) +
      ∑ z : cellIndex d n m, (fun ω ↦ Real.sqrt 2 * cubeError M m (latticePt n z) n (1 / 8) ω +
        2 * cubeError M m (latticePt n z) n (1 / 8) ω ^ 2) := by
    funext ω
    simp only [liequiDelta, finsum_eq_sum_of_fintype, Pi.add_apply, Finset.sum_apply]
    ring
  refine ⟨?_, ?_⟩
  · rw [hfun]
    refine (aemeasurable_const.add ?_).add ?_
    · exact (aemeasurable_const.mul (hE 0 m le_rfl).1).add (((hE 0 m le_rfl).1.pow_const 2).const_mul 2)
    · rw [show (∑ z : cellIndex d n m, fun ω ↦ Real.sqrt 2 * cubeError M m (latticePt n z) n (1 / 8) ω +
        2 * cubeError M m (latticePt n z) n (1 / 8) ω ^ 2) = fun ω ↦ ∑ z : cellIndex d n m,
        (Real.sqrt 2 * cubeError M m (latticePt n z) n (1 / 8) ω +
        2 * cubeError M m (latticePt n z) n (1 / 8) ω ^ 2) from funext fun ω ↦ by simp]
      exact Finset.aemeasurable_fun_sum _ fun z _ ↦
        (aemeasurable_const.mul (hE (latticePt n z) n hnm).1).add
          (((hE (latticePt n z) n hnm).1.pow_const 2).const_mul 2)
  · rw [hfun]
    have h1 : eLpNorm (fun _ : ℤ → ShellField d ↦ |sigmaBar M n / sigmaBar M m - 1|) 2 P =
        ENNReal.ofReal |sigmaBar M n / sigmaBar M m - 1| := by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P)]
      simp [Real.enorm_eq_ofReal (abs_nonneg _)]
    have h2 := hq 0 m le_rfl (2 * Real.sqrt 2) (by positivity) le_rfl
    have h3 : eLpNorm (∑ z : cellIndex d n m, fun ω ↦ Real.sqrt 2 *
        cubeError M m (latticePt n z) n (1 / 8) ω +
        2 * cubeError M m (latticePt n z) n (1 / 8) ω ^ 2) 2 P ≤
        (Fintype.card (cellIndex d n m) : ℝ≥0∞) * ENNReal.ofReal B := by
      refine (eLpNorm_sum_le (by norm_num)).trans ?_
      refine (Finset.sum_le_sum fun z _ ↦ hq _ n hnm (Real.sqrt 2) hs2 (by linarith)).trans ?_
      simp
    refine le_trans (eLpNorm_add_le (by norm_num)) ?_
    refine le_trans (add_le_add (eLpNorm_add_le (by norm_num)) h3) ?_
    rw [h1]
    refine le_trans (add_le_add (add_le_add_right h2 _) le_rfl) ?_
    have hNB : (Fintype.card (cellIndex d n m) : ℝ≥0∞) * ENNReal.ofReal B =
        ENNReal.ofReal (Fintype.card (cellIndex d n m) * B) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hB0 : 0 ≤ B := by positivity
    have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hs1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
    have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hBle : B ≤ (4 * C₀ + 8 * C₀ ^ 2) * Real.sqrt γ := by
      have e1 : Real.sqrt (2 * γ) = Real.sqrt 2 * Real.sqrt γ := Real.sqrt_mul (by norm_num) γ
      have e2 : b ^ 2 = C₀ ^ 2 * (4 * γ) := by
        rw [hb, mul_pow, Real.sq_sqrt (by positivity)]
      have e3 : 2 * Real.sqrt 2 * a = 4 * C₀ * Real.sqrt γ := by
        rw [ha, e1]; linear_combination (2 * C₀ * Real.sqrt γ) * hss
      rw [hB, e3, e2]
      have : γ ≤ Real.sqrt γ := by nlinarith [Real.sqrt_nonneg γ]
      nlinarith [sq_nonneg C₀]
    rw [hNB, ← ENNReal.ofReal_add (abs_nonneg _) hB0, ← ENNReal.ofReal_add (by positivity)
      (by positivity), Nat.card_eq_fintype_card]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (cellIndex d n m))]

end LagrangianIntermittency
