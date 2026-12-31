module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating a local Taylor expansion with moment bounds -/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos.Lengths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_mul_le_sqrt {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (h₁ : ∀ ω, 0 ≤ f ω) (h₂ : ∀ ω, 0 ≤ g ω) :
    (∫ ω, f ω * g ω ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hh (ae_of_all _ h₁) (ae_of_all _ h₂)
    (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using H

private theorem abs_integral_le_of_abs_le {f g : Ω → ℝ}
    (hg : Integrable g P) (hf : AEStronglyMeasurable f P)
    (h : ∀ ω, |f ω| ≤ g ω) : |∫ ω, f ω ∂P| ≤ ∫ ω, g ω ∂P := by
  have hI : Integrable f P := hg.mono' hf (ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs] using h ω)
  exact (abs_integral_le_integral_abs (f := f)).trans (integral_mono hI.abs hg h)

private theorem integral_sq_le_of_abs_le {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (h : ∀ ω, |f ω| ≤ g ω) :
    (∫ ω, f ω ^ 2 ∂P) ≤ ∫ ω, g ω ^ 2 ∂P :=
  integral_mono hf.integrable_sq hg.integrable_sq fun ω => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h ω) 2

/-- Integrate a cubic Taylor bound, controlling the complement of the Taylor
neighborhood by the sixth moment and Cauchy–Schwarz. Also replace the quadratic
term by that of a first-order approximation. -/
theorem exists_integral_quadratic_remainder_le [IsProbabilityMeasure P]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V]
    (f ρ : V → ℝ) (L : V →L[ℝ] ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ)
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hlocal : ∀ x, ρ x < ε → |f x - 1 - L x - B x x| ≤ K * ρ x ^ 3)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ} (_hτ : 0 ≤ τ) (_hτ₁ : τ ≤ 1) {X Y : Ω → V}
      {s : Ω → ℝ},
      let r := ρ ∘ X
      AEMeasurable X P → AEMeasurable Y P →
      (∀ ω, ‖X ω‖ ≤ r ω) → (∀ ω, ‖X ω - Y ω‖ ≤ s ω) →
      MemLp (f ∘ X) 2 P → (∫ ω, f (X ω) ^ 2 ∂P) ≤ M →
      MemLp r 2 P → (∫ ω, r ω ^ 2 ∂P) ≤ M * τ ^ 2 →
      MemLp (fun ω => r ω ^ 2) 2 P → (∫ ω, r ω ^ 4 ∂P) ≤ M →
      MemLp (fun ω => r ω ^ 3) 2 P → (∫ ω, r ω ^ 6 ∂P) ≤ M * τ ^ 6 →
      MemLp s 2 P → (∫ ω, s ω ^ 2 ∂P) ≤ M * τ ^ 4 →
      (∫ ω, L (X ω) ∂P) = 0 →
      Integrable (fun ω => B (Y ω) (Y ω)) P ∧
        |(∫ ω, f (X ω) ∂P) - 1 - (∫ ω, B (Y ω) (Y ω) ∂P)| ≤ C * τ ^ 3 := by
  let D := 4 * (M + 1 + ‖L‖ ^ 2 * M + ‖B‖ ^ 2 * M)
  let C := (K + ε⁻¹ ^ 3 * Real.sqrt D) * Real.sqrt M + 3 * ‖B‖ * M
  refine ⟨C, by positivity, ?_⟩
  intro τ hτ hτ₁ X Y s r hX hY hr hs hf hfM hr₂ hr₂M hr₄ hr₄M hr₆ hr₆M hs₂ hs₂M hmean
  let E := fun ω => f (X ω) - 1 - L (X ω) - B (X ω) (X ω)
  have hr₀ (ω : Ω) : 0 ≤ r ω := (norm_nonneg _).trans (hr ω)
  have hs₀ (ω : Ω) : 0 ≤ s ω := (norm_nonneg _).trans (hs ω)
  have hL (ω : Ω) : |L (X ω)| ≤ ‖L‖ * r ω := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hr ω) (norm_nonneg _))
  have hB (x y : V) : |B x y| ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((B x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
  have hBX (ω : Ω) : |B (X ω) (X ω)| ≤ ‖B‖ * r ω ^ 2 := by
    refine (hB _ _).trans ?_
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hr ω) (hr ω) (norm_nonneg _) (hr₀ _)) (norm_nonneg B)
  have hLm : MemLp (fun ω => L (X ω)) 2 P :=
    (hr₂.const_mul ‖L‖).mono' (L.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hL ω)
  have hBm : MemLp (fun ω => B (X ω) (X ω)) 2 P :=
    (hr₄.const_mul ‖B‖).mono'
      ((B.continuous₂.comp (continuous_id.prodMk continuous_id)).measurable.comp_aemeasurable
        hX).aestronglyMeasurable (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hBX ω)
  have hE : MemLp E 2 P := ((hf.sub (memLp_const (1 : ℝ))).sub hLm).sub hBm
  have hLsq := integral_sq_le_of_abs_le hLm (hr₂.const_mul ‖L‖) hL
  have hBsq := integral_sq_le_of_abs_le hBm (hr₄.const_mul ‖B‖) hBX
  simp only [mul_pow, integral_const_mul, ← pow_mul] at hLsq hBsq
  have hLbound : (∫ ω, L (X ω) ^ 2 ∂P) ≤ ‖L‖ ^ 2 * M :=
    hLsq.trans (mul_le_mul_of_nonneg_left (hr₂M.trans (mul_le_of_le_one_right hM
      (pow_le_one₀ hτ hτ₁))) (sq_nonneg _))
  have hBbound : (∫ ω, B (X ω) (X ω) ^ 2 ∂P) ≤ ‖B‖ ^ 2 * M :=
    hBsq.trans (mul_le_mul_of_nonneg_left hr₄M (sq_nonneg _))
  have hEsq : (∫ ω, E ω ^ 2 ∂P) ≤ D := by
    have H (ω : Ω) :
        E ω ^ 2 ≤ 4 * ((f (X ω) ^ 2 + 1) + L (X ω) ^ 2 + B (X ω) (X ω) ^ 2) := by
      dsimp only [E]
      nlinarith only [sq_nonneg (f (X ω) + 1), sq_nonneg (f (X ω) + L (X ω)),
        sq_nonneg (f (X ω) + B (X ω) (X ω)), sq_nonneg (1 - L (X ω)),
        sq_nonneg (1 - B (X ω) (X ω)), sq_nonneg (L (X ω) - B (X ω) (X ω))]
    have hfi : Integrable (fun ω => f (X ω) ^ 2) P := hf.integrable_sq
    have hI₀ : Integrable (fun ω => f (X ω) ^ 2 + 1) P := hfi.add (integrable_const _)
    have hI₁ : Integrable (fun ω => f (X ω) ^ 2 + 1 + L (X ω) ^ 2) P :=
      hI₀.add hLm.integrable_sq
    have hI : Integrable (fun ω => f (X ω) ^ 2 + 1 + L (X ω) ^ 2 + B (X ω) (X ω) ^ 2) P :=
      hI₁.add hBm.integrable_sq
    refine (integral_mono hE.integrable_sq (hI.const_mul 4) H).trans ?_
    rw [integral_const_mul, integral_add hI₁ hBm.integrable_sq]
    rw [integral_add hI₀ hLm.integrable_sq, integral_add hfi (integrable_const _),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp only [D]
    linarith only [hfM, hLbound, hBbound]
  have hrthree : (∫ ω, r ω ^ 3 ∂P) ≤ Real.sqrt M * τ ^ 3 := by
    have H := integral_mul_le_sqrt hr₆ (memLp_const (1 : ℝ)) (fun ω => pow_nonneg (hr₀ ω) _) (fun _ => zero_le_one)
    rw [show (fun ω => (r ω ^ 3) ^ 2) = (fun ω => r ω ^ 6) from funext fun ω => by ring] at H
    simp only [mul_one, one_pow, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, Real.sqrt_one] at H
    exact H.trans ((Real.sqrt_le_sqrt hr₆M).trans_eq (by
      rw [Real.sqrt_mul hM, show τ ^ 6 = (τ ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hτ _)]))
  have htail : (∫ ω, |E ω| * r ω ^ 3 ∂P) ≤ Real.sqrt D * (Real.sqrt M * τ ^ 3) := by
    have H : (∫ ω, |E ω| * r ω ^ 3 ∂P) ≤
        Real.sqrt (∫ ω, |E ω| ^ 2 ∂P) * Real.sqrt (∫ ω, (r ω ^ 3) ^ 2 ∂P) :=
      integral_mul_le_sqrt hE.abs hr₆ (fun _ => abs_nonneg _) (fun ω => pow_nonneg (hr₀ ω) _)
    simp only [sq_abs, ← pow_mul] at H
    refine H.trans (mul_le_mul (Real.sqrt_le_sqrt hEsq) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact (Real.sqrt_le_sqrt hr₆M).trans_eq (by
      rw [Real.sqrt_mul hM, show τ ^ 6 = (τ ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hτ _)])
  have hEabs : |∫ ω, E ω ∂P| ≤ (K + ε⁻¹ ^ 3 * Real.sqrt D) * Real.sqrt M * τ ^ 3 := by
    have hprod : Integrable (fun ω => |E ω| * r ω ^ 3) P := hE.abs.integrable_mul hr₆
    have hthree : Integrable (fun ω => r ω ^ 3) P := hr₆.integrable (by norm_num)
    have hI : Integrable (fun ω => K * r ω ^ 3 + ε⁻¹ ^ 3 * (|E ω| * r ω ^ 3)) P :=
      (hthree.const_mul K).add (hprod.const_mul _)
    refine (abs_integral_le_of_abs_le hI hE.aestronglyMeasurable fun ω => ?_).trans ?_
    · by_cases h : r ω < ε
      · exact (hlocal (X ω) h).trans (le_add_of_nonneg_right
          (mul_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _) (mul_nonneg (abs_nonneg _) (pow_nonneg (hr₀ ω) _))))
      · have ht : 1 ≤ (ε⁻¹ * r ω) ^ 3 := one_le_pow₀ (by
          rw [inv_mul_eq_div, le_div_iff₀ hε, one_mul]
          exact le_of_not_gt h)
        have HB := le_mul_of_one_le_right (abs_nonneg (E ω)) ht
        rw [mul_pow] at HB
        calc
          _ ≤ ε⁻¹ ^ 3 * (|E ω| * r ω ^ 3) := by simpa only [mul_left_comm] using HB
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hK (pow_nonneg (hr₀ _) _))
    · rw [integral_add (hthree.const_mul K) (hprod.const_mul _),
        integral_const_mul, integral_const_mul]
      have h := add_le_add (mul_le_mul_of_nonneg_left hrthree hK)
        (mul_le_mul_of_nonneg_left htail (pow_nonneg (inv_nonneg.mpr hε.le) 3))
      exact h.trans_eq (by ring)
  have hy (ω : Ω) : ‖Y ω‖ ≤ r ω + s ω := by
    calc
      _ = ‖X ω - (X ω - Y ω)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hr _) (hs _))
  let J := fun ω => B (X ω) (X ω) - B (Y ω) (Y ω)
  have hJ (ω : Ω) : |J ω| ≤ ‖B‖ * (2 * (r ω * s ω) + s ω ^ 2) := by
    have H : J ω = B (X ω) (X ω - Y ω) + B (X ω - Y ω) (Y ω) := by
      simp only [J, map_sub, sub_apply]
      ring
    rw [H]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (‖B‖ * r ω * s ω) + (‖B‖ * s ω * (r ω + s ω)) :=
        add_le_add ((hB _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hr ω) (norm_nonneg B)) (hs ω) (norm_nonneg _)
          (mul_nonneg (norm_nonneg B) (hr₀ ω))))
          ((hB _ _).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (hs ω) (norm_nonneg B)) (hy ω) (norm_nonneg _)
            (mul_nonneg (norm_nonneg B) (hs₀ ω))))
      _ = _ := by ring
  have hJsm : AEStronglyMeasurable J P := by
    have H := (B.continuous₂.comp (continuous_id.prodMk continuous_id)).measurable
    exact ((H.comp_aemeasurable hX).sub (H.comp_aemeasurable hY)).aestronglyMeasurable
  have hrs : Integrable (fun ω => r ω * s ω) P := hr₂.integrable_mul hs₂
  have hJmajor : Integrable (fun ω => ‖B‖ * (2 * (r ω * s ω) + s ω ^ 2)) P :=
    ((hrs.const_mul 2).add hs₂.integrable_sq).const_mul _
  have hJi : Integrable J P := hJmajor.mono' hJsm (ae_of_all _ fun ω => by
    simpa only [Real.norm_eq_abs] using hJ ω)
  have hJabs : |∫ ω, J ω ∂P| ≤ 3 * ‖B‖ * M * τ ^ 3 := by
    refine (abs_integral_le_of_abs_le hJmajor hJsm hJ).trans ?_
    rw [integral_const_mul, integral_add (hrs.const_mul 2) hs₂.integrable_sq, integral_const_mul]
    have hRS : (∫ ω, r ω * s ω ∂P) ≤ M * τ ^ 3 := by
      refine (integral_mul_le_sqrt hr₂ hs₂ hr₀ hs₀).trans ?_
      calc
        _ ≤ Real.sqrt (M * τ ^ 2) * Real.sqrt (M * τ ^ 4) :=
          mul_le_mul (Real.sqrt_le_sqrt hr₂M) (Real.sqrt_le_sqrt hs₂M)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by
          rw [Real.sqrt_mul hM, Real.sqrt_mul hM, Real.sqrt_sq hτ,
            show τ ^ 4 = (τ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg τ)]
          calc
            _ = (Real.sqrt M) ^ 2 * τ ^ 3 := by ring
            _ = _ := by rw [Real.sq_sqrt hM]
    have hS : (∫ ω, s ω ^ 2 ∂P) ≤ M * τ ^ 3 :=
      hs₂M.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ hτ₁ (by decide)) hM)
    have hsum : 2 * (∫ ω, r ω * s ω ∂P) + (∫ ω, s ω ^ 2 ∂P) ≤ 2 * (M * τ ^ 3) + M * τ ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_left hRS (by norm_num)) hS
    exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg B)).trans_eq (by ring)
  have hBi : Integrable (fun ω => B (X ω) (X ω)) P := hBm.integrable (by norm_num)
  have hLi : Integrable (fun ω => L (X ω)) P := hLm.integrable (by norm_num)
  have hBY : Integrable (fun ω => B (Y ω) (Y ω)) P := by
    have H : Integrable (fun ω => B (X ω) (X ω) - J ω) P := hBi.sub hJi
    simpa only [J, sub_sub_cancel] using H
  refine ⟨hBY, ?_⟩
  have hconst : (∫ _ : Ω, (1 : ℝ) ∂P) = 1 := by simp
  have hf₁ : Integrable (fun ω => f (X ω)) P := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfc : Integrable (fun ω => f (X ω) - 1) P := hf₁.sub (integrable_const _)
  have hfl : Integrable (fun ω => f (X ω) - 1 - L (X ω)) P := hfc.sub hLi
  have heq : (∫ ω, f (X ω) ∂P) - 1 - (∫ ω, B (Y ω) (Y ω) ∂P) =
      (∫ ω, E ω ∂P) + (∫ ω, J ω ∂P) := by
    simp only [E, J, integral_sub hfl hBi, integral_sub hfc hLi,
      integral_sub hf₁ (integrable_const _), integral_sub hBi hBY, hconst, hmean]
    ring
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add hEabs hJabs)).trans_eq (by dsimp only [C]; ring)

end MatrixChaos.Lengths
