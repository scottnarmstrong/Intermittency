module

public import MatrixChaos.Common.Ito.Exist.StratU
public import MatrixChaos.Common.Ito.Exist.StratL1
import MatrixChaos.Common.Ito.Exist.Finite
import MatrixChaos.Common.Euler.Defs.Driver
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix

/-! # The non-centred part of the Stratonovich error

`sections/06-pf-brownian.tex:21`. The non-centred part of the step, `V_j = ½ a_{j+1} Δ_j R_j + e_j`, satisfies
`E|V_j Π_j| ≤ c' (t/N)^{3/2}`: `Δ_j R_j` is bounded by Cauchy-Schwarz (`E|Δ_j|² ≲ t/N`, `E|R_j|² ≲ (t/N)²`),
`Π_j` is independent of it, and `|e_j| ≲ (t/N)²`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The non-centred part `V_j = ½ a_{j+1} Δ_j R_j + e_j` of the step. -/
@[expose] noncomputable def itoV (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (hh : ℝ) (t : ℝ≥0)
    (N K j : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((1 / 2 : ℝ) * itoA hh t N (j + 1)) • (itoInc B t N j ω *
    (itoBlock B t N K j ω - 1 - itoInc B t N j ω)) + itoE hh t N j • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem measurable_itoV (h : IsEulerDriver P Λ C₀ B Sig) (hh : ℝ) (t : ℝ≥0) (N K j : ℕ) :
    Measurable (itoV B hh t N K j) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstance
  have : MeasurableSMul ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSMul ℝ (Fin d → Fin d → ℝ))
  have hRm : Measurable (fun ω => itoBlock B t N K j ω - 1 - itoInc B t N j ω) :=
    euler_measurable_sub (euler_measurable_sub (measurable_itoBlock' h t N K j) measurable_const)
      (measurable_itoInc' h t N j)
  exact (((measurable_itoInc' h t N j).fun_mul hRm).fun_const_smul _).fun_add measurable_const

private theorem frobNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frob]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add_right ih _)

/-- **The `L¹` bound of the non-centred part.** -/
theorem itoV_integral_le [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) (hh : ℝ)
    {t : ℝ≥0} (ht : 0 < t) (htΛ : t ≤ Λ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {N K : ℕ}, 0 < N → 0 < K → |hh / 2 * ((t / N : ℝ≥0) : ℝ)| ≤ 1 →
      ∀ j < N, Integrable (fun ω => frobNorm (itoV B hh t N K j ω * itoProd B t N K j ω)) P ∧
        ∫ ω, frobNorm (itoV B hh t N K j ω * itoProd B t N K j ω) ∂P ≤
          c * Real.sqrt ((t / N : ℝ≥0) : ℝ) ^ 3 := by
  let k := varianceRate d C₀
  have hk : 0 ≤ k := varianceRate_nonneg
  let Ea := Real.exp (|hh| / 2 * t)
  let cR : ℝ := d * k ^ 2 * Real.exp (k * Λ)
  let B1 : ℝ := (1 + d * Real.exp (k * Λ)) / 2
  refine ⟨(Ea / 2 * ((k + cR) / 2) + 3 * (hh / 2) ^ 2 * Ea * Real.sqrt t) * B1, by positivity, ?_⟩
  intro N K hN hK hx j hj
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstance
  have : MeasurableSMul ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSMul ℝ (Fin d → Fin d → ℝ))
  set δ : ℝ := ((t / N : ℝ≥0) : ℝ) with hδ
  have hδpos : 0 < δ := NNReal.coe_pos.2 (div_pos ht (Nat.cast_pos.2 hN))
  have hδt : δ ≤ t := by
    rw [hδ, NNReal.coe_le_coe]
    exact div_le_self zero_le (by exact_mod_cast hN)
  set s : ℝ := Real.sqrt δ with hsd
  have hs : 0 < s := Real.sqrt_pos.2 hδpos
  have hs2 : s ^ 2 = δ := Real.sq_sqrt hδpos.le
  have hst : s ≤ Real.sqrt t := Real.sqrt_le_sqrt hδt
  have hlej : itoTime t N j ≤ itoTime t N (j + 1) := itoTime_mono (Nat.le_succ j)
  have hb : itoTime t N (j + 1) ≤ Λ := (itoTime_le hN hj.succ_le).trans htΛ
  have hsΛ : itoTime t N j ≤ Λ := hlej.trans hb
  have hba : ((itoTime t N (j + 1) : ℝ≥0) : ℝ) - itoTime t N j = δ := by
    rw [itoTime_succ, NNReal.coe_add, add_sub_cancel_left]
  have hD := fun a b => h.memLp_increment hsΛ hb a b (p := 2) ENNReal.ofNat_ne_top
  have hDe := energy_increment_le h hlej hb
  rw [hba] at hDe
  obtain ⟨-, hR, -, hRe⟩ := itoBlock_estimates h ht htΛ hN hK hj
  obtain ⟨hPi, hPie⟩ := itoProd_estimates h ht htΛ hN hK hj.le
  have hDm := measurable_itoInc' h t N j
  have hQm := measurable_itoBlock' h t N K j
  have hPim := measurable_itoProd' h t N K j
  have hRm : Measurable (fun ω => itoBlock B t N K j ω - 1 - itoInc B t N j ω) :=
    euler_measurable_sub (euler_measurable_sub hQm measurable_const) hDm
  have hRL : ∀ a b, MemLp (fun ω => (itoBlock B t N K j ω - 1 - itoInc B t N j ω) a b) 2 P := by
    simpa only [itoInc] using hR
  -- `E|Δ R| ≤ (k + cR) s³ / 2`
  obtain ⟨hint1, hle1⟩ := itoEx_integral_frobNorm_mul_le (X := itoInc B t N j) hDm hRm hD hRL hs
  have hDR : ∫ ω, frobNorm (itoInc B t N j ω * (itoBlock B t N K j ω - 1 - itoInc B t N j ω)) ∂P ≤
      (k + cR) / 2 * s ^ 3 := by
    refine hle1.trans ?_
    have e1 : energy P (itoInc B t N j) ≤ k * s ^ 2 := by rw [hs2]; exact hDe
    have e2 : energy P (fun ω => itoBlock B t N K j ω - 1 - itoInc B t N j ω) ≤ cR * s ^ 4 := by
      have : s ^ 4 = δ ^ 2 := by rw [← hs2]; ring
      rw [this]
      exact hRe
    calc _ ≤ (s * (k * s ^ 2) + cR * s ^ 4 / s) / 2 := by gcongr
      _ = _ := by field_simp
  have hindep : IndepFun (fun ω => itoInc B t N j ω *
      (itoBlock B t N K j ω - 1 - itoInc B t N j ω)) (itoProd B t N K j) P :=
    indepFun_of_future_past h hsΛ
      ((measurable_itoInc_future (B := B) t N j htΛ hj).mul
        (euler_measurable_sub (euler_measurable_sub (measurable_itoBlock_future (B := B) t N K j htΛ hj)
          measurable_const) (measurable_itoInc_future (B := B) t N j htΛ hj)))
      (measurable_itoProd_past t N K j le_rfl)
  obtain ⟨hf2, hle3⟩ := itoEx_integral_frobNorm_le hPim hPi
  obtain ⟨hint2, hle2⟩ := itoEx_integral_frobNorm_indep_mul_le (hDm.mul hRm) hPim hindep hint1 hf2
  have hB1 : ∫ ω, frobNorm (itoProd B t N K j ω) ∂P ≤ B1 := by
    refine hle3.trans ?_
    simp only [B1]
    gcongr
  have hmain : ∫ ω, frobNorm (itoInc B t N j ω *
      (itoBlock B t N K j ω - 1 - itoInc B t N j ω) * itoProd B t N K j ω) ∂P ≤
      (k + cR) / 2 * s ^ 3 * B1 :=
    hle2.trans (mul_le_mul hDR hB1 (integral_nonneg fun _ => frobNorm_nonneg _) (by positivity))
  -- the bound of the step
  have hVm := measurable_itoV h hh t N K j
  obtain ⟨hint, hle⟩ := itoEx_integral_frobNorm_affine_le (V := itoV B hh t N K j)
    (M := fun ω => itoInc B t N j ω * (itoBlock B t N K j ω - 1 - itoInc B t N j ω))
    (β := (1 / 2 : ℝ) * itoA hh t N (j + 1)) (e := itoE hh t N j) (fun ω => rfl) hVm hPim hint2 hf2
  refine ⟨hint, hle.trans ?_⟩
  have hapos := itoA_pos hh t N (j + 1)
  have hale := itoA_le hh (t := t) hN hj.succ_le
  have h1 : |(1 / 2 : ℝ) * itoA hh t N (j + 1)| ≤ Ea / 2 := by
    rw [abs_of_pos (by positivity)]
    have : itoA hh t N (j + 1) ≤ Ea := hale
    linarith
  have h2 : |itoE hh t N j| ≤ 3 * (hh / 2) ^ 2 * Ea * Real.sqrt t * s ^ 3 := by
    refine (abs_itoE_le hh hN hj hx).trans ?_
    have e : (hh / 2 * δ) ^ 2 = (hh / 2) ^ 2 * s ^ 4 := by rw [← hs2]; ring
    rw [e]
    have : s ^ 4 ≤ Real.sqrt t * s ^ 3 := by
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hst (by positivity)
    calc 3 * ((hh / 2) ^ 2 * s ^ 4) * Ea ≤ 3 * ((hh / 2) ^ 2 * (Real.sqrt t * s ^ 3)) * Ea := by
          gcongr
      _ = _ := by ring
  calc _ ≤ Ea / 2 * ((k + cR) / 2 * s ^ 3 * B1) +
        3 * (hh / 2) ^ 2 * Ea * Real.sqrt t * s ^ 3 * B1 :=
        add_le_add (mul_le_mul h1 hmain (integral_nonneg fun _ => frobNorm_nonneg _) (by positivity))
          (mul_le_mul h2 hB1 (integral_nonneg fun _ => frobNorm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **The `L¹` bound of the sum of the non-centred parts**, `E|∑_j V_j Π_j| ≤ c √(t/N)`. -/
theorem itoV_sum_le [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) (hh : ℝ)
    {t : ℝ≥0} (ht : 0 < t) (htΛ : t ≤ Λ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {N K : ℕ}, 0 < N → 0 < K → |hh / 2 * ((t / N : ℝ≥0) : ℝ)| ≤ 1 →
      Integrable (fun ω => frobNorm (∑ j ∈ range N, itoV B hh t N K j ω * itoProd B t N K j ω)) P ∧
        ∫ ω, frobNorm (∑ j ∈ range N, itoV B hh t N K j ω * itoProd B t N K j ω) ∂P ≤
          c * Real.sqrt ((t / N : ℝ≥0) : ℝ) := by
  obtain ⟨c, hc, hV⟩ := itoV_integral_le h hh ht htΛ
  refine ⟨c * t, by positivity, ?_⟩
  intro N K hN hK hx
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstance
  have hg : Integrable (fun ω => ∑ j ∈ range N, frobNorm (itoV B hh t N K j ω *
      itoProd B t N K j ω)) P := integrable_finsetSum _ fun j hj => (hV hN hK hx j (mem_range.1 hj)).1
  have hm : Measurable fun ω => frobNorm (∑ j ∈ range N, itoV B hh t N K j ω * itoProd B t N K j ω) :=
    measurable_frobNorm'.comp (Finset.measurable_sum _ fun j _ =>
      (measurable_itoV h hh t N K j).mul (measurable_itoProd' h t N K j))
  have hint : Integrable (fun ω => frobNorm (∑ j ∈ range N, itoV B hh t N K j ω *
      itoProd B t N K j ω)) P :=
    hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (frobNorm_nonneg _)]
      exact frobNorm_sum_le _ _)
  refine ⟨hint, (integral_mono hint hg fun ω => frobNorm_sum_le _ _).trans ?_⟩
  rw [integral_finsetSum _ fun j hj => (hV hN hK hx j (mem_range.1 hj)).1]
  have hδ : 0 < ((t / N : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (div_pos ht (Nat.cast_pos.2 hN))
  have hNδ : (N : ℝ) * ((t / N : ℝ≥0) : ℝ) = t := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
  calc ∑ j ∈ range N, ∫ ω, frobNorm (itoV B hh t N K j ω * itoProd B t N K j ω) ∂P
      ≤ ∑ _j ∈ range N, c * Real.sqrt ((t / N : ℝ≥0) : ℝ) ^ 3 :=
        sum_le_sum fun j hj => (hV hN hK hx j (mem_range.1 hj)).2
    _ = c * t * Real.sqrt ((t / N : ℝ≥0) : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← hNδ]
        have := Real.sq_sqrt hδ.le
        calc (N : ℝ) * (c * Real.sqrt ((t / N : ℝ≥0) : ℝ) ^ 3)
            = c * ((N : ℝ) * Real.sqrt ((t / N : ℝ≥0) : ℝ) ^ 2) * Real.sqrt ((t / N : ℝ≥0) : ℝ) := by ring
          _ = _ := by rw [this]

end MatrixChaos
