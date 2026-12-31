module

public import AnomalousScaling.TwoLevel.A1.ChainExpansion
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The cost of the parent-to-child chain

The error weights are summable over the chain. The term without an error
factor uses the smallness estimate at AZ 09:222, as in 09:434.
-/

public section

open MeasureTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {Ω Atom K : Type} {m : MeasurableSpace Ω}
variable {μ : @Measure Ω m} {out : MeasurableSpace Ω}
variable {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞}

private theorem parentChain_numeric {γ p : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hp : 2 ≤ p)
    {h : ℕ} (hh : 4 ≤ h)
    (hsmall : (h : ℝ) ^ 4 * Real.sqrt (γ * (p + h)) ≤ 2 * γ ^ (1 / 5 : ℝ)) :
    (h : ℝ) ^ 3 * Real.sqrt (γ * (p + h)) ^ 2 ≤ 2 * Real.sqrt (p * γ) ∧
    (h : ℝ) * Real.sqrt (γ * (p + h)) * γ ^ (-(1 / 128 : ℝ)) ≤ 2 := by
  let U := Real.sqrt (γ * (p + h))
  let V := Real.sqrt (p * γ)
  have hhR : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hh1 : (1 : ℝ) ≤ h := by linarith
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hPow : γ ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by norm_num)
  have hU' : U ≤ (h : ℝ) * V := by
    have hph : p + h ≤ (h : ℝ) ^ 2 * p := by
      have hh2 : (h : ℝ) ≤ (h : ℝ) ^ 2 - 1 := by
        nlinarith only [hhR, sq_nonneg ((h : ℝ) - 2)]
      nlinarith only [mul_le_mul hh2 hp (by positivity) (by linarith : 0 ≤ (h : ℝ) ^ 2 - 1)]
    calc
      _ ≤ Real.sqrt (γ * ((h : ℝ) ^ 2 * p)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hph hγ.le)
      _ = _ := by
        rw [show γ * ((h : ℝ) ^ 2 * p) = (h : ℝ) ^ 2 * (p * γ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have hVsmall : (h : ℝ) ^ 3 * U ^ 2 ≤ 2 * V := by
    calc
      _ ≤ (h : ℝ) ^ 3 * (U * ((h : ℝ) * V)) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU' hU) (by positivity)
      _ = ((h : ℝ) ^ 4 * U) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hsmall.trans ((mul_le_mul_of_nonneg_left hPow (by norm_num)).trans_eq (mul_one _))) hV
  have hAmpl : (h : ℝ) * U * γ ^ (-(1 / 128 : ℝ)) ≤ 2 := by
    calc
      _ ≤ ((h : ℝ) ^ 4 * U) * γ ^ (-(1 / 128 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using pow_le_pow_right₀ hh1 (show (1 : ℕ) ≤ 4 by decide))
          hU) (Real.rpow_nonneg hγ.le _)
      _ ≤ (2 * γ ^ (1 / 5 : ℝ)) * γ ^ (-(1 / 128 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hγ.le _)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add hγ]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hγ.le hγ1 (by norm_num))
          (by norm_num)).trans_eq (mul_one _)
  exact ⟨hVsmall, hAmpl⟩

private theorem parentChain_sum_cost (J : Finset K) {C V U : ℝ} (hC : 1 ≤ C)
    (hV : 0 ≤ V) (hV1 : V ≤ 1) (hU : 0 ≤ U) {h Nstar : ℕ} (hcard : J.card ≤ Nstar * h)
    (hVsmall : (h : ℝ) ^ 3 * U ^ 2 ≤ 2 * V)
    (P : K → ℝ) (hP : ∀ j ∈ J, 0 ≤ P j) (hPsum : ∑ j ∈ J, P j ≤ C) :
    (∑ j ∈ J, (ENNReal.ofReal (C * V * P j) * ENNReal.ofReal C +
      (ENNReal.ofReal (C * V * P j) * (1 + ENNReal.ofReal (C * V * P j)) *
        ENNReal.ofReal C * ENNReal.ofReal (6 * C ^ 2) +
         ENNReal.ofReal (C * h * U) * ENNReal.ofReal (C ^ 2 * h * U)))) ≤
      ENNReal.ofReal ((C ^ 3 + 6 * C ^ 5 * (1 + C ^ 2) + 2 * Nstar * C ^ 3) * V) := by
  have hC0 := zero_le_one.trans hC
  have hPj (j : K) (hj : j ∈ J) : P j ≤ C :=
    (Finset.single_le_sum (f := P) hP hj).trans hPsum
  have hterm (j : K) (hj : j ∈ J) : C * V * P j ≤ C ^ 2 := by
    calc
      _ ≤ C * 1 * C := mul_le_mul (mul_le_mul_of_nonneg_left hV1 hC0) (hPj j hj)
        (hP j hj) (by positivity)
      _ = _ := by ring
  let H := C ^ 2 + 6 * C ^ 4 * (1 + C ^ 2)
  let N := C ^ 3 * (h : ℝ) ^ 2 * U ^ 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  calc
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (H * V * P j + N) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hP0 := hP j hj
      have hA : 0 ≤ C * V * P j := by positivity
      have he : 0 ≤ (1 : ℝ) + C ^ 2 := by positivity
      refine (add_le_add le_rfl (add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hterm j hj)))) le_rfl) le_rfl) le_rfl)).trans_eq ?_
      simp only [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA he),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * V * P j * (1 + C ^ 2) * C),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * h * U)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [H, N]
      ring
    _ ≤ _ := by
      have hpos (j : K) (hj : j ∈ J) : 0 ≤ H * V * P j + N :=
        add_nonneg (mul_nonneg (mul_nonneg hH hV) (hP j hj)) hN
      rw [← ENNReal.ofReal_sum_of_nonneg hpos]
      apply ENNReal.ofReal_le_ofReal
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hcard' : (J.card : ℝ) ≤ (Nstar : ℝ) * h := by exact_mod_cast hcard
      calc
        _ ≤ H * V * C + ((Nstar : ℝ) * h) * N :=
          add_le_add (mul_le_mul_of_nonneg_left hPsum (mul_nonneg hH hV))
            (mul_le_mul_of_nonneg_right hcard' hN)
        _ = H * V * C + ((Nstar : ℝ) * C ^ 3) * ((h : ℝ) ^ 3 * U ^ 2) := by dsimp [N]; ring
        _ ≤ H * V * C + ((Nstar : ℝ) * C ^ 3) * (2 * V) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hVsmall (by positivity))
        _ = _ := by dsimp [H]; ring


private theorem parentChain_shell_cost (hout : out ≤ m) (J : Finset K)
    (X : K → Ω → ℝ≥0∞) (hX : ∀ j ∈ J, Measurable[out] (X j))
    {C γ p : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) {h : ℕ} {Q : ℝ≥0∞}
    (hAmpl : (h : ℝ) * Real.sqrt (γ * (p + h)) * γ ^ (-(1 / 128 : ℝ)) ≤ 2)
    (hS : ∀ j ∈ J, ∀ q ∈ Set.Icc 1 (2 * Q),
      eLpNorm (X j) q μ ≤ ENNReal.ofReal (C * h * Real.sqrt (p + h))) :
    let b := C * Real.sqrt γ
    let a := b * (3 * γ ^ (-(1 / 128 : ℝ)))
    ∀ j ∈ J, ∀ q ∈ Set.Icc 1 (2 * Q),
      eLpNorm (fun ω ↦ ENNReal.ofReal a * X j ω) q μ ≤ ENNReal.ofReal (6 * C ^ 2) ∧
      eLpNorm (fun ω ↦ ENNReal.ofReal b * X j ω) q μ ≤
        ENNReal.ofReal (C ^ 2 * h * Real.sqrt (γ * (p + h))) := by
  intro b a
  let : MeasurableSpace Ω := m
  let U := Real.sqrt (γ * (p + h))
  have ha0 : 0 ≤ a := by dsimp [a, b]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hscale (t : ℝ) (ht : 0 ≤ t) (j : K) (hj : j ∈ J) (q : ℝ≥0∞)
      (hq : q ∈ Set.Icc 1 (2 * Q)) :
      eLpNorm (fun ω ↦ ENNReal.ofReal t * X j ω) q μ ≤ ENNReal.ofReal (t * (C * h * Real.sqrt (p + h))) := by
    have hm : @AEStronglyMeasurable Ω ℝ≥0∞ _ m m (fun ω ↦ ENNReal.ofReal t * X j ω) μ :=
      (((hX j hj).mono hout le_rfl).const_mul (ENNReal.ofReal t)).aestronglyMeasurable
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal t) (g := X j) q hm
      (Filter.Eventually.of_forall fun _ ↦ by simp)).trans ?_
    rw [ENNReal.ofReal_mul ht]
    exact mul_le_mul' le_rfl (hS j hj q hq)
  intro j hj q hq
  have hb' : b * (C * h * Real.sqrt (p + h)) = C ^ 2 * h * U := by
    dsimp only [b, U]
    rw [Real.sqrt_mul hγ.le]
    ring
  refine ⟨(hscale _ ha0 j hj q hq).trans (ENNReal.ofReal_le_ofReal ?_),
    (hscale _ hb0 j hj q hq).trans_eq (congrArg ENNReal.ofReal hb')⟩
  rw [show a * (C * h * Real.sqrt (p + h)) = 3 * C ^ 2 * ((h : ℝ) * U * γ ^ (-(1 / 128 : ℝ))) by
    dsimp only [a, b, U]
    rw [Real.sqrt_mul hγ.le]
    ring]
  exact (mul_le_mul_of_nonneg_left hAmpl (by positivity)).trans_eq (by ring)


/-- Quantitative norm bound for the polynomial chain majorant. The window,
shell and error constants are dominated by a common (C). -/
theorem exists_parentChain_expansion_le [IsProbabilityMeasure μ] {ι₀ ιν : Type}
    [Countable ι₀] [Countable ιν] (hout : out ≤ m) (J : Finset K)
    {Y₀ Yn : Ω → ℝ≥0∞} (Y₁ Y₂ X : K → Ω → ℝ≥0∞) (hX : ∀ j ∈ J, Measurable[out] (X j))
    (E₀ : Expansion ι₀ μ out cnt err Y₀) (En : Expansion ιν μ out cnt err Yn)
    {D : ℕ} (h₀ : ∀ i, (E₀.index i).Admissible D 0) (hn : ∀ i, (En.index i).Admissible D 0)
    {C γ p : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hp : 2 ≤ p) (hpγ : p * γ ≤ 1)
    {h Nstar : ℕ} (hh : 4 ≤ h) (hcard : J.card ≤ Nstar * h)
    (hsmall : (h : ℝ) ^ 4 * Real.sqrt (γ * (p + h)) ≤ 2 * γ ^ (1 / 5 : ℝ))
    (P : K → ℝ) (hP : ∀ j ∈ J, 0 ≤ P j) (hPsum : ∑ j ∈ J, P j ≤ C)
    (CX : ℝ) (profile : ℕ → ℝ≥0∞) {Q : ℝ≥0∞} (hQ : Q ≠ ⊤)
    (hY : ∀ j ∈ J, ∃ (ι₁ ι₂ : Type) (hι₁ : Countable ι₁) (hι₂ : Countable ι₂),
      let : Countable ι₁ := hι₁
      let : Countable ι₂ := hι₂
      ∃ (E₁ : Expansion ι₁ μ out cnt err (Y₁ j)) (E₂ : Expansion ι₂ μ out cnt err (Y₂ j)),
        (∀ i, (E₁.index i).Admissible 3 0) ∧ (∀ i, (E₂.index i).Admissible 3 0) ∧
        ∀ q ∈ Set.Icc 1 (8 * Q),
          E₁.norm CX profile q ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * P j) ∧
          E₂.norm CX profile q ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * P j))
    (hW : ∀ q ∈ Set.Icc 1 (4 * Q),
      E₀.norm CX profile q ≤ ENNReal.ofReal C ∧
      En.norm CX profile q ≤ ENNReal.ofReal (C * h * Real.sqrt (γ * (p + h))))
    (hS : ∀ j ∈ J, ∀ q ∈ Set.Icc 1 (2 * Q),
      eLpNorm (X j) q μ ≤ ENNReal.ofReal (C * h * Real.sqrt (p + h))) :
    ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : Expansion ι μ out cnt err
          (fun ω ↦ ∑ j ∈ J, (Y₁ j ω * Y₀ ω +
            (ENNReal.ofReal (C * Real.sqrt γ * (3 * γ ^ (-(1 / 128 : ℝ)))) *
              Y₂ j ω * (1 + Y₂ j ω) * Y₀ ω + ENNReal.ofReal (C * Real.sqrt γ) * Yn ω) * X j ω)),
        (∀ i, (E.index i).Admissible (D + 6) 0) ∧
        ∀ q ∈ Set.Icc 1 Q, E.norm CX profile q ≤ ENNReal.ofReal
          ((C ^ 3 + 6 * C ^ 5 * (1 + C ^ 2) + 2 * Nstar * C ^ 3) * Real.sqrt (p * γ)) := by
  let b := C * Real.sqrt γ
  let a := b * (3 * γ ^ (-(1 / 128 : ℝ)))
  let : MeasurableSpace Ω := m
  let U := Real.sqrt (γ * (p + h))
  let V := Real.sqrt (p * γ)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hV1 : V ≤ 1 := Real.sqrt_le_one.2 hpγ
  obtain ⟨hVsmall, hAmpl⟩ := parentChain_numeric hγ hγ1 hp hh hsmall
  have hB := parentChain_shell_cost (μ := μ) hout J X hX hC hγ hAmpl hS
  obtain ⟨ι, hi, E, hE, hEn⟩ :=
    exists_freshChain_sumExpansion (μ := μ) hout J Y₁ Y₂ X hX E₀ En h₀ hn (ENNReal.ofReal a)
      (ENNReal.ofReal b) CX profile hQ (fun j ↦ ENNReal.ofReal (C * V * P j))
      (fun j ↦ ENNReal.ofReal (C * V * P j)) (ENNReal.ofReal C)
      (ENNReal.ofReal (C * h * U)) (ENNReal.ofReal (6 * C ^ 2))
      (ENNReal.ofReal (C ^ 2 * h * U)) hY hW hB
  refine ⟨ι, hi, E, hE, fun q hq ↦ (hEn q hq).trans ?_⟩
  exact parentChain_sum_cost J hC hV hV1 hU hcard hVsmall P hP hPsum

end AnomalousScaling.TwoLevel
