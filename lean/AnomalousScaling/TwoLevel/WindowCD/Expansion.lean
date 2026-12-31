module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.TwoLevel.WindowAB.Majorant

/-!
# The expansion of the energy majorant

The expansion of the variable `Y⁰` of AZ Lemma 9.5 (`l.two.window`, 09:297 and 09:318) on an
abstract probability space: the exceptional term of `Y⁰₁` by `l.root.threshold`(i), and the
product with the inverse-ellipticity factor. Also the degree of an admissible variable read from
its sixteenth power.
-/

public section

open MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {Ω Atom : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m}
  {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}

/-- A power of an expansion contains the diagonal products, so its degree bounds that of each
index. -/
theorem twoCD_length_le_of_power {ι : Type*} [Countable ι] {Y : Ω → ℝ≥0∞}
    (E : Expansion ι μ outside countExp error Y) {n D a : ℕ}
    (h : ∀ β, ((E.power n).index β).Admissible D a) (α : ι) :
    (n + 1) * (E.index α).factors.length ≤ D := by
  have key : ∀ k : ℕ, ∃ β, ((E.power k).index β).factors.length =
      (k + 1) * (E.index α).factors.length := by
    intro k
    induction k with
    | zero => exact ⟨α, (one_mul (E.index α).factors.length).symm⟩
    | succ k ih =>
      obtain ⟨β, hβ⟩ := ih
      refine ⟨(show Expansion.PowerIndex ι (k + 1) from
        ((β, α) : Expansion.PowerIndex ι k × ι)), ?_⟩
      change (((E.power k).index β).factors ++ (E.index α).factors).length = _
      rw [List.length_append, hβ, Nat.succ_mul (k + 1)]
  obtain ⟨β, hβ⟩ := key n
  exact hβ ▸ (h β).1

/-- The expansion of `A (c (1 + Y + E + T) W + (1 + Y))`: the degree grows by that of `W`. -/
private theorem twoCD_product_expansion [@IsProbabilityMeasure Ω m μ] (hout : outside ≤ m)
    {ιY ιE ιT ιW : Type} [Countable ιY] [Countable ιE] [Countable ιT] [Countable ιW]
    {Y E T W : Ω → ℝ≥0∞} (EY : Expansion ιY μ outside countExp error Y)
    (EE : Expansion ιE μ outside countExp error E) (ET : Expansion ιT μ outside countExp error T)
    (EW : Expansion ιW μ outside countExp error W) {D : ℕ}
    (hY : ∀ j, (EY.index j).Admissible D 0) (hE : ∀ j, (EE.index j).Admissible D 0)
    (hT : ∀ j, (ET.index j).Admissible D 0) (hW : ∀ j, (EW.index j).Admissible 3 0)
    (c A : ℝ≥0∞) :
    ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
      ∃ F : Expansion ι μ outside countExp error
          (fun ω ↦ A * (c * (1 + Y ω + E ω + T ω) * W ω + (1 + Y ω))),
        (∀ j, (F.index j).Admissible (D + 3) 0) ∧
        ∀ CX rad q, 1 ≤ q → q ≠ ⊤ → F.norm CX rad q ≤
          A * (c * (1 + EY.norm CX rad (2 * q) + EE.norm CX rad (2 * q) +
            ET.norm CX rad (2 * q)) * EW.norm CX rad (2 * q) + (1 + EY.norm CX rad q)) := by
  let one : Expansion Unit μ outside countExp error (fun _ ↦ 1) :=
    Expansion.ofOutside measurable_const
  have hone (j : Unit) : (one.index j).Admissible D 0 :=
    ⟨Nat.zero_le _, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  have hnorm (CX : ℝ) (rad : ℕ → ℝ≥0∞) (q : ℝ≥0∞) (hq : q ≠ 0) : one.norm CX rad q = 1 := by
    rw [Expansion.norm_ofOutside, eLpNorm_const _ hq (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]
  let S := ((one.add EY).add EE).add ET
  have hS := ((one.add EY).add EE).admissible_add ET
    ((one.add EY).admissible_add EE (one.admissible_add EY hone hY) hE) hT
  let G := S.mulOutside (Z := fun _ ↦ c) measurable_const
  let P := G.mul EW le_rfl le_rfl
  let R := one.add EY
  let H := (P.add R).mulOutside (Z := fun _ ↦ A) measurable_const
  have hP : ∀ j, (P.index j).Admissible (D + 3) 0 := fun j ↦
    G.admissible_mul EW le_rfl le_rfl (add_le_add (hS j.1).1 (hW j.2).1)
      (add_le_add (hS j.1).2.1 (hW j.2).2.1) (hS j.1).2.2 (hW j.2).2.2
  have hR : ∀ j, (R.index j).Admissible (D + 3) 0 := fun j ↦
    have h := one.admissible_add EY hone hY j
    ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
  refine ⟨_, inferInstance, H, P.admissible_add R hP hR, fun CX rad q hq hqt ↦ ?_⟩
  have h2q : 2 * q ≠ 0 :=
    (zero_lt_one.trans_le (hq.trans (le_mul_of_one_le_left' (by norm_num)))).ne'
  refine ((P.add R).norm_mulOutside_const_le hout A CX rad q).trans (mul_le_mul' le_rfl ?_)
  rw [P.norm_add R, one.norm_add EY, hnorm CX rad q (zero_lt_one.trans_le hq).ne']
  refine add_le_add ?_ le_rfl
  refine (G.norm_mul_le EW le_rfl le_rfl hout CX rad hq hqt).trans (mul_le_mul' ?_ le_rfl)
  refine (S.norm_mulOutside_const_le hout c CX rad _).trans_eq ?_
  rw [((one.add EY).add EE).norm_add ET, (one.add EY).norm_add EE, one.norm_add EY,
    hnorm CX rad _ h2q]

/-- The expansion of `Y⁰`. Here `Y` is the box variable of part (b), `E` the error of `Ξ`,
`ε k` the maxima of the errors over the lattice cubes of scale `k`, and `W` the factor
`(1 + 𝒲)^{1/2}`; the exceptional term is supported where the rescaled sum of the `ε k` is large. -/
theorem exists_two_window_energy_expansion {κ s₀ Estar B : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hN : 1 ≤ N) (hB : 3 ≤ B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ {Ω Atom ιY ιE ιW : Type} {m : MeasurableSpace Ω} [Countable ιY] [Countable ιE]
        [Countable ιW] {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
        {outside : MeasurableSpace Ω}, outside ≤ m →
      ∀ {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} (CX : ℝ) (rad : ℕ → ℝ≥0∞)
        {Y E W : Ω → ℝ≥0∞} (EY : Expansion ιY μ outside countExp error Y)
        (EE : Expansion ιE μ outside countExp error E)
        (EW : Expansion ιW μ outside countExp error W) {D : ℕ}, 3 * N + 3 ≤ D →
        (∀ j, (EY.index j).Admissible D 0) → (∀ j, (EE.index j).Admissible 3 0) →
        (∀ j, (EW.index j).Admissible 3 0) →
      ∀ (ε : ℤ → Ω → ℝ≥0∞) (I : Finset ℤ) (Q G β t Ecap CY CW Cc A : ℝ),
        1 ≤ Q → 0 ≤ β → 0 ≤ Cc → 0 ≤ A → 0 ≤ CY → 0 ≤ CW →
        (I.card : ℝ) * β * G ≤ B * Real.sqrt (p * γ) →
        0 ≤ Ecap → Ecap ≤ Estar → 0 < t * β → (h : ℝ) ^ (-B) ≤ t * β →
        (∀ k ∈ I, ∃ F : Expansion (Fin 4) μ outside countExp error (ε k),
          (∀ j, (F.index j).Admissible 3 0) ∧
          ∀ q : ℝ, 1 ≤ q → q ≤ 4 * ((N : ℝ) + 1) * Q * p →
            F.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal G) →
        (∀ q : ℝ, 1 ≤ q → q ≤ 2 * Q * p →
          EY.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal CY) →
        (∀ q : ℝ, 1 ≤ q → q ≤ 4 * Q * p → EE.norm CX rad (ENNReal.ofReal q) ≤ 1) →
        (∀ q : ℝ, 1 ≤ q → q ≤ 4 * Q * p →
          EW.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal CW) →
        ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ F : Expansion ι μ outside countExp error (fun ω ↦ ENNReal.ofReal A *
              (ENNReal.ofReal Cc * (1 + Y ω + E ω +
                {ω | ENNReal.ofReal (t * β) < ∑ k ∈ I, ENNReal.ofReal β * ε k ω}.indicator
                  (fun ω ↦ ENNReal.ofReal (Real.exp (Ecap * h)) * (1 + 2 * E ω)) ω) * W ω +
                (1 + Y ω))),
            (∀ j, (F.index j).Admissible (D + 3) 0) ∧
            ∀ r : ℝ, 1 ≤ r → r ≤ Q * p → F.norm CX rad (ENNReal.ofReal r) ≤
              ENNReal.ofReal (A * (Cc * (3 + CY) * CW + (1 + CY))) := by
  obtain ⟨γ₀, hγ₀, hγ₀max, HX⟩ := exists_two_window_exception_expansion hκ hNs hN4
    ((by norm_num : (1 : ℝ) ≤ 3).trans hB)
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro c γ p hc hr h hh Ω Atom ιY ιE ιW m _ _ _ μ _ outside hout countExp error CX rad Y E W
    EY EE EW D hD hYd hEd hWd ε I Q G β t Ecap CY CW Cc A hQ hβ hCc hA hCY hCW hsum hEc hEs ht htB
    Hk hYn hEn hWn
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hQp : 0 ≤ Q * p := mul_nonneg (zero_le_one.trans hQ) hp0
  let band := Set.Icc (1 : ℝ≥0∞) (ENNReal.ofReal (4 * ((N : ℝ) + 1) * Q * p))
  obtain ⟨ιS, hιS, ES, hSd, hSn⟩ := exists_two_window_weighted_sum hout I ε
    (fun _ ↦ ENNReal.ofReal β) CX rad
    (fun _ q ↦ if q ∈ band then ENNReal.ofReal G else ⊤) (D := 3) (a := 0) (fun k hk ↦ by
      obtain ⟨F, hF, hFn⟩ := Hk k hk
      refine ⟨Fin 4, inferInstance, F, hF, fun q ↦ ?_⟩
      by_cases hq : q ∈ band
      · rw [ite_eq_left hq]
        have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
        have h1 := ENNReal.toReal_mono hqt hq.1
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2
        rw [ENNReal.toReal_one] at h1
        rw [ENNReal.toReal_ofReal (by positivity)] at h2
        have h := hFn q.toReal h1 h2
        rwa [ENNReal.ofReal_toReal hqt] at h
      · rw [ite_eq_right hq]
        exact le_top)
  let : Countable ιS := hιS
  have hSsmall (q : ℝ≥0∞) (hq : q ∈ band) :
      ES.norm CX rad q ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) := by
    refine (hSn q).trans ?_
    rw [ite_eq_left hq, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal hsum
  let one : Expansion Unit μ outside countExp error (fun _ ↦ 1) :=
    Expansion.ofOutside measurable_const
  let Eχ := one.add (EE.mulOutside (Z := fun _ ↦ (2 : ℝ≥0∞)) measurable_const)
  have hχd : ∀ j, (Eχ.index j).Admissible 3 0 :=
    one.admissible_add _ (fun _ ↦ ⟨Nat.zero_le _, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩)
      hEd
  obtain ⟨ET, hTd, hTn⟩ := HX c γ p hc hr h hh hout ES Eχ hSd hχd Ecap (t * β) hEc hEs ht htB
  obtain ⟨ι, hι, F, hF, hFn⟩ := twoCD_product_expansion hout EY EE ET EW hYd
    (fun j ↦ ⟨(hEd j).1.trans (by omega), (hEd j).2⟩)
    (fun j ↦ ⟨(hTd j).1.trans (by omega), (hTd j).2⟩) hWd
    (ENNReal.ofReal Cc) (ENNReal.ofReal A)
  refine ⟨ι, hι, F, hF, fun r hr1 hrQ ↦ ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have h2r1 : 1 ≤ 2 * r := by linarith only [hr1]
  have h4r1 : 1 ≤ 4 * r := by linarith only [hr1]
  have h2r : (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h4r : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * r) = ENNReal.ofReal (4 * r) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  have hTnorm : ET.norm CX rad (ENNReal.ofReal (2 * r)) ≤ 1 := by
    have hqχ : Eχ.norm CX rad (2 * ENNReal.ofReal (2 * r)) ≤ ENNReal.ofReal B := by
      rw [h4r, one.norm_add]
      have h1 : one.norm CX rad (ENNReal.ofReal (4 * r)) = 1 := by
        rw [Expansion.norm_ofOutside, eLpNorm_const _
          (zero_lt_one.trans_le (ENNReal.one_le_ofReal.2 h4r1)).ne'
          (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]
      have h2 := (EE.norm_mulOutside_const_le hout 2 CX rad (ENNReal.ofReal (4 * r))).trans
        (mul_le_mul' le_rfl (hEn (4 * r) h4r1 (by linarith only [hrQ])))
      refine (add_le_add h1.le h2).trans ?_
      have h3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_ofNat (n := 3)]
        exact ENNReal.ofReal_le_ofReal hB
      refine le_trans (le_of_eq ?_) h3
      norm_num
    have h2N : (2 : ℝ≥0∞) * N * ENNReal.ofReal (2 * r) ∈ band := by
      have heq : (2 : ℝ≥0∞) * N * ENNReal.ofReal (2 * r) = ENNReal.ofReal (4 * (N : ℝ) * r) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [heq]
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      refine ⟨ENNReal.one_le_ofReal.2 ?_, ENNReal.ofReal_le_ofReal ?_⟩
      · have := mul_le_mul hN' hr1 zero_le_one (Nat.cast_nonneg N)
        linarith only [this]
      · have := mul_le_mul (show (N : ℝ) ≤ N + 1 by linarith only) hrQ hr0 (by positivity)
        linarith only [this]
    refine (hTn CX rad _ (ENNReal.one_le_ofReal.2 h2r1) ENNReal.ofReal_ne_top hqχ
      (hSsmall _ h2N)).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hr.1.le
      (hr.2.1.trans (hγ₀max.trans (by norm_num))))
  refine (hFn CX rad _ (ENNReal.one_le_ofReal.2 hr1) ENNReal.ofReal_ne_top).trans ?_
  rw [h2r]
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (mul_le_mul' le_rfl
    (add_le_add (add_le_add (add_le_add le_rfl (hYn (2 * r) h2r1 (by linarith only [hrQ])))
      (hEn (2 * r) h2r1 (by linarith only [hrQ, hQp]))) hTnorm))
    (hWn (2 * r) h2r1 (by linarith only [hrQ, hQp])))
    (add_le_add le_rfl (hYn r hr1 (by linarith only [hrQ, hQp]))))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCc,
    ENNReal.ofReal_add (by norm_num) hCY, ENNReal.ofReal_add zero_le_one hCY,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  ring

end AnomalousScaling.TwoLevel
