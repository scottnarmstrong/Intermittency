module

import AnomalousScaling.Ext.Second.Base
public import AnomalousScaling.Ext.Second.Defect
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Frozen.Defs.pairCellAvg
import AnomalousScaling.SecondOrder.Chain23.Step
import AnomalousScaling.SecondOrder.Chain23.Base
import AnomalousScaling.SecondOrder.Chain23.Readout
import AnomalousScaling.SecondOrder.Chain23.Close
import AnomalousScaling.SecondOrder.Chain23.Geometry
import AnomalousScaling.SecondOrder.Chain23.CellMoments
import AnomalousScaling.SecondOrder.Chain23.Integrate
import AnomalousScaling.SecondOrder.Chain1.First
import AnomalousScaling.SecondOrder.Chain1.Two
import AnomalousScaling.SecondOrder.Crude.Bottom
import AnomalousScaling.SecondOrder.Crude.Level
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Slopes.Data
import Mathlib.Tactic.Linarith

/-!
# The second-order chain estimate

Proposition (p.so.chain), equation (e.so.chain), AZ
`sections/11-second-order.tex:171-259`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- A bound of the mixed moments at the orders `q ≥ 1` extends to the orders below one. -/
private theorem so_chain_below_one_le {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {μ : Measure Ω} {ν : Measure I}
    [SFinite μ] [SFinite ν]
    {A R : Ω × I → ℝ≥0∞} (hA : ∀ i, AEMeasurable (fun ω ↦ A (ω, i)) μ)
    (hR : ∀ i, AEMeasurable (fun ω ↦ R (ω, i)) μ) {p q C γ : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    (hqp : q ≤ p) {P : ℝ≥0∞} (h₀ : (∫⁻ i, (∫⁻ ω, A (ω, i) ^ p ∂μ) ∂ν) ≤ P)
    (h : ∀ q : ℝ, 1 ≤ q → q ≤ p → (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - q) * R (ω, i) ^ q ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q * P) :
    (∫⁻ i, (∫⁻ ω, A (ω, i) ^ (p - q) * R (ω, i) ^ q ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (max q 1 * γ)) ^ q * P := by
  rcases le_total 1 q with hq₁ | hq₁
  · simpa only [max_eq_left hq₁] using h q hq₁ hqp
  · rw [max_eq_right hq₁]
    exact so_cell_chain_small_order_le hA hR hp hq hq₁ h₀
      (by simpa only [ENNReal.rpow_one] using h 1 le_rfl hp)

/-- **The chain estimate for vectors.** Let `v s y`, `s ≤ top`, be vectors of the shells up to the
scale `l s`, and let `P s` bound the mean over the cells of the `p`-th moments of `v s`. The mixed
moments of `v s` and `v (s + 1) - (1 + T)ᵗ v s`, weighted at the last step, follow from the moment
of the coarse-slope majorant, the mixed moments at the lowest level, the crude moments and the
`p`-th moments of the defects. This is the first conclusion of AZ, Lemma 14.8 (the conclusion of
Proposition (p.so.chain)); the majorant of the coarse slope and its moments with the weights of the
vectors, which the paper takes from Lemma 14.7, are hypotheses here. -/
theorem so_chain_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M) {n L' L m : ℤ}
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {top : ℕ} (htop : 2 ≤ top)
    (l : ℕ → ℤ) (hl₀ : ∀ s, n + 2 ≤ l s) (hl : ∀ s, l s ≤ l (s + 1)) (hlL : ∀ s < top, l s ≤ L')
    {p K : ℝ} (hγ : 0 < γ) (hp : 1 ≤ p) (hK : 1 ≤ K)
    (hexp : 4 * Real.exp 1 * (24 * K ^ (4 : ℕ)) * p * Real.sqrt γ ≤ 1)
    (hU : ∀ i s, Measurable[sigmaIoc M L' m] (fun ω ↦ ENNReal.ofReal (soUpsilon M hT i top s ω)))
    (hUp : ∀ i s, ∀ t ∈ Set.Icc (1 : ℝ) (4 * p),
      (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i top s ω) ^ t ∂completedLaw M) ≤ ENNReal.ofReal K)
    (hF : ∀ s, s + 1 < top → ∀ y, ∀ t ∈ Set.Icc (0 : ℝ) (4 * p), (∫⁻ ω, ENNReal.ofReal (Real.exp
      (t * matrixOperatorNorm (soFresh M (hl₀ s) (hl s) y ω))) ∂completedLaw M) ≤ ENNReal.ofReal K)
    (v : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Vec d) (P : ℕ → ℝ≥0∞)
    (hv : ∀ s < top, ∀ y, Measurable[sigmaLE M (l s) Set.univ] (v s y))
    (hD : ∀ s, s + 2 ≤ top → ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm
      (v (s + 2) y ω - matVecMul (matTranspose (1 + soFresh M (hl₀ (s + 1)) (hl (s + 1)) y ω))
          (v (s + 1) y ω) -
        matVecMul (matTranspose (so_chain_slope M ⟨hl₀ s, hl s, hl (s + 1)⟩ y ω)) (v s y ω)))))
    (hP : ∀ s, s + 1 < top → P s ≤ 2 * P (s + 1)) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let R (s : ℕ) (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
      v (s + 1) y ω - matVecMul (matTranspose (1 + soFresh M (hl₀ s) (hl s) y ω)) (v s y ω)
    (∀ s < top, (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (vecNorm (v s i.2.1 ω)) ^ p ∂μ) ∂ν) ≤ P s) →
    (∀ s, s + 2 ≤ top → ∃ Z : I → (ℤ → ShellField d) → ℝ≥0∞,
      (∀ i, Measurable[sigmaLE M (l s) Set.univ] (Z i)) ∧
      (∀ (i : I) (t : ℝ), 1 ≤ t → t ≤ p →
        @foCondNorm _ (completedSigma M) (sigmaLE M (l s) Set.univ) μ (4 * t)
          (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm
            (so_chain_slope M ⟨hl₀ s, hl s, hl (s + 1)⟩ i.2.1 ω))) ≤ᵐ[μ]
            fun ω ↦ ENNReal.ofReal (K * Real.sqrt (t * γ)) * Z i ω) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (2 * p), (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (vecNorm (v s i.2.1 ω)) ^ p *
        Z i ω ^ t ∂μ) ∂ν) ≤ ENNReal.ofReal K ^ t * P s) →
    (∀ q : ℝ, 1 ≤ q → q ≤ p → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (vecNorm (v 0 i.2.1 ω)) ^ (p - q) *
      ENNReal.ofReal (vecNorm (R 0 i.2.1 ω)) ^ q ∂μ) ∂ν) ≤
        ENNReal.ofReal (K * Real.sqrt (q * γ)) ^ q * P 0) →
    (∀ s, s + 1 < top → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (Real.exp
      (2 * p * matrixOperatorNorm (soFresh M (hl₀ s) (hl s) i.2.1 ω))) *
        ENNReal.ofReal (vecNorm (R s i.2.1 ω)) ^ p ∂μ) ∂ν) ≤
          ENNReal.ofReal (K * Real.sqrt (p * γ)) ^ p * P s) →
    (∀ s, s + 2 ≤ top → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i.1 top (s + 2) ω) ^ p *
      ENNReal.ofReal (vecNorm (R (s + 1) i.2.1 ω - matVecMul (matTranspose
        (so_chain_slope M ⟨hl₀ s, hl s, hl (s + 1)⟩ i.2.1 ω)) (v s i.2.1 ω))) ^ p ∂μ) ∂ν) ≤
          ENNReal.ofReal (K ^ (3 : ℕ) * p * γ) ^ p * P s) →
    ∀ s < top, ∀ q : ℝ, 0 < q → q ≤ p → (s + 1 = top → 1 ≤ q) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top (s + 1) ω ^ p * vecNorm (v s y.1 ω) ^ (p - q) *
        vecNorm (R s y.1 ω) ^ q)) ∂μ) ≤
      ENNReal.ofReal (24 * K ^ (4 : ℕ) * Real.sqrt (max q 1 * γ)) ^ q * P s := by
  intro I μ ν R hmean hslope hbase hcrude hdef
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  let : Fintype I := @Fintype.ofFinite I (Proof.finite_pairCellSigma d n L' L m)
  let C := 24 * K ^ (4 : ℕ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hKC : K ≤ C := by
    have := le_self_pow₀ hK (four_ne_zero : (4 : ℕ) ≠ 0)
    dsimp only [C]
    linarith only [this, hK]
  obtain ⟨hsmall, hlarge⟩ := so_chain_summation_smallness_of_one_le hp hK hexp
  have hpγ : p ^ 2 * γ ≤ 1 := by
    have h₁ : p * Real.sqrt γ ≤ 1 := by
      refine le_trans ?_ hexp
      rw [mul_assoc (4 * Real.exp 1 * _)]
      refine le_mul_of_one_le_left (by positivity) ?_
      have h₂ : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h₃ : 1 ≤ C := hK.trans hKC
      nlinarith only [h₂, h₃, mul_le_mul h₂ h₃ zero_le_one (Real.exp_nonneg 1)]
    have := pow_le_one₀ (n := 2) (by positivity) h₁
    rwa [mul_pow, Real.sq_sqrt hγ.le] at this
  have hvn (s : ℕ) (hs : s < top) (y : Fin d → ℤ) :
      Measurable[sigmaLE M (l s) Set.univ] (fun ω ↦ ENNReal.ofReal (vecNorm (v s y ω))) :=
    ENNReal.measurable_ofReal.comp (rootNear_continuous_vecNorm.measurable.comp (hv s hs y))
  have hvc (s : ℕ) (hs : s < top) (y : Fin d → ℤ) :=
    (hvn s hs y).mono (sigmaLE_le_completedSigma M (l s) _) le_rfl
  have hRn (s : ℕ) (hs : s + 1 < top) (y : Fin d → ℤ) :
      Measurable[Block.blkShellSigma M (Set.Iic (l (s + 1)))]
        (fun ω ↦ ENNReal.ofReal (vecNorm (R s y ω))) :=
    ENNReal.measurable_ofReal.comp (rootNear_continuous_vecNorm.measurable.comp
      (so_vec_rem_measurable M (hl₀ s) (hl s) y
        ((hv (s + 1) hs y).mono (so_sigmaLE_le_shells M le_rfl) le_rfl)
        ((hv s (by omega) y).mono (so_sigmaLE_le_shells M (hl s)) le_rfl)))
  have hRc (s : ℕ) (hs : s + 1 < top) (y : Fin d → ℤ) := (hRn s hs y).mono
    (completion_le_completedSigma M (shellsSigma_le_pi (Set.Iic (l (s + 1))))) le_rfl
  have hsec (s : ℕ) (hs : s + 1 < top) {q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
        soUpsilon M hT i top (s + 1) ω ^ p * vecNorm (v s y.1 ω) ^ (p - q) *
          vecNorm (R s y.1 ω) ^ q)) ∂μ) =
      ∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (vecNorm (v s i.2.1 ω)) ^ (p - q) *
        ENNReal.ofReal (vecNorm (R s i.2.1 ω)) ^ q ∂μ) ∂ν := by
    simp only [soUpsilon, ite_eq_left hs, Real.one_rpow, one_mul]
    exact so_mixed_sections_of_vectors M hT (v s) (R s) (hvc s (by omega)) (hRc s (by omega)) hq hqp
  have hlow (s : ℕ) (hs : s + 1 < top) {q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :=
    so_chain_below_one_le (μ := μ) (ν := ν) (C := C) (γ := γ)
      (A := fun z : (ℤ → ShellField d) × I ↦ ENNReal.ofReal (vecNorm (v s z.2.2.1 z.1)))
      (R := fun z ↦ ENNReal.ofReal (vecNorm (R s z.2.2.1 z.1)))
      (fun i ↦ (hvc s (by omega) i.2.1).aemeasurable) (fun i ↦ (hRc s hs i.2.1).aemeasurable)
      hp hq hqp (hmean s (by omega))
  intro s
  induction s with
  | zero =>
    intro _ q hq hqp _
    have hbase' (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) := (hbase q hq hqp).trans (mul_le_mul'
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKC
        (Real.sqrt_nonneg (q * γ)))) (zero_le_one.trans hq)) le_rfl)
    rw [hsec 0 (by omega) hq.le hqp]
    exact hlow 0 (by omega) hq hqp hbase'
  | succ s ih =>
    intro hs q hq hqp hqt
    have ih := ih (by omega)
    have hlargeq (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) :
        (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
          soUpsilon M hT i top (s + 2) ω ^ p * vecNorm (v (s + 1) y.1 ω) ^ (p - q) *
            vecNorm (R (s + 1) y.1 ω) ^ q)) ∂μ) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q * P (s + 1) := by
      obtain ⟨Z, hZm, hZs, hZa⟩ := hslope s hs
      have hprev (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) p) :
          (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (vecNorm (v s i.2.1 ω)) ^ (p - t) *
            ENNReal.ofReal (vecNorm (R s i.2.1 ω)) ^ t ∂μ) ∂ν) ≤
              ENNReal.ofReal (C * Real.sqrt (max t 1 * γ)) ^ t * P s := by
        rcases ht.1.eq_or_lt with rfl | ht₀
        · simpa only [sub_zero, ENNReal.rpow_zero, mul_one, one_mul] using hmean s (by omega)
        · rw [← hsec s (by omega) ht.1 ht.2]
          exact ih t ht₀ ht.2 (by omega)
      have h₁ := so_chain_first_of_vectors M hT (hlL (s + 1) hs) top (s + 2) (v (s + 1))
        (fun y ω ↦ R (s + 1) y ω - matVecMul (matTranspose
          (so_chain_slope M ⟨hl₀ s, hl s, hl (s + 1)⟩ y ω)) (v s y ω))
        (hvn (s + 1) (by omega)) (hD s hs) (fun i ↦ hU i (s + 2)) hq hqp hγ.le hpγ hK
        (fun i ↦ hUp i (s + 2) p ⟨hp, by linarith only [hp]⟩) (hmean (s + 1) hs)
        ((hdef s hs).trans ((mul_le_mul' le_rfl (hP s hs)).trans_eq (by ac_rfl)))
      have h₂ := so_chain_second_of_vectors M hM hrot ⟨hl₀ s, hl s, hl (s + 1)⟩ hT
        (hlL (s + 1) hs) top (s + 2) (v s) (v (s + 1)) (hvn s (by omega)) (hRn s (by omega))
        hγ hC hK hsmall hexp hlarge (fun i ↦ hU i (s + 2)) (fun i ↦ hUp i (s + 2)) (hF s hs) (P s)
        Z hZm hZs hZa (hcrude s hs) hprev q hq hqp
      exact (so_two_of_vectors M ⟨hl₀ s, hl s, hl (s + 1)⟩ hT top (s + 2) (v s) (v (s + 1))
        (R (s + 1)) (hvc (s + 1) (by omega)) (hD s hs) hq hqp).trans
          (so_chain_close_constants hq hK (hP s hs) h₁ h₂)
    by_cases hq₁ : 1 ≤ q
    · simpa only [max_eq_left hq₁] using hlargeq q hq₁ hqp
    · have hs' : s + 1 + 1 < top := lt_of_le_of_ne hs fun h ↦ hq₁ (hqt h)
      rw [hsec (s + 1) hs' hq.le hqp]
      exact hlow (s + 1) hs' hq hqp (fun q hq hqp ↦ (hsec (s + 1) hs' (zero_le_one.trans hq) hqp).symm.trans_le (hlargeq q hq hqp))

/-- **Proposition (p.so.chain)**. The mixed moment bound holds at each level of
the chain, with orders below one allowed below the top. -/
theorem so_chain_of_order (a : ℝ) (ha : 1 ≤ a) (hA : Interfaces.TwoLevelAFrom a) (hB : Interfaces.TwoLevelBFrom a)
    (hC : Interfaces.TwoLevelCFrom a) (hCD : Interfaces.CellDefectFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    ∀ (s : ℕ), 1 ≤ s → s ≤ top →
    let k := soScale n L' L w (s - 1)
    let l := soScale n L' L w s
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : n + 2 ≤ k) (hkl : k ≤ l),
    ∀ q : ℝ, 0 < q → q ≤ p → (s = top → 1 ≤ q) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hs i top s ω ^ p * vecNorm (soEta M hk e' y.1 ω) ^ (p - q) *
        vecNorm (soRem M hk hkl e' y.1 ω) ^ q)) ∂completedLaw M) ≤
      ENNReal.ofReal (C * Real.sqrt (max q 1 * γ)) ^ q * structureFunction M n e e' p k := by
  obtain ⟨JD, HD⟩ := so_chain_defect_of_order a ha hC d hd cstar κ hcstar hκ
  obtain ⟨JS, HS⟩ := so_chain_slope_average_of_order a ha hB d hd cstar κ hcstar hκ
  obtain ⟨JB, HB⟩ := so_crude_bottom_of_order a ha hCD d hd cstar κ hcstar hκ
  obtain ⟨JR, HR⟩ := so_crude_level_of_order a ha hA d hd cstar κ hcstar hκ
  obtain ⟨JW, HW⟩ := so_chain_weight_moments_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨gI, hgI, HI⟩ := Second.structureFunction_base_of_one_le d hd hcstar
  refine ⟨max 1 (max JD (max JS (max JB (max JR JW)))), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJ₁, hJD, hJS, hJB, hJR, hJW⟩ := hJ
  obtain ⟨CD, cD, hCD, hcD, HD⟩ := HD J j J₀ hJD hj hJ₀
  obtain ⟨CS, cS, hCS, hcS, HS⟩ := HS J j J₀ hJS hj hJ₀
  obtain ⟨CB, cB, hCB, hcB, HB⟩ := HB J j J₀ hJB hj hJ₀
  obtain ⟨CR, cR, hCR, hcR, HR⟩ := HR J j J₀ hJR hj hJ₀
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW J j J₀ hJW hj hJ₀
  obtain ⟨K, hKD, hKS, hKB, hKR, hKW⟩ : ∃ K, CD ≤ K ∧ CS ≤ K ∧ CB ≤ K ∧ CR ≤ K ∧ CW ≤ K :=
    ⟨max CD (max CS (max CB (max CR CW))), by simp, by simp, by simp, by simp, by simp⟩
  have hK : 1 ≤ K := hCD.trans hKD
  have hK₀ := zero_le_one.trans hK
  let C := 24 * K ^ (4 : ℕ)
  have hC₁ : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  let c₀ := min cD (min cS (min cB (min cR (min cW (4 * Real.exp 1 * C)⁻¹))))
  have hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hcD.1 (lt_min hcS.1 (lt_min hcB.1 (lt_min hcR.1
    (lt_min hcW.1 (inv_pos.2 (by positivity)))))), (min_le_left _ _).trans hcD.2⟩
  refine ⟨C, c₀, hC₁, hc₀, fun c hc ↦ ?_⟩
  have hcs := hc.2
  simp only [c₀, le_min_iff] at hcs
  obtain ⟨hcD', hcS', hcB', hcR', hcW', hce⟩ := hcs
  obtain ⟨gD, hgD, HD⟩ := HD c ⟨hc.1, hcD'⟩
  obtain ⟨gS, hgS, HS⟩ := HS c ⟨hc.1, hcS'⟩
  obtain ⟨gB, hgB, HB⟩ := HB c ⟨hc.1, hcB'⟩
  obtain ⟨gR, hgR, HR⟩ := HR c ⟨hc.1, hcR'⟩
  obtain ⟨gW, hgW, HW⟩ := HW c ⟨hc.1, hcW'⟩
  let γ₀ := min gD (min gS (min gB (min gR (min gW gI))))
  have hg₀ : γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256) := ⟨lt_min hgD.1 (lt_min hgS.1 (lt_min hgB.1
    (lt_min hgR.1 (lt_min hgW.1 hgI.1)))), (min_le_left _ _).trans hgD.2⟩
  refine ⟨γ₀, hg₀, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' w top s hs hst k l hT hk hkl q hq hqp hqt
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hgs := hr.2.1
  simp only [γ₀, le_min_iff] at hgs
  obtain ⟨hγD, hγS, hγB, hγR, hγW, hγI⟩ := hgs
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hγ : 0 < γ := hr.1
  have hγlim : γ ∈ Set.Ioc 0 (1 / 256) := ⟨hγ, hr.2.1.trans hg₀.2⟩
  obtain ⟨hhγ, hh₄, hsq, _, hsqrt, _⟩ := Second.orderRange_blockLength_range ha hκ.1 hc.1
    (hc.2.trans hc₀.2) hg₀.2 hr
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := by dsimp only [h]; rw [hM.1]; exact hhγ
  have hhpos : 0 < h := by dsimp only [h]; rw [hM.1]; omega
  have hexp := so_chain_order_small hγ.le (by omega : 0 < (blockLength κ γ).toNat) hc.1.le hC₁ hsq
    hce
  let scale := soScale n L' L w
  obtain ⟨hw, hwL, htop, (hl : ∀ s, scale s ≤ scale (s + 1)), (hl₀ : ∀ s, n + 2 ≤ scale s),
    (hlL : ∀ s < top, scale s ≤ L')⟩ := so_chain_scale_data (L := L) (B := blockLength κ M.gamma)
    (by omega) hJ₁ (by omega : J + j + 1 ≤ b) hL' hT.1 hT.2.1
  have hLm := hT.2.1.trans hT.2.2
  obtain ⟨hU, hF⟩ := HW γ p ⟨hγ, hγW, hp, hr.2.2.2⟩ M hM hrot n e e' he he' r b hb hH
  have hU := hU m L L' hm hL hL' hT
  have hInner := HI γ hγ hγI M hM hrot n e e' he he' p hp (by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).2 hsqrt)
  have hsc (s : ℕ) (hst : s + 2 ≤ top) :
      IsTwoScales n h J₀ (j + 3 * J + 3) 0 (scale s) (scale (s + 1)) (scale (s + 2)) ∧
      ∃ r₀ : Fin h, ∃ a : ℕ, scale s = residueScale n (blockLength κ M.gamma) r₀ a ∧
        AlmostMonotone M n e e' p κ r₀ 2 a := by
    obtain ⟨H, -, hroot⟩ := so_chain_scales (L := L) hhpos r.2 hJ₁ hj hJ₀ hb
      (show L' = residueScale n h r ((b : ℤ) - 1 - j) by rwa [hh])
      (show L = residueScale n h r ((b : ℤ) - 1) by rwa [hh])
      (show 2 ≤ s + 2 by omega) (show s + 2 ≤ soTop n L' ((J : ℤ) * h) by rw [hh]; exact hst)
    simp only [hh, Nat.add_sub_cancel] at H hroot
    refine ⟨H, ?_⟩
    rcases hroot with heq | ⟨a, ha, heq⟩
    · exact ⟨⟨0, hhpos⟩, 0, by simp only [scale, w, heq, residueScale, Nat.cast_zero, zero_mul, add_zero],
        so_base_almostMonotone M e e' p κ _ rfl hInner.1 hInner.2⟩
    · exact ⟨r, a, heq, fun u v huv hv ↦ hH u v huv (hv.trans ha)⟩
  have hBase (y) (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) :=
    HB γ p ⟨hγ, hγB, hr.2.2⟩ M hM hrot n e e' he he' r b hb hH L L' hL hL' (hl₀ 1) y q ⟨hq, hqp⟩
  have hBase' (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) := by
    have hB := fun y ↦ hBase y q hq hqp
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ CB * Real.sqrt (q * γ))
      (zero_le_one.trans hq)] at hB
    exact (so_base_average_of_vectors (L' := L') (L := L) (m := m) M (hl₀ 0) (hl 0)
      (soEta M (hl₀ 0) e') (soRem M (hl₀ 0) (hl 0) e')
      (fun y ↦ (so_eta_norm_measurable M (hl₀ 0) e' y).mono (sigmaLE_le_completedSigma M _ _) le_rfl)
      (fun y ↦ (so_chain_rem_norm_measurable M (hl₀ 0) (hl 0) e' y).mono
        (completion_le_completedSigma M (shellsSigma_le_pi _)) le_rfl)
      (zero_le_one.trans hq) hqp fun i ↦ hB i.2.1).trans (mul_le_mul' (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKB (Real.sqrt_nonneg _)))
          (zero_le_one.trans hq)) le_rfl)
  exact so_chain_of_vectors M hM hrot hT htop scale hl₀ hl hlL hγ hp hK hexp
    (fun i s ↦ (hU i top s).1)
    (fun i s t ht ↦ ((hU i top s).2 t ht).trans (ENNReal.ofReal_le_ofReal hKW))
    (fun s hs y t ht ↦ (hF (hl₀ s) (hl s) (by have := (hsc s hs).1.1; omega)
      ((show scale (s + 1) - scale s ≤ _ from (hsc s hs).1.2.2.2.2.2.1).trans_eq (by rw [hh])) y t ht).trans
        (ENNReal.ofReal_le_ofReal hKW))
    (fun s ↦ soEta M (hl₀ s) e') (fun s ↦ structureFunction M n e e' p (scale s))
    (fun s _ ↦ so_eta_measurable M (hl₀ s) e')
    (fun s _ y ↦ (rootNear_continuous_vecNorm.measurable.comp (so_measurable_completed M
      (so_chain_defect_aemeasurable M hM hrot ⟨hl₀ s, hl s, hl (s + 1)⟩ y e'))).ennreal_ofReal)
    (fun s hs ↦ so_mono M n e e' p κ r hJ₁ (by omega : J + j + 1 ≤ b) hH hL hL' (s := s + 1)
      (by omega) hs.le)
    (fun s hs ↦ so_chain_eta_average_of_one_le M hd hγlim hcstar hM hrot (hl₀ s)
      ((hlL s hs).trans hLm) hT e e' he he' hp)
    (fun s hs ↦ by
      obtain ⟨hs₂, r₀, a, hres, hH₀⟩ := hsc s hs
      exact so_chain_slope_on_pairs hs₂.order hT ((hlL (s + 1) hs).trans hLm) hKS
        (HS γ p ⟨hγ, hγS, hr.2.2⟩ M hM hrot n e e' he he' r₀ a hH₀ hs₂ hres
          (so_chain_previous_gap hw hwL (show 2 ≤ s + 2 by omega) hs) ((hlL (s + 1) hs).trans hLm)))
    (fun q hq hqp ↦ (lintegral_mono fun i ↦ lintegral_mono fun ω ↦ by
      have hu : 1 ≤ ENNReal.ofReal (Real.exp (2 * p *
          matrixOperatorNorm (soFresh M (hl₀ 0) (hl 0) i.2.1 ω))) :=
        ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg (by linarith only [hp])
          (matrixOperatorNorm_nonneg _)))
      rw [mul_assoc]
      exact le_mul_of_one_le_left' hu).trans (hBase' q hq hqp))
    (fun s hs ↦ by
      rcases Nat.eq_zero_or_pos s with rfl | hs₀
      · have H := hBase' p hp le_rfl
        simp only [sub_self, ENNReal.rpow_zero, mul_one] at H
        exact H
      · have H := HR γ p ⟨hγ, hγR, hr.2.2⟩ M hM hrot n e e' he he' r b hb hH m L L' hm hL hL'
          (s + 1) (by omega) hs (hl₀ s) (hl s)
        simp_rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ CR * Real.sqrt (p * γ)) hp₀] at H
        exact (so_chain_crude_average_le M (hl₀ s) (hl s) hT e' hp₀ H).trans
          (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hKR (Real.sqrt_nonneg _))) hp₀) le_rfl))
    (fun s hs ↦ (HD γ p ⟨hγ, hγD, hr.2.2⟩ M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' (s + 2)
      (by omega) hs hT ⟨hl₀ s, hl s, hl (s + 1)⟩).trans (mul_le_mul' (ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (by gcongr)) hp₀) le_rfl))
    s hst q hq hqp hqt

/-- **Proposition (p.so.chain)**. The mixed moment bound holds at each level of
the chain, with orders below one allowed below the top. -/
theorem so_chain_of_if (hA : Interfaces.TwoLevelAStmt) (hB : Interfaces.TwoLevelBStmt)
    (hC : Interfaces.TwoLevelCStmt) (hMb : Interfaces.WeightedMomentsBStmt)
    (hMc : Interfaces.WeightedMomentsCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    ∀ (s : ℕ), 1 ≤ s → s ≤ top →
    let k := soScale n L' L w (s - 1)
    let l := soScale n L' L w s
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : n + 2 ≤ k) (hkl : k ≤ l),
    ∀ q : ℝ, 0 < q → q ≤ p → (s = top → 1 ≤ q) →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hs i top s ω ^ p * vecNorm (soEta M hk e' y.1 ω) ^ (p - q) *
        vecNorm (soRem M hk hkl e' y.1 ω) ^ q)) ∂completedLaw M) ≤
      ENNReal.ofReal (C * Real.sqrt (max q 1 * γ)) ^ q * structureFunction M n e e' p k := by
  have _ := And.intro hMb hMc
  exact so_chain_of_order 2 (by norm_num) hA hB hC Interfaces.CellDefectFrom_two d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
