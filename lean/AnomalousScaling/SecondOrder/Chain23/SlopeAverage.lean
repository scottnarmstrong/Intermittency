module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.SecondOrder.Chain23.Slope
public import AnomalousScaling.SecondOrder.Chain23.WindowAverage
import AnomalousScaling.SecondOrder.Chain23.Bounds
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Proof.Recurrence.Cells

/-!
# Weighted slope majorants on the chain partition

Average (e.so.weight) and interpolate its exponent as in AZ
`sections/11-second-order.tex:198-203`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- **The slope majorants on the chain partition, for general vectors**: if on every window the
mean of the `p`-th powers of the vectors is at most `P`, and at most `C^{2p} P` with the weight
`Z^{2p}`, then the same holds on the partition for every intermediate power of `Z`. -/
theorem so_window_average_weight_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    {v : (Fin d → ℤ) → Ω → Vec d}
    (hv : ∀ y, AEMeasurable (fun ω ↦ ENNReal.ofReal (vecNorm (v y ω))) μ)
    {Z : pairIndex d n L' L m → Ω → ℝ≥0∞} (hZ : ∀ i, AEMeasurable (Z i) μ)
    {p C : ℝ} (hp : 0 < p) (hC : 1 ≤ C) {P : ℝ≥0∞}
    (h₀ : ∀ i : pairIndex d n L' L m, (∫⁻ ω, ENNReal.ofReal
      (cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (v y.1 ω) ^ p) ∂μ) ≤ P)
    (h₂ : ∀ i : pairIndex d n L' L m, (∫⁻ ω, ENNReal.ofReal
      (cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (v y.1 ω) ^ p) * Z i ω ^ (2 * p) ∂μ) ≤
        ENNReal.ofReal C ^ (2 * p) * P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * p)) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ z, (∫⁻ ω, (ENNReal.ofReal (vecNorm (v z.2.1 ω))) ^ p * Z z.1 ω ^ t ∂μ) ∂ν) ≤
      ENNReal.ofReal C ^ t * P := by
  classical
  intro I ν
  rcases eq_or_ne P ⊤ with rfl | hP
  · rw [ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hC))
      ENNReal.ofReal_ne_top).ne']
    exact le_top
  let A (i : pairIndex d n L' L m) (ω : Ω) := cellAvg (pairCells d n L' i.1) fun y ↦
    vecNorm (v y.1 ω) ^ p
  have hvp y : AEMeasurable (fun ω ↦ vecNorm (v y ω) ^ p) μ :=
    ((hv y).ennreal_toReal.congr
      (ae_of_all _ fun ω ↦ ENNReal.toReal_ofReal (vecNorm_nonneg _))).pow_const p
  have hAm i : AEMeasurable (A i) μ := by
    let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
    simp only [A, cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact (Finset.aemeasurable_fun_sum Finset.univ
      fun (y : pairCells d n L' i.1) _ ↦ hvp y.1).mul_const _
  -- where the majorant is infinite, all vectors of the window vanish
  have hdich i : ∀ᵐ ω ∂μ, Z i ω = ⊤ → A i ω = 0 ∧ ∀ y : pairCells d n L' i.1, vecNorm (v y ω) = 0 := by
    filter_upwards [ae_lt_top' ((hAm i).ennreal_ofReal.mul ((hZ i).pow_const (2 * p)))
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        ENNReal.ofReal_ne_top) hP) (h₂ i))] with ω hω hZω
    let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
    have hn (y : pairCells d n L' i.1) : 0 ≤ vecNorm (v y ω) ^ p :=
      Real.rpow_nonneg (vecNorm_nonneg _) _
    have hA : A i ω = 0 := by
      refine le_antisymm (not_lt.1 fun h ↦ hω.ne ?_)
        (div_nonneg (finsum_nonneg hn) (Nat.cast_nonneg _))
      rw [Pi.mul_apply, hZω, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top (ENNReal.ofReal_pos.2 h).ne']
    refine ⟨hA, fun y ↦ ?_⟩
    have : Nonempty (pairCells d n L' i.1) := ⟨y⟩
    have hsum : ∑ y : pairCells d n L' i.1, vecNorm (v y ω) ^ p = 0 := by
      rcases div_eq_zero_iff.1 hA with h | h
      · rwa [finsum_eq_sum_of_fintype] at h
      · exact absurd h (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    exact (Real.rpow_eq_zero (vecNorm_nonneg _) hp.ne').1
      ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hn y).1 hsum y (Finset.mem_univ y))
  refine so_lintegral_window_average_le hs
    (F := fun z ↦ ENNReal.ofReal (vecNorm (v z.2.2.1 z.1)) ^ p * Z z.2.1 z.1 ^ t)
    (fun z ↦ ((hv z.2.1).pow_const p).mul ((hZ z.1).pow_const t)) (fun z ↦ ?_) fun i ↦ ?_
  · filter_upwards [hdich z.1] with ω hω
    by_cases h : Z z.1 ω = ⊤
    · simp [(hω h).2 z.2, hp]
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg ht.1 h)
  · refine (le_of_eq (lintegral_congr_ae ?_)).trans
      (so_chain_weighted_majorant_power_le (hAm i).ennreal_ofReal (hZ i) (by positivity) ht.1 ht.2
        (h₀ i) (h₂ i))
    filter_upwards [hdich i] with ω hω
    have hem (y : pairCells d n L' i.1) :
        (ENNReal.ofReal (vecNorm (v y ω)) ^ p * Z i ω ^ t).toReal =
          (Z i ω ^ t).toReal * vecNorm (v y ω) ^ p := by
      rw [ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (vecNorm_nonneg _) _), mul_comm]
    simp_rw [hem]
    rw [so_cellAvg_mul]
    change ENNReal.ofReal ((Z i ω ^ t).toReal * A i ω) = ENNReal.ofReal (A i ω) * Z i ω ^ t
    by_cases h : Z i ω = ⊤
    · simp [(hω h).1]
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg ht.1 h), mul_comm]

/-- All the weighted moments of the coarse-slope majorant on the chain partition. -/
theorem so_chain_slope_average_of_order (a : ℝ) (ha : 1 ≤ a) (hB : Interfaces.TwoLevelBFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ {k₀ k l m : ℤ} (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
    k₀ = residueScale n (blockLength κ M.gamma) r a →
    k₀ + J * blockLength κ M.gamma ≤ k →
    k ≤ m →
    let I := Σ i : pairIndex d n k₀ k m, pairCells d n k₀ i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    ∃ Z : pairIndex d n k₀ k m → (ℤ → ShellField d) → ℝ≥0∞,
      (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) ∧
      (∀ (z : I) (q : ℝ), 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs.order z.2.1 η))) ω ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z z.1 ω) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * p),
        (∫⁻ z, (∫⁻ ω, (ENNReal.ofReal (vecNorm (soEta M hs.order.1 e' z.2.1 ω))) ^ p *
            Z z.1 ω ^ t ∂completedLaw M) ∂ν) ≤
          ENNReal.ofReal C ^ t * structureFunction M n e e' p k₀) := by
  refine (so_chain_slope_moments_of_order a ha hB d hd cstar κ hcstar hκ).imp ?_
  intro J₁ hJ₁ J j J₀ hJ hj hJ₀
  refine (hJ₁ J j J₀ hJ hj hJ₀).imp fun C ↦ Exists.imp ?_
  rintro c₀ ⟨hC, hc₀, hconstants⟩
  refine ⟨hC, hc₀, fun c hc ↦ (hconstants c hc).imp ?_⟩
  rintro γ₀ ⟨hγ₀, hmoment⟩
  refine ⟨hγ₀, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r a hH k₀ k l m hs hres hgap hm I ν
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  choose Z hZm _ _ hcond hw using
    hmoment γ p hr M hM hrot n e e' he he' r a hH hs hres hgap (m := m)
  refine ⟨Z, hZm, fun z ↦ hcond z.1 z.2, fun t ht ↦ ?_⟩
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hG := sigmaLE_le_completedSigma M k₀ Set.univ
  have hwin (i : pairIndex d n k₀ k m) (ω : ℤ → ShellField d) :
      ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
        vecNorm (soEta M hs.order.1 e' y.1 ω) ^ p) =
        ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.order.1 i.1.2 e' p ω) := by
    exact congrArg ENNReal.ofReal (so_eta_window_average M hs.order.1 i.1.2
      (so_dvd_grandCentre hs.order.2.1 i) e' p ω)
  refine so_window_average_weight_le ⟨hs.order.1, hs.order.2.1, hm⟩
    (v := fun y ↦ soEta M hs.order.1 e' y) (Z := Z)
    (fun y ↦ ((so_eta_norm_measurable M hs.order.1 e' y).mono hG le_rfl).aemeasurable)
    (fun i ↦ ((hZm i).mono hG le_rfl).aemeasurable) (zero_lt_one.trans_le hp) hC (fun i ↦ ?_)
    (fun i ↦ ?_) ht
  · simp_rw [hwin i]
    rw [so_lintegral_completedLaw M (NullMeasurable.aemeasurable
        ((so_measurable_cellMoment M hs.order.1 i.1.2 e' hp₀).mono hG le_rfl)),
      lintegral_windowCellMatrixMoment_of_pos hd hcstar ⟨hr.1, hr.2.1.trans hγ₀.2⟩
        M hM hrot hs.order.1 i.1.2 he he' (zero_lt_one.trans_le hp)]
  · rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hC) (by linarith only [hp])]
    simpa only [mul_comm (Z i _ ^ (2 * p))] using hw i

/-- All the weighted moments of the coarse-slope majorant on the chain partition. -/
theorem so_chain_slope_average_of_if (hB : Interfaces.TwoLevelBStmt)
    (hMb : Interfaces.WeightedMomentsBStmt) (hMc : Interfaces.WeightedMomentsCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ {k₀ k l m : ℤ} (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
    k₀ = residueScale n (blockLength κ M.gamma) r a →
    k₀ + J * blockLength κ M.gamma ≤ k →
    k ≤ m →
    let I := Σ i : pairIndex d n k₀ k m, pairCells d n k₀ i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    ∃ Z : pairIndex d n k₀ k m → (ℤ → ShellField d) → ℝ≥0∞,
      (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) ∧
      (∀ (z : I) (q : ℝ), 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs.order z.2.1 η))) ω ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z z.1 ω) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * p),
        (∫⁻ z, (∫⁻ ω, (ENNReal.ofReal (vecNorm (soEta M hs.order.1 e' z.2.1 ω))) ^ p *
            Z z.1 ω ^ t ∂completedLaw M) ∂ν) ≤
          ENNReal.ofReal C ^ t * structureFunction M n e e' p k₀) := by
  have _ := And.intro hMb hMc
  exact so_chain_slope_average_of_order 2 (by norm_num) hB d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
