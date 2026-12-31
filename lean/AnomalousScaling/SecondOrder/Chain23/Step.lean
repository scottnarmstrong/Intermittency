module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.SecondOrder.Chain23.SlopeAverage
public import AnomalousScaling.SecondOrder.Chain23.Second
import AnomalousScaling.SecondOrder.Chain23.Reindex
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Window.Exponential
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.LinearIdentity
import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Proof.Recurrence.Parameters
import Mathlib.Tactic.Linarith

/-!
# The hypotheses of the mixed-term estimate along the chain

The slopes and the exponential moments used in AZ
`sections/11-second-order.tex:217-253` are evaluated at the current chain
configuration. The crude and preceding mixed moments are the induction inputs.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- The moments of the weights `Υ_s` and the exponential moments of the fresh matrices at the cells,
for a gap of at most `J₀` blocks, at the orders up to `8p`. -/
theorem so_chain_weight_moments_of_order_eight (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    (∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
      L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
      ∀ (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (top s : ℕ),
      Measurable[sigmaIoc M L' m] (fun ω ↦ ENNReal.ofReal (soUpsilon M hT i top s ω)) ∧
      ∀ t ∈ Set.Icc (1 : ℝ) (8 * p),
        (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i top s ω) ^ t ∂completedLaw M) ≤ ENNReal.ofReal C) ∧
    ∀ {k₀ k : ℤ} (hk₀ : n + 2 ≤ k₀) (hk : k₀ ≤ k), k₀ + 1 ≤ k →
      k - k₀ ≤ J₀ * blockLength κ M.gamma → ∀ (y : Fin d → ℤ), ∀ t ∈ Set.Icc (0 : ℝ) (8 * p),
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * matrixOperatorNorm (soFresh M hk₀ hk y ω)))
        ∂completedLaw M) ≤ ENNReal.ofReal C := by
  obtain ⟨JU, HU⟩ := so_upsilon_moments_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨JE, HE⟩ := window_exponential_moments_of_one_le d hd cstar hcstar κ hκ
  refine ⟨max JU JE, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨CU, cU, hCU, hcU, HU⟩ := HU J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀ 0
  obtain ⟨CE, cE, hCE, hcE, HE⟩ := HE J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀ 0
  refine ⟨max CU CE, min cU cE, hCU.trans (le_max_left _ _),
    ⟨lt_min hcU.1 hcE.1, (min_le_left _ _).trans hcU.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨gU, hgU, HU⟩ := HU c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gE, hgE, HE⟩ := HE c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min gU gE, ⟨lt_min hgU.1 hgE.1, (min_le_left _ _).trans hgU.2⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH
  refine ⟨fun m L L' hm hL hL' hT i top s ↦ ?_, fun {k₀ k} hk₀ hk hgap hgap' y t ht ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := HU γ p ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ M hM hrot n e e' he he'
      r b hb hH m L L' hm hL hL' hT i top s
    exact ⟨h₁, fun t ht ↦ (h₂ t ⟨ht.1, ht.2.trans (by norm_num; linarith only [hr.2.2.1])⟩).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  have hh : 0 ≤ blockLength κ M.gamma := by have := r.2; omega
  have hle {u v : ℤ} (huv : u ≤ v) : residueScale n (blockLength κ M.gamma) r u ≤
      residueScale n (blockLength κ M.gamma) r v := by
    have := mul_le_mul_of_nonneg_right huv hh
    simp only [residueScale]
    omega
  have hT : n + 2 ≤ residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) ∧
      residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) ≤
        residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) ∧
      residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) ≤
        residueScale n (blockLength κ M.gamma) r b := by
    refine ⟨?_, hle (by omega), hle (by omega)⟩
    have := mul_nonneg (show 0 ≤ (b : ℤ) - 1 - j by omega) hh
    simp only [residueScale]
    omega
  let g (ω : ℤ → ShellField d) := ENNReal.ofReal
    (Real.exp (t * matrixOperatorNorm (soFresh M hk₀ hk y ω)))
  have hg : AEMeasurable g M.P.toMeasure := by
    have h := Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ)
      (so_chain_fresh_measurable M hk₀ hk y)
    exact (Real.measurable_exp.comp_aemeasurable
      ((ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable h).const_mul _)).ennreal_ofReal
  change (∫⁻ ω, g ω ∂completedLaw M) ≤ _
  rw [so_lintegral_completedLaw M hg]
  have H := HE γ p ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩ M hM hrot n e e' he he' r b hb hH _ _ _ rfl rfl rfl hT
    (Proof.recurrence_nonempty_pairIndex d n _ _ _).some k _ _
    (show 1 ≤ (k - k₀).toNat by omega)
    (show ((k - k₀).toNat : ℤ) ≤ J₀ * blockLength κ γ by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hk), ← hM.1]
      exact hgap') _ (soFresh_domain hk₀ hk y) t
    ⟨ht.1, ht.2.trans (by norm_num; linarith only [hr.2.2.1])⟩
  exact (le_add_self.trans H).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- The moments of the weights `Υ_s` and the exponential moments of the fresh matrices at the cells,
for a gap of at most `J₀` blocks. -/
theorem so_chain_weight_moments_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    (∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
      L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
      ∀ (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (top s : ℕ),
      Measurable[sigmaIoc M L' m] (fun ω ↦ ENNReal.ofReal (soUpsilon M hT i top s ω)) ∧
      ∀ t ∈ Set.Icc (1 : ℝ) (4 * p),
        (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i top s ω) ^ t ∂completedLaw M) ≤ ENNReal.ofReal C) ∧
    ∀ {k₀ k : ℤ} (hk₀ : n + 2 ≤ k₀) (hk : k₀ ≤ k), k₀ + 1 ≤ k →
      k - k₀ ≤ J₀ * blockLength κ M.gamma → ∀ (y : Fin d → ℤ), ∀ t ∈ Set.Icc (0 : ℝ) (4 * p),
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * matrixOperatorNorm (soFresh M hk₀ hk y ω)))
        ∂completedLaw M) ≤ ENNReal.ofReal C := by
  obtain ⟨J₁, H⟩ := so_chain_weight_moments_of_order_eight d hd cstar κ hcstar hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH
  obtain ⟨hU, hF⟩ := H γ p hr M hM hrot n e e' he he' r b hb hH
  have hp : 4 * p ≤ 8 * p := by linarith only [hr.2.2.1]
  exact ⟨fun m L L' hm hL hL' hT i top s ↦ ⟨(hU m L L' hm hL hL' hT i top s).1, fun t ht ↦
      (hU m L L' hm hL hL' hT i top s).2 t ⟨ht.1, ht.2.trans hp⟩⟩,
    fun hk₀ hk h₁ h₂ y t ht ↦ hF hk₀ hk h₁ h₂ y t ⟨ht.1, ht.2.trans hp⟩⟩

/-- A coarse-slope majorant on the pairs of the windows of scales `k₀` and `k`, read on the pairs
of the parent partition. -/
theorem so_chain_slope_on_pairs {d : ℕ} [NeZero d] {M : ABKModel d} {n k₀ k l L' L m : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : k ≤ m)
    {γ p C K : ℝ} (hCK : C ≤ K) {v : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d} {P : ℝ≥0∞} :
    let μ := completedLaw M
    let Js := Σ i : pairIndex d n k₀ k m, pairCells d n k₀ i.1
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    (∃ Z : pairIndex d n k₀ k m → (ℤ → ShellField d) → ℝ≥0∞,
      (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) ∧
      (∀ (z : Js) (q : ℝ), 1 ≤ q → q ≤ p → ∀ᵐ ω ∂μ,
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) μ (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs z.2.1 η))) ω ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z z.1 ω) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (2 * p),
        (∫⁻ z : Js, (∫⁻ ω, (ENNReal.ofReal (vecNorm (v z.2.1 ω))) ^ p * Z z.1 ω ^ t ∂μ)
          ∂((Nat.card Js : ℝ≥0∞)⁻¹ • Measure.count)) ≤ ENNReal.ofReal C ^ t * P)) →
    ∃ Z : I → (ℤ → ShellField d) → ℝ≥0∞, (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) ∧
      (∀ (i : I) (t : ℝ), 1 ≤ t → t ≤ p →
        @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) μ (4 * t)
          (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs i.2.1 ω))) ≤ᵐ[μ]
            fun ω ↦ ENNReal.ofReal (K * Real.sqrt (t * γ)) * Z i ω) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (2 * p),
        (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (vecNorm (v i.2.1 ω)) ^ p * Z i ω ^ t ∂μ)
          ∂((Nat.card I : ℝ≥0∞)⁻¹ • Measure.count)) ≤ ENNReal.ofReal K ^ t * P := by
  rintro μ Js I ⟨ZG, hZGm, hZGs, hZGa⟩
  let E := (Proof.pairCellEquiv (d := d) hT).trans (Proof.pairCellEquiv ⟨hs.1, hs.2.1, hk⟩).symm
  have hE (i : I) : (E i).2.1 = i.2.1 := by
    have H := congrArg Subtype.val ((Proof.pairCellEquiv (d := d) ⟨hs.1, hs.2.1, hk⟩).apply_symm_apply
      ((Proof.pairCellEquiv hT) i))
    simpa only [E, Equiv.trans_apply, Proof.pairCellEquiv_apply_val] using H
  refine ⟨fun i ↦ ZG (E i).1, fun i ↦ hZGm _, fun i t ht htp ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hZGs (E i) t ht htp
    rw [hE i] at h
    exact h.mono fun ω hω ↦ hω.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _))) le_rfl)
  · have h := so_lintegral_uniform_equiv E (fun i ↦
      ∫⁻ ω, ENNReal.ofReal (vecNorm (v i.2.1 ω)) ^ p * ZG i.1 ω ^ t ∂μ)
    simp only [hE] at h
    exact (le_of_eq h).trans ((hZGa t ht).trans (mul_le_mul'
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hCK) ht.1) le_rfl))

/-- The second term of (e.so.two) for vectors `v` of the shells up to `k₀` and remainders
`a - (1 + T)ᵗ v` of the shells up to `k`, from the coarse-slope majorant `Z`, the crude moment and
the preceding mixed moments. -/
theorem so_chain_second_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l L' L m : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : k ≤ L') (top s : ℕ)
    (v a : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d)
    (hv : ∀ y, Measurable[sigmaLE M k₀ Set.univ] (fun ω ↦ ENNReal.ofReal (vecNorm (v y ω))))
    (ha : ∀ y, Measurable[Block.blkShellSigma M (Set.Iic k)] (fun ω ↦ ENNReal.ofReal (vecNorm
      (a y ω - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y ω)) (v y ω)))))
    {p C K : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hsmall : C * Real.sqrt (2 * p * γ) ≤ 1) (hexp : 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1)
    (hlarge : 128 * K * Real.sqrt (p * γ) ≤ 1)
    (hU : ∀ i, Measurable[sigmaIoc M L' m] (fun ω ↦ ENNReal.ofReal (soUpsilon M hT i top s ω)))
    (hUp : ∀ i, ∀ t ∈ Set.Icc (1 : ℝ) (4 * p),
      (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i top s ω) ^ t ∂completedLaw M) ≤ ENNReal.ofReal K)
    (hF : ∀ y, ∀ t ∈ Set.Icc (0 : ℝ) (4 * p), (∫⁻ ω, ENNReal.ofReal (Real.exp
      (t * matrixOperatorNorm (soFresh M hs.1 hs.2.1 y ω))) ∂completedLaw M) ≤ ENNReal.ofReal K)
    (P : ℝ≥0∞) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.1 hs.2.1 z.2.1 ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (v z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm
      (a z.2.1 ω - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 z.2.1 ω)) (v z.2.1 ω)))
    ∀ Z : I → (ℤ → ShellField d) → ℝ≥0∞, (∀ i, Measurable[sigmaLE M k₀ Set.univ] (Z i)) →
    (∀ (i : I) (t : ℝ), 1 ≤ t → t ≤ p →
      @foCondNorm _ (completedSigma M) (sigmaLE M k₀ Set.univ) μ (4 * t)
        (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs i.2.1 ω))) ≤ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (K * Real.sqrt (t * γ)) * Z i ω) →
    (∀ t ∈ Set.Icc (0 : ℝ) (2 * p),
      (∫⁻ i, (∫⁻ ω, A ω i ^ p * Z i ω ^ t ∂μ) ∂ν) ≤ ENNReal.ofReal K ^ t * P) →
    ((∫⁻ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * F i ω)) * R ω i ^ p ∂μ) ∂ν) ≤
      ENNReal.ofReal (K * Real.sqrt (p * γ)) ^ p * P) →
    (∀ t ∈ Set.Icc (0 : ℝ) p, (∫⁻ i, (∫⁻ ω, A ω i ^ (p - t) * R ω i ^ t ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (max t 1 * γ)) ^ t * P) →
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * Real.exp ((p - q) * F ⟨i, y⟩ ω) *
      (vecNorm (v y.1 ω) + vecNorm (a y.1 ω -
        matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y.1 ω)) (v y.1 ω))) ^ (p - q) *
      vecNorm (v y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs y.1 ω) ^ q))
      ∂μ) ≤ 5 * (ENNReal.ofReal K * ENNReal.ofReal (K ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P) := by
  intro I μ ν F A R Z hZm hZs hZa hcrude hIH q hq hqp
  have hp := hq.trans hqp
  exact so_chain_second_moment_of_vectors M hM hrot hs hT v
    (fun y ω ↦ a y ω - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y ω)) (v y ω))
    (fun y ↦ (hv y).mono (sigmaLE_le_completedSigma M k₀ _) le_rfl)
    (fun y ↦ (ha y).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Iic k))) le_rfl)
    top s hγ.le hp hq hqp hC hK P hsmall hexp hlarge (fun i ↦ hU i.1)
    (so_chain_term_of_measurable M hM hrot hs hT hk top s hγ hq hqp hK P A R Z
      (fun i ↦ hv i.2.1) (fun i ↦ ha i.2.1) hZm (fun i ↦ hU i.1)
      (fun i ↦ hUp i.1 (4 * p) ⟨by linarith only [hp], le_rfl⟩)
      (fun i ↦ hUp i.1 (2 * p) ⟨by linarith only [hp], by linarith only [hp]⟩)
      (fun i ↦ hF i.2.1 (4 * (p - q)) ⟨by linarith only [hqp], by linarith only [hq]⟩)
      hZs hZa hcrude hIH)

/-- Assemble the second term for a chain configuration using its crude and preceding
mixed moments. The common constant can be increased before running the induction. -/
theorem so_chain_second_of_order (a : ℝ) (ha : 1 ≤ a) (hB : Interfaces.TwoLevelBFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C' c₀ : ℝ, 1 ≤ C' ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (top s : ℕ) (k₀ k l : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
    k ≤ L' → k₀ + J * blockLength κ M.gamma ≤ k →
    ∀ (r₀ : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r₀ 2 a →
    k₀ = residueScale n (blockLength κ M.gamma) r₀ a →
    ∀ C K : ℝ, 0 ≤ C → C' ≤ K →
    C * Real.sqrt (2 * p * γ) ≤ 1 → 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1 →
    128 * K * Real.sqrt (p * γ) ≤ 1 →
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.order.1 hs.order.2.1 z.2.1 ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soEta M hs.order.1 e' z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soRem M hs.order.1 hs.order.2.1 e' z.2.1 ω))
    let P := structureFunction M n e e' p k₀
    ((∫⁻ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * F i ω)) * R ω i ^ p ∂μ) ∂ν) ≤
      ENNReal.ofReal (K * Real.sqrt (p * γ)) ^ p * P) →
    (∀ t ∈ Set.Icc (0 : ℝ) p, (∫⁻ i, (∫⁻ ω, A ω i ^ (p - t) * R ω i ^ t ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (max t 1 * γ)) ^ t * P) →
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * Real.exp ((p - q) * F ⟨i, y⟩ ω) *
      (vecNorm (soEta M hs.order.1 e' y.1 ω) + vecNorm (soRem M hs.order.1 hs.order.2.1 e' y.1 ω)) ^ (p - q) *
      vecNorm (soEta M hs.order.1 e' y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs.order y.1 ω) ^ q))
      ∂μ) ≤ 5 * (ENNReal.ofReal K * ENNReal.ofReal (K ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P) := by
  obtain ⟨JS, HS⟩ := so_chain_slope_average_of_order a ha hB d hd cstar κ hcstar hκ
  obtain ⟨JW, HW⟩ := so_chain_weight_moments_of_one_le d hd cstar κ hcstar hκ
  refine ⟨max JS JW, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨CS, cS, hCS, hcS, HS⟩ := HS J j J₀ (by omega) hj hJ₀
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW J j J₀ (by omega) hj hJ₀
  refine ⟨max CS CW, min cS cW, hCS.trans (le_max_left _ _),
    ⟨lt_min hcS.1 hcW.1, (min_le_left _ _).trans hcS.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨gS, hgS, HS⟩ := HS c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gW, hgW, HW⟩ := HW c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min gS gW, ⟨lt_min hgS.1 hgW.1, (min_le_left _ _).trans hgS.2⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' hT top s k₀ k l hs hk hgap
    r₀ a hH₀ hres C K hC hK hsmall hexp hlarge I μ ν F A R P hcrude hIH q hq hqp
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hCSK : CS ≤ K := (le_max_left _ _).trans hK
  have hCWK : CW ≤ K := (le_max_right _ _).trans hK
  have hh : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by have := r.2; omega)
  have hkm := hk.trans (hT.2.1.trans hT.2.2)
  obtain ⟨Z, hZm, hZs, hZa⟩ := so_chain_slope_on_pairs hs.order hT hkm hCSK
    (HS γ p ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ M hM hrot n e e' he he'
      r₀ a hH₀ hs hres hgap hkm)
  obtain ⟨hU, hF⟩ := HW γ p ⟨hr.1, hr.2.1.trans (min_le_right _ _), hp, hr.2.2.2⟩ M hM hrot n e e'
    he he' r b hb hH
  have hU := hU m L L' hm hL hL' hT
  exact so_chain_second_of_vectors M hM hrot hs.order hT hk top s (soEta M hs.order.1 e')
    (soEta M (hs.order.1.trans hs.order.2.1) e') (so_eta_norm_measurable M hs.order.1 e')
    (so_chain_rem_norm_measurable M hs.order.1 hs.order.2.1 e') hr.1 hC (hCS.trans hCSK) hsmall hexp
    hlarge (fun i ↦ (hU i top s).1)
    (fun i t ht ↦ ((hU i top s).2 t ht).trans (ENNReal.ofReal_le_ofReal hCWK))
    (fun y t ht ↦ (hF hs.order.1 hs.order.2.1 (by have := hs.1; omega)
      ((show k - k₀ ≤ _ from hs.2.2.2.2.2.1).trans_eq (by rw [hh])) y t ht).trans
        (ENNReal.ofReal_le_ofReal hCWK))
    P Z hZm hZs hZa hcrude hIH q hq hqp

/-- Assemble the second term for a chain configuration using its crude and preceding
mixed moments. The common constant can be increased before running the induction. -/
theorem so_chain_second_of_if (hB : Interfaces.TwoLevelBStmt)
    (hMb : Interfaces.WeightedMomentsBStmt) (hMc : Interfaces.WeightedMomentsCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C' c₀ : ℝ, 1 ≤ C' ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (top s : ℕ) (k₀ k l : ℤ)
      (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 k₀ k l),
    k ≤ L' → k₀ + J * blockLength κ M.gamma ≤ k →
    ∀ (r₀ : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r₀ 2 a →
    k₀ = residueScale n (blockLength κ M.gamma) r₀ a →
    ∀ C K : ℝ, 0 ≤ C → C' ≤ K →
    C * Real.sqrt (2 * p * γ) ≤ 1 → 4 * Real.exp 1 * C * p * Real.sqrt γ ≤ 1 →
    128 * K * Real.sqrt (p * γ) ≤ 1 →
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let μ := completedLaw M
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    let F (z : I) (ω : ℤ → ShellField d) := matrixOperatorNorm (soFresh M hs.order.1 hs.order.2.1 z.2.1 ω)
    let A (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soEta M hs.order.1 e' z.2.1 ω))
    let R (ω : ℤ → ShellField d) (z : I) := ENNReal.ofReal (vecNorm (soRem M hs.order.1 hs.order.2.1 e' z.2.1 ω))
    let P := structureFunction M n e e' p k₀
    ((∫⁻ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * F i ω)) * R ω i ^ p ∂μ) ∂ν) ≤
      ENNReal.ofReal (K * Real.sqrt (p * γ)) ^ p * P) →
    (∀ t ∈ Set.Icc (0 : ℝ) p, (∫⁻ i, (∫⁻ ω, A ω i ^ (p - t) * R ω i ^ t ∂μ) ∂ν) ≤
      ENNReal.ofReal (C * Real.sqrt (max t 1 * γ)) ^ t * P) →
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * Real.exp ((p - q) * F ⟨i, y⟩ ω) *
      (vecNorm (soEta M hs.order.1 e' y.1 ω) + vecNorm (soRem M hs.order.1 hs.order.2.1 e' y.1 ω)) ^ (p - q) *
      vecNorm (soEta M hs.order.1 e' y.1 ω) ^ q * matrixOperatorNorm (so_chain_slope M hs.order y.1 ω) ^ q))
      ∂μ) ≤ 5 * (ENNReal.ofReal K * ENNReal.ofReal (K ^ (2 : ℕ) * Real.sqrt (q * γ)) ^ q * P) := by
  have _ := And.intro hMb hMc
  exact so_chain_second_of_order 2 (by norm_num) hB d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
