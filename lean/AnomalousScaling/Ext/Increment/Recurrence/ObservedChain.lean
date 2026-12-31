module

public import AnomalousScaling.Ext.Increment.Recurrence.ObservedVectors
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.SecondOrder.Chain1.Geometry
import AnomalousScaling.Ext.Increment.Recurrence.ChainSlope
import AnomalousScaling.Ext.Second.Range
import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Chain1.Defect
import AnomalousScaling.SecondOrder.Chain1.First
import AnomalousScaling.SecondOrder.Chain23.Base
import AnomalousScaling.SecondOrder.Chain23.Chain
import AnomalousScaling.SecondOrder.Chain23.Geometry
import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Chain23.SlopeAverage
import AnomalousScaling.SecondOrder.Chain23.Step
import AnomalousScaling.SecondOrder.Second.Main
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Sigma

/-!
# The chain for other vectors

AZ, Lemma 14.8 (`sections/14-increments.tex:65-71`): the chain estimate (e.so.chain), the estimate
(e.so.sigma) of the coarse slope and Theorem 3.14(a) hold for vectors which are observed at the
windows of the chain and satisfy the crude bounds of Lemma 11.3 and the bound of the second-order
defects.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.SecondOrder
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

/-- The slope of the chain is measurable for the completed σ-algebra. -/
private theorem aemeasurable_chain_slope (M : ABKModel d) (hrot : IsRotationInvariant M)
    {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (y : Fin d → ℤ) :
    AEMeasurable (so_chain_slope M hs y) M.P.toMeasure := by
  have h : AEMeasurable (coarseSlope M hs (so_chain_pair n k₀ k l hs y)) M.P.toMeasure :=
    (measurable_osaG M hs _ l).aemeasurable.congr (osaG_top_ae M hs _)
  exact (h.comp_quasiMeasurePreserving (⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) _⟩ :
    MeasurePreserving (envPull (d := d) 1 (latticePt n (soCentre n l y))) M.P.toMeasure
      M.P.toMeasure).quasiMeasurePreserving).congr
        (.of_forall fun ω ↦ (so_chain_slope_eq M hs y ω).symm)

/-- The last step of the chain, from the scale `l₁ = L'` to the scale `l₂ = L`: the estimate of the
coarse slope and the estimate of the first remainder. -/
private theorem chain_last_step (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {n l₁ l₂ L' L m : ℤ} (h₁ : l₁ = L') (h₂ : l₂ = L)
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hl : n + 2 ≤ l₁ ∧ l₁ ≤ l₂ ∧ l₂ ≤ m) {p A K : ℝ}
    (hγ : 0 < γ) (hp : 1 ≤ p) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hU : ∀ i, Measurable[sigmaIoc M L' m] fun ω ↦ ENNReal.ofReal (soUpsilon M hT i 0 0 ω))
    (hUp : ∀ i, ∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i 0 0 ω) ^ (2 * p) ∂completedLaw M ≤
      ENNReal.ofReal A)
    {v w : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d}
    (hv : ∀ y, Measurable[sigmaLE M l₁ Set.univ] (v y))
    (hw : ∀ y, Measurable[completedSigma M] (w y)) {P : ℝ≥0∞}
    (hP : ∀ i : pairIndex d n l₁ l₂ m, ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n l₁ i.1) fun y ↦
      vecNorm (v y.1 ω) ^ p) ∂completedLaw M = P)
    (hZ : ∀ i : pairIndex d n l₁ l₂ m, ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M l₁ Set.univ] Z ∧
      (∀ y : pairCells d n l₁ i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M l₁ Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hl y.1 η))) ω ≤
            ENNReal.ofReal (K * Real.sqrt (q * γ)) * Z ω) ∧
      ∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal (cellAvg (pairCells d n l₁ i.1) fun y ↦
        vecNorm (v y.1 ω) ^ p) ∂completedLaw M ≤ ENNReal.ofReal (K ^ (2 * p)) * P)
    {q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p)
    (hchain : ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i 0 0 ω ^ p * vecNorm (v y.1 ω) ^ (p - q) *
        vecNorm (w y.1 ω - matVecMul (matTranspose (1 + soFresh M hl.1 hl.2.1 y.1 ω))
          (v y.1 ω)) ^ q) ∂completedLaw M ≤ ENNReal.ofReal (A * Real.sqrt (q * γ)) ^ q * P) :
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) * vecNorm (v y.1 ω) ^ p *
        matrixOperatorNorm (coarseSlope M hT i ω) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal (A * K ^ 2 * Real.sqrt (q * γ)) ^ q * P) ∧
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
      Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
        vecNorm (v y.1 ω) ^ (p - q) *
        (vecNorm (matVecMul (matTranspose (1 + blockFresh M hT i ω)) (w y.1 ω -
            matVecMul (matTranspose (1 + soFresh M hl.1 hl.2.1 y.1 ω)) (v y.1 ω))) +
          matrixOperatorNorm (coarseSlope M hT i ω) * vecNorm (v y.1 ω)) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((2 * (A * K ^ 2 * Real.sqrt (q * γ))) ^ q) * P := by
  subst h₁ h₂
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hAK : A ≤ A * K ^ 2 := le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hK)
  have hB₀ : 0 ≤ A * K ^ 2 * Real.sqrt (q * γ) := by positivity
  have hU₀ i ω : 0 ≤ soUpsilon M hT i 0 0 ω := by
    unfold soUpsilon
    split <;> positivity
  choose Z hZm hZc hZw using hZ
  have hsigma := so_sigma_of_vectors M hM hrot hT hγ hp hA hK
    (E := fun i ω ↦ soUpsilon M hT i 0 0 ω ^ p) (fun i ω ↦ Real.rpow_nonneg (hU₀ i ω) p)
    (fun i ↦ by
      simp only [← ENNReal.ofReal_rpow_of_nonneg (hU₀ i _) hp0]
      exact (hU i).pow_const p)
    (fun i ↦ by
      simp only [← ENNReal.ofReal_rpow_of_nonneg (hU₀ i _) hp0, ← ENNReal.rpow_mul, mul_comm p 2]
      exact hUp i)
    (v := fun i y ↦ v y.1) (fun i y ↦ rootNear_continuous_vecNorm.measurable.comp (hv y.1)) hP hZm
    (fun i t ht ht' ↦ by
      let y₀ : pairCells d n l₁ i.1 := ⟨i.1.2, by
        change i.1.2 - i.1.2 ∈ cellIndex d n _
        rw [sub_self]
        exact Proof.recurrence_zero_mem_cellIndex d n _⟩
      have h := hZc i y₀ t ht ht'
      simp only [so_block_slope M hT y₀] at h
      exact h) hZw hq hqp
  have hexp (i : pairIndex d n l₁ l₂ m) (ω : ℤ → ShellField d) :
      Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) ≤
        soUpsilon M hT i 0 0 ω ^ p := by
    rw [soUpsilon, ite_eq_right (lt_irrefl 0), ← Real.exp_mul, Real.exp_le_exp]
    have h := mul_nonneg (matrixOperatorNorm_nonneg (blockFresh M hT i ω)) hp0
    linarith only [h]
  have h₂ := (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Proof.recurrence_pairCellAvg_mono
    fun i y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hexp i ω)
      (Real.rpow_nonneg (vecNorm_nonneg (v y.1 ω)) p))
      (Real.rpow_nonneg (matrixOperatorNorm_nonneg (coarseSlope M hT i ω)) q))).trans
    ((so_lintegral_le_completedLaw M _).trans (hsigma.trans_eq
      (congrArg (· * P) (ENNReal.ofReal_rpow_of_nonneg hB₀ hq0).symm)))
  refine ⟨h₂, ?_⟩
  have h₁ := (so_lintegral_le_completedLaw M _).trans (hchain.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAK
      (Real.sqrt_nonneg _))) hq0) le_rfl))
  refine (lintegral_congr fun ω ↦ congrArg (fun f ↦ ENNReal.ofReal (pairCellAvg f))
    (funext fun i ↦ funext fun y ↦ ?_)).trans_le
      (so_second_of_vectors M hT 0 hv hw hq hqp hB₀ h₁ h₂)
  rw [so_top_of_vectors M hT y ω]

/-- **AZ Lemma 14.8** (Proposition 11.4 for other vectors). Let `P s = 𝒟(L_s)` and let `v s y` be
the vectors `η̃_{s,y}`, `0 ≤ s ≤ top`, with the remainders `R s = r̃_{s+1}`. Suppose that (i) for
`s < top` the vectors of every window of scale `L_s` are observed there with mean `P s`, for a class
`𝒲 t` of weights; (ii) the crude bounds of Lemma 11.3 hold with the constant `C₁`, at every cell for
the first step and on average for the others; (iii) the second-order defects satisfy
`E ⨍ Υ_{s+2}^p |r̃_{s+2} - Σᵗ η̃_s|^p ≤ (C₁ p γ)^p P s`. Then (e.so.chain), (e.so.sigma) and
Theorem 3.14(a) hold for these vectors, the last two for `η̃_{top-1}` and `(I + T_z)ᵗ r̃_top`.

The index `t` of the family of classes has, with `C₁`, the role of the number `C₁` of the source. As
there, only `C` and `γ₀` depend on `t` and `C₁`; `J₁` and `c₀` do not.

The averages `⨍_{i,y}` in (ii) and (iii) are integrals against the normalized counting measure of
the cells. The vectors are indexed by all lattice points; only their values at the cells matter.

The classes `𝒲 t` have the moment bounds of Definition 14.1(a) at the choice `P` of the parameters
of Section 8, which is any one of the filter `choices` with the span `N_* = j + 3J + 3` of the
source; one choice serves for this lemma and the other ones of Section 14 (`exists_common_choice`).
The classes of all `C₁`-weights at `P` are the family `boundedWeights P cstar`. The only difference
from the source: the bounds at the children are not needed. -/
theorem so_chain_of_observed (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ (t : Λ) (C₁ : ℝ), 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ res 2 (b - 1) →
    ∀ {m L L' : ℤ}, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res ((b : ℤ) - 1) →
      L' = residueScale n (blockLength κ M.gamma) res ((b : ℤ) - 1 - j) →
    ∀ hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    let scale := soScale n L' L w
    ∀ (hl₀ : ∀ s, n + 2 ≤ scale s) (hl : ∀ s, scale s ≤ scale (s + 1)) (P : ℕ → ℝ≥0∞)
      (v : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Vec d),
    let R (s : ℕ) (y : Fin d → ℤ) (ω : ℤ → ShellField d) :=
      v (s + 1) y ω - matVecMul (matTranspose (1 + soFresh M (hl₀ s) (hl s) y ω)) (v s y ω)
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∀ s ≤ top, 0 < P s ∧ P s < ⊤) → (∀ s < top, P s ≤ 2 * P (s + 1)) →
    (∀ s < top, ∀ y, Measurable[sigmaLE M (scale s) Set.univ] (v s y)) →
    (∀ y, Measurable[completedSigma M] (v top y)) →
    -- (i)
    (∀ s < top, ∀ i : pairIndex d n (scale s) (scale (s + 1)) m,
      ∃ (r₀ : Fin (blockLength κ M.gamma).toNat) (a : ℕ),
        scale s = residueScale n (blockLength κ M.gamma) r₀ a ∧
        IsObservedFamily (𝒲 t) M p n r₀ a (P s) fun y : pairCells d n (scale s) i.1 ↦ v s y.1) →
    -- (ii)
    (∀ (i : I) (q : ℝ), 1 ≤ q → q ≤ p → ∫⁻ ω, ENNReal.ofReal
      (Real.exp (2 * p * matrixOperatorNorm (soFresh M (hl₀ 0) (hl 0) i.2.1 ω)) *
        vecNorm (v 0 i.2.1 ω) ^ (p - q) * vecNorm (R 0 i.2.1 ω) ^ q) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C₁ * Real.sqrt (q * γ)) ^ q * P 0) →
    (∀ s, 1 ≤ s → s + 1 < top → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (Real.exp
      (2 * p * matrixOperatorNorm (soFresh M (hl₀ s) (hl s) i.2.1 ω))) *
        ENNReal.ofReal (vecNorm (R s i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤
          ENNReal.ofReal (C₁ * Real.sqrt (p * γ)) ^ p * P s) →
    -- (iii)
    (∀ s, s + 2 ≤ top → (∫⁻ i : I, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i.1 top (s + 2) ω) ^ p *
      ENNReal.ofReal (vecNorm (R (s + 1) i.2.1 ω - matVecMul (matTranspose
        (so_chain_slope M ⟨hl₀ s, hl s, hl (s + 1)⟩ i.2.1 ω)) (v s i.2.1 ω))) ^ p
          ∂completedLaw M) ∂ν) ≤ ENNReal.ofReal (C₁ * p * γ) ^ p * P s) →
    -- (e.so.chain)
    (∀ s < top, ∀ q : ℝ, 0 < q → q ≤ p → (s + 1 = top → 1 ≤ q) →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        soUpsilon M hT i top (s + 1) ω ^ p * vecNorm (v s y.1 ω) ^ (p - q) *
          vecNorm (R s y.1 ω) ^ q) ∂completedLaw M ≤
        ENNReal.ofReal (C * Real.sqrt (max q 1 * γ)) ^ q * P s) ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
      -- (e.so.sigma)
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
          vecNorm (v (top - 1) y.1 ω) ^ p * matrixOperatorNorm (coarseSlope M hT i ω) ^ q)
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q * P (top - 1)) ∧
      -- Theorem 3.14(a)
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
          vecNorm (v (top - 1) y.1 ω) ^ (p - q) *
          (vecNorm (matVecMul (matTranspose (1 + blockFresh M hT i ω)) (R (top - 1) y.1 ω)) +
            matrixOperatorNorm (coarseSlope M hT i ω) * vecNorm (v (top - 1) y.1 ω)) ^ q)
              ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q * P (top - 1) := by
  obtain ⟨JS, HS⟩ := exists_chain_slope_of_observed d hd hcstar hκ
  obtain ⟨JW, HW⟩ := so_chain_weight_moments_of_order_eight d hd cstar κ hcstar hκ
  refine ⟨max 1 (max JS JW), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJ₁, hJS, hJW⟩ := hJ
  filter_upwards [HS J j J₀ hJS hj hJ₀] with P₀ HS Λ 𝒲 hroot
  obtain ⟨cS, hcS, HS⟩ := HS Λ 𝒲 hroot
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW J j J₀ hJW hj hJ₀
  refine ⟨min cS cW, ⟨lt_min hcS.1 hcW.1, (min_le_left _ _).trans hcS.2⟩, fun t C₁ hC₁ ↦ ?_⟩
  obtain ⟨CS, hCS, HS⟩ := HS t
  obtain ⟨K, hK₁, hKS, hKW⟩ : ∃ K, C₁ ≤ K ∧ CS ≤ K ∧ CW ≤ K :=
    ⟨max C₁ (max CS CW), by simp, by simp, by simp⟩
  have hK : 1 ≤ K := hC₁.trans hK₁
  let A := 24 * K ^ (4 : ℕ)
  have hKA : K ≤ A := by
    have := le_self_pow₀ hK (four_ne_zero : (4 : ℕ) ≠ 0)
    dsimp only [A]
    linarith only [this, hK]
  have hA : 1 ≤ A := hK.trans hKA
  have hAK : A ≤ A * K ^ 2 := le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hK)
  have hAC : A * K ^ 2 ≤ 2 * (A * K ^ 2) := by linarith only [hA, hAK]
  refine ⟨2 * (A * K ^ 2), hA.trans (hAK.trans hAC), fun c hc ↦ ?_⟩
  have hc1 : c ≤ 1 := hc.2.trans ((min_le_left _ _).trans hcS.2)
  obtain ⟨gS, hgS, HS⟩ := HS c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gW, hgW, HW⟩ := HW c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  -- the constant `C₁` is absorbed by the length of the blocks
  obtain ⟨gT, hgT, -, HT⟩ := Range.exists_block_length_threshold hκ.1 ((4 * Real.exp 1 * A) ^ 2)
    one_pos 0 one_pos
  refine ⟨min gS (min gW gT), ⟨lt_min hgS.1 (lt_min hgW.1 hgT), (min_le_left _ _).trans hgS.2⟩, ?_⟩
  intro γ p hp M hM hrot n e e' he he' res b hb hH m L L' hm hL hL' hT w top scale hl₀ hl P v R I ν
    hP hPm hv hvt hobs hbase hcrude hdef
  obtain rfl : M.gamma = γ := hM.1
  have hp1 : 1 ≤ p := one_le_two.trans hp.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hγ : 0 < M.gamma := hp.1
  obtain ⟨hhγ, hh₄, hsq, -⟩ := Second.orderRange_blockLength_range (a := 2) one_le_two hκ.1 hc.1
    hc1 ((min_le_left _ _).trans hgS.2) hp
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := hhγ
  have hhpos : 0 < h := by omega
  have hhA : (4 * Real.exp 1 * A) ^ 2 ≤ h :=
    (HT M.gamma hγ (hp.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))) h hh).1
  have hexp := so_chain_order_small hγ.le one_pos (inv_nonneg.2 (by positivity)) hA (p := p) (h := 1) (by
    rw [Nat.cast_one, mul_one, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hhA (by positivity)).trans
      (hsq.trans (pow_le_one₀ hc.1.le hc1))) le_rfl
  obtain ⟨hw, hwL, (htop : 2 ≤ top), -, -, (hlL : ∀ s < top, scale s ≤ L')⟩ :=
    so_chain_scale_data (L := L) (B := blockLength κ M.gamma) (by omega) hJ₁
      (by omega : J + j + 1 ≤ b) hL' hT.1 hT.2.1
  have hLm := hT.2.1.trans hT.2.2
  obtain ⟨hU, hF⟩ := HW M.gamma p ⟨hγ, hp.2.1.trans ((min_le_right _ _).trans
    (min_le_left _ _)), hp1, hp.2.2.2⟩ M hM hrot n e
    e' he he' res b hb hH
  have hU := hU m L L' hm hL hL' hT
  have hsc (s : ℕ) (hst : s + 2 ≤ top) :
      IsTwoScales n h J₀ (j + 3 * J + 3) 0 (scale s) (scale (s + 1)) (scale (s + 2)) := by
    obtain ⟨H, -, -⟩ := so_chain_scales (L := L) hhpos res.2 hJ₁ hj hJ₀ hb
      (show L' = residueScale n h res ((b : ℤ) - 1 - j) by rwa [hh])
      (show L = residueScale n h res ((b : ℤ) - 1) by rwa [hh])
      (show 2 ≤ s + 2 by omega) (show s + 2 ≤ soTop n L' ((J : ℤ) * h) by rw [hh]; exact hst)
    simp only [hh, Nat.add_sub_cancel] at H
    exact H
  have hvc (s : ℕ) (hs : s ≤ top) (y : Fin d → ℤ) : Measurable[completedSigma M] (v s y) := by
    rcases hs.lt_or_eq with hs | rfl
    · exact (hv s hs y).mono (sigmaLE_le_completedSigma M _ _) le_rfl
    · exact hvt y
  have hvn (s : ℕ) (hs : s ≤ top) (y : Fin d → ℤ) :
      Measurable[completedSigma M] fun ω ↦ vecNorm (v s y ω) :=
    rootNear_continuous_vecNorm.measurable.comp (hvc s hs y)
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hRm (s : ℕ) (hs : s < top) (y : Fin d → ℤ) : AEMeasurable (R s y) M.P.toMeasure :=
    (NullMeasurable.aemeasurable (hvc (s + 1) hs y)).sub (Proof.recurrence_aemeasurable_transposeMul
      ((Proof.recurrence_aemeasurable_sigmaIoc
        (so_chain_fresh_measurable M (hl₀ s) (hl s) y)).const_add 1)
      (NullMeasurable.aemeasurable (hvc s hs.le y)))
  have hDm (s : ℕ) (hs : s + 2 ≤ top) (y : Fin d → ℤ) := rootNear_continuous_vecNorm.measurable.comp
    (so_measurable_completed M ((hRm (s + 1) hs y).sub (Proof.recurrence_aemeasurable_transposeMul
      (aemeasurable_chain_slope M hrot ⟨hl₀ s, hl s, hl (s + 1)⟩ y)
      (NullMeasurable.aemeasurable (hvc s (by omega) y)))))
  -- the means and the slopes in the windows
  have hsm (s : ℕ) (hs : s < top) : scale (s + 1) ≤ m := by
    rcases Nat.lt_or_ge (s + 1) top with h | h
    · exact (hlL _ h).trans hLm
    · rw [show s + 1 = top by omega]
      exact (show scale top = L from soScale_top).trans_le hT.2.2
  have hmean (s : ℕ) (hs : s < top) (i : pairIndex d n (scale s) (scale (s + 1)) m) :
      ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n (scale s) i.1) fun y ↦ vecNorm (v s y.1 ω) ^ p)
        ∂completedLaw M = P s := by
    obtain ⟨r₀, a, -, hη⟩ := hobs s hs i
    exact (so_lintegral_completedLaw M (NullMeasurable.aemeasurable (ENNReal.measurable_ofReal.comp
      ((hη.measurable_cellAvg hp0.le).mono (sigmaLE_le_completedSigma M _ _) le_rfl)))).trans
        hη.mean
  have hZ (s : ℕ) (hs : s < top) {l : ℤ} (hs₂ : IsTwoScales n h J₀ (j + 3 * J + 3) 0 (scale s)
      (scale (s + 1)) l) (hgap : scale s + J * blockLength κ M.gamma ≤ scale (s + 1))
      (i : pairIndex d n (scale s) (scale (s + 1)) m) : ∃ Z : (ℤ → ShellField d) → ℝ≥0∞,
      Measurable[sigmaLE M (scale s) Set.univ] Z ∧
      (∀ y : pairCells d n (scale s) i.1, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
        @foCondNorm _ (completedSigma M) (sigmaLE M (scale s) Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs₂.order y.1 η))) ω ≤
            ENNReal.ofReal (CS * Real.sqrt (q * M.gamma)) * Z ω) ∧
      ∫⁻ ω, Z ω ^ (2 * p) * ENNReal.ofReal (cellAvg (pairCells d n (scale s) i.1) fun y ↦
        vecNorm (v s y.1 ω) ^ p) ∂completedLaw M ≤ ENNReal.ofReal (CS ^ (2 * p)) * P s := by
    obtain ⟨r₀, a, hsa, hη⟩ := hobs s hs i
    obtain ⟨Z, h1, h2, h3⟩ := HS ⟨hγ, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ M hM hrot n r₀ a hs₂
      hsa hgap i
    exact ⟨Z, h1, h2, h3 (hP s hs.le).1 (hP s hs.le).2 hη⟩
  have hBase (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ p) := (so_base_average_of_vectors (L' := L') (L := L)
    (m := m) M (hl₀ 0) (hl 0) (v 0) (R 0) (fun y ↦ (hvn 0 (Nat.zero_le _) y).ennreal_ofReal)
    (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp
      (so_measurable_completed M (hRm 0 (by omega) y))).ennreal_ofReal)
    (zero_le_one.trans hq) hqp fun i ↦ hbase i q hq hqp).trans (mul_le_mul' (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK₁ (Real.sqrt_nonneg (q * M.gamma))))
        (zero_le_one.trans hq)) le_rfl)
  have hmain := so_chain_of_vectors M hM hrot hT htop scale hl₀ hl hlL hγ hp1 hK hexp
    (fun i s ↦ (hU i top s).1)
    (fun i s t ht ↦ ((hU i top s).2 t ⟨ht.1, ht.2.trans (by linarith only [hp0])⟩).trans
      (ENNReal.ofReal_le_ofReal hKW))
    (fun s hs y t ht ↦ (hF (hl₀ s) (hl s) (by have := (hsc s hs).1; omega)
      ((show scale (s + 1) - scale s ≤ _ from (hsc s hs).2.2.2.2.2.1).trans_eq (by rw [hh])) y t
        ⟨ht.1, ht.2.trans (by linarith only [hp0])⟩).trans (ENNReal.ofReal_le_ofReal hKW))
    v P hv (fun s hs y ↦ (hDm s hs y).ennreal_ofReal) (fun s hs ↦ hPm s (by omega))
    (fun s hs ↦ by
      let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
      have h := so_weighted_average_of_windows (μ := completedLaw M) hT
        ⟨hl₀ s, hl s, hsm s hs⟩ hp0.le
        (X := fun _ _ ↦ 1) (D := fun y ω ↦ vecNorm (v s y ω)) (fun _ _ ↦ zero_le_one)
        (fun _ _ ↦ vecNorm_nonneg _) (fun _ ↦ aemeasurable_const)
        (fun y ↦ (hvn s hs.le y).aemeasurable) (fun _ _ _ ↦ rfl) (B := P s) fun i z _ ↦ by
          simp only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul]
          exact (hmean s hs i).le
      simpa only [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] using h)
    (fun s hs ↦ by
      choose Z hZ using hZ s (by omega) (hsc s hs)
        (so_chain_previous_gap hw hwL (show 2 ≤ s + 2 by omega) hs)
      refine so_chain_slope_on_pairs ⟨hl₀ s, hl s, hl (s + 1)⟩ hT (hsm s (by omega)) hKS
        ⟨Z, fun i ↦ (hZ i).1, fun z ↦ (hZ z.1).2.1 z.2, fun t ht ↦ ?_⟩
      let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
      refine so_window_average_weight_le (μ := completedLaw M) ⟨hl₀ s, hl s, hsm s (by omega)⟩
        (fun y ↦ (hvn s (by omega) y).ennreal_ofReal.aemeasurable)
        (fun i ↦ ((hZ i).1.mono (sigmaLE_le_completedSigma M _ _) le_rfl).aemeasurable) hp0 hCS
        (fun i ↦ (hmean s (by omega) i).le) (fun i ↦ ?_) ht
      rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hCS) (by positivity)]
      exact (lintegral_congr fun ω ↦ mul_comm _ _).trans_le (hZ i).2.2)
    (fun q hq hqp ↦ (lintegral_mono fun i ↦ lintegral_mono fun ω ↦ by
      rw [mul_assoc]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg
        (by positivity) (matrixOperatorNorm_nonneg _))))).trans (hBase q hq hqp))
    (fun s hs ↦ by
      rcases Nat.eq_zero_or_pos s with rfl | hs₀
      · have H := hBase p hp1 le_rfl
        simp only [sub_self, ENNReal.rpow_zero, mul_one] at H
        exact H
      · exact (hcrude s hs₀ hs).trans (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hK₁ (Real.sqrt_nonneg _))) hp0.le) le_rfl))
    (fun s hs ↦ (hdef s hs).trans (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hK₁.trans (le_self_pow₀ hK three_ne_zero)) hp0.le) hγ.le)) hp0.le) le_rfl))
  have hconst {q B : ℝ} (hq : 0 ≤ q) (hB : B ≤ 2 * (A * K ^ 2)) (x : ℝ) {S : ℝ≥0∞} :
      ENNReal.ofReal (B * Real.sqrt x) ^ q * S ≤
        ENNReal.ofReal (2 * (A * K ^ 2) * Real.sqrt x) ^ q * S :=
    mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))) hq) le_rfl
  refine ⟨fun s hs q hq hqp hqt ↦ (hmain s hs q hq hqp hqt).trans
    (hconst hq.le (hAK.trans hAC) _), fun q hq hqp ↦ ?_⟩
  -- the last step
  obtain ⟨t, ht⟩ : ∃ t, top = t + 1 := ⟨top - 1, by omega⟩
  have ht' : top - 1 = t := by omega
  have h₁ : scale t = L' := by
    have h := soScale_top_sub_one (L := L) hw hwL
    rwa [show soTop n L' w - 1 = t from ht'] at h
  have h₂ : scale (t + 1) = L := by
    rw [← ht]
    exact soScale_top
  have hs₂ : IsTwoScales n h J₀ (j + 3 * J + 3) 0 (scale t) (scale (t + 1)) m := by
    rw [h₁, h₂, hJ₀]
    refine so_isTwoScales hhpos (by omega) ?_ ?_ hT.1
    · rw [hh, hL, hL', residueScale, residueScale]
      ring
    · rw [hh, hm, hL, residueScale, residueScale]
      ring
  have hgap : scale t + J * blockLength κ M.gamma ≤ scale (t + 1) := by
    have h3 := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ j by omega)
      (show 0 ≤ blockLength κ M.gamma by omega)
    have h4 : L = L' + j * blockLength κ M.gamma := by
      rw [hL, hL', residueScale, residueScale]
      ring
    rw [h₁, h₂, h4]
    exact add_le_add_right h3 _
  have hΥ (i : pairIndex d n L' L m) : soUpsilon M hT i top (t + 1) = soUpsilon M hT i 0 0 := by
    funext ω
    rw [soUpsilon, soUpsilon, ite_eq_right (by omega), ite_eq_right (lt_irrefl 0)]
  have hlast := hmain t (by omega) q (zero_lt_one.trans_le hq) hqp fun _ ↦ hq
  rw [max_eq_left hq] at hlast
  simp only [hΥ] at hlast
  obtain ⟨H₁, H₂⟩ := chain_last_step M hM hrot h₁ h₂ hT hs₂.order hγ hp1 hA hCS
    (fun i ↦ (hU i 0 0).1) (fun i ↦ ((hU i 0 0).2 (2 * p) ⟨by linarith only [hp1],
      by linarith only [hp0]⟩).trans (ENNReal.ofReal_le_ofReal (hKW.trans hKA)))
    (hv t (by omega)) (w := v (t + 1)) (hvc (t + 1) (by omega)) (hmean t (by omega))
    (hZ t (by omega) hs₂ hgap) hq hqp hlast
  have hCK : A * CS ^ 2 ≤ A * K ^ 2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hCS) hKS 2) (zero_le_one.trans hA)
  rw [ht']
  refine ⟨H₁.trans (hconst (zero_le_one.trans hq) (hCK.trans hAC) _), H₂.trans ?_⟩
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hq), ← mul_assoc]
  exact hconst (zero_le_one.trans hq) (mul_le_mul_of_nonneg_left hCK zero_le_two) _

end AnomalousScaling
