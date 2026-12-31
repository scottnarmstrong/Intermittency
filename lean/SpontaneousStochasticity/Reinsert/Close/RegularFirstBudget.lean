module

public import SpontaneousStochasticity.Reinsert.Close.LocalInputs
public import SpontaneousStochasticity.Reinsert.RadialBudgetMoments
import SpontaneousStochasticity.Reinsert.Close.BlockCorrectionEnergy
import SpontaneousStochasticity.Reinsert.LoadMoments
import SpontaneousStochasticity.Reinsert.Close.PhysicalLoadMoments
import SpontaneousStochasticity.Reinsert.RegularDefect
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The order-ten radial budget for the signed block correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 Homogenization.Book.Ch03.ABK26
open MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge Radial FractionalNecas
open Algsuperdiff.Section3.Cutoff CoarseObservables
open scoped ENNReal

private theorem reinsertion_first_budget_constant {E E' D L : ℝ≥0∞}
    {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hE : E ≤ ENNReal.ofReal (a * t)) (hD : D ≤ ENNReal.ofReal b)
    (hL : L ≤ ENNReal.ofReal (c * t)) (hE' : E' ≤ ENNReal.ofReal a) :
    E * D + (1 + E' ^ 2) * L ≤ ENNReal.ofReal ((a * b + 1 + a ^ 2) * (1 + c) * t) := by
  calc
    _ ≤ ENNReal.ofReal (a * t) * ENNReal.ofReal b +
        (1 + (ENNReal.ofReal a) ^ 2) * ENNReal.ofReal (c * t) := by
      exact add_le_add (by gcongr) (by gcongr)
    _ = ENNReal.ofReal ((a * b + (1 + a ^ 2) * c) * t) := by
      rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg ha ht),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ ht
      nlinarith only [mul_nonneg (mul_nonneg ha hb) hc, ha, hb, sq_nonneg a]

/-- At scales m+1 and m+3 the first-order radial budget of
sections/05-contraction.tex:331 has its order-ten moment. The fractional
factor is taken at order 40/3 and the underlying defect at order 80. -/
theorem exists_reinsertion_regular_first_radial_budget (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), j = m + 1 ∨ j = m + 3 →
    ∀ (reverse adjoint : Bool) (F F₀ : ShellGradientL2 P),
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ (some reverse) ω 0) e F →
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ none ω 0) e F₀ →
    let r := (3 : ℝ) ^ j
    let U := openCube z r
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let K : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let B : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    let M := cutoffABKModel P hP ν
    let a := fun ω : OmegaReg d γ => coefficientCutoffCoeffOn M m
      (cutoffSampleOfOmegaReg hg (translateOmegaReg z (T ω))) (originCube d j)
    ∀ (u v : OmegaReg d γ → H1Function U),
      (∀ᵐ ω ∂μ, Energy.isBlockPotentialOn e F (T ω).1 (u ω) ∧
        Energy.isBlockPotentialOn e F₀ (T ω).1 (v ω)) →
      let w := fun ω => u ω - v ω
      let g := fun ω => reinsertionFirstLoad U reverse (K ω) (B ω) (u ω).toFun (w ω).toFun
      ∀ (G : OmegaReg d γ → Vec d → Vec d), Measurable (Function.uncurry G) →
        (∀ᵐ ω ∂μ, Set.EqOn (G ω) (g ω) U) →
      let N := reinsertionScaledLoadSeminorm m j z σ β ∘ g
      ∀ Cload : ℝ, 0 ≤ Cload →
      MemLp N (ENNReal.ofReal (40 / 3)) μ →
      eLpNorm N (ENNReal.ofReal (40 / 3)) μ ≤ ENNReal.ofReal (Cload * Real.sqrt γ) →
      let b := fun ω => radialPhysicalBudget z j (a ω) ν.1 σ (w ω) (g ω)
      (MemLp b 10 μ ∧ eLpNorm b 10 μ ≤ ENNReal.ofReal (C * (1 + Cload) * Real.sqrt γ)) ∧
      ∀ᵐ ω ∂μ, MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩
        FiniteLpExponent.two (g ω)) 2 ((necasCubeMeasure z r).prod (volume.restrict U)) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨g₁, hg₁, h32, HD⟩ :=
    exists_reinsertion_regular_correction_energy d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, HE⟩ := reinsertion_regular_cutoff_defect_moments d cstar hcstar
  obtain ⟨Ce, hCe, HE⟩ := HE 80 (by norm_num)
  let k := contractionBlockK K1 Creg cH
  have hk : 0 < k := henergy.2.2.1.trans_le (le_max_left _ _)
  let C := Ce * (2 * k) + 1 + Ce ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min g₁ g₂, hC, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he j hj reverse adjoint F F₀ hF hF₀ r U μ T K B M a
    u v huv w g G hG hEq N Cload hCload hN hNb b
  have hg1 := hγ.trans (min_le_left g₁ g₂)
  have hg2 := hγ.trans (min_le_right g₁ g₂)
  have hmj : m ≤ j := by omega
  have hjm : j ≤ m + 3 := by omega
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  obtain ⟨hD, hDb⟩ := HD γ hg1 hr P hP ν m c1 h₀ hb e z he j hmj hjm reverse adjoint F F₀ hF hF₀
    u v huv 20 (by norm_num) (by norm_num)
  have hDb' := hDb.trans_eq (by rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)])
  obtain ⟨hE, hEb⟩ := HE γ hg hg2 P hP m ν z j adjoint hj
  rw [ENNReal.ofReal_ofNat] at hE hEb
  obtain ⟨⟨hL, hLb⟩, hK⟩ := reinsertion_physical_fractional_load_moment
    (p := ENNReal.ofReal (40 / 3)) (by norm_num) m j z σ β
    (effectiveDiffusivity P hP m ν).2 g G hG hEq hN
  let E := fun ω => ENNReal.ofReal (HomogenizationErrorOnCube (originCube d j) (1 / 32)
    .infinity (.finite 2) (rootPointwiseCoeffFamily (originCube d j) (a ω)) (scalarMatrix σ))
  let E₀ := fun ω : OmegaReg d γ =>
    let ω' := if adjoint then negateOmegaReg ω else ω
    let a₀ := coefficientCutoffCoeffOn M m (cutoffSampleOfOmegaReg hg (translateOmegaReg z ω'))
      (originCube d j)
    ENNReal.ofReal (HomogenizationErrorOnCube (originCube d j) (1 / 32)
      .infinity (.finite 2) (rootPointwiseCoeffFamily (originCube d j) a₀) (scalarMatrix σ))
  have heq : E = E₀ := by
    funext ω
    have hT (ω : OmegaReg d γ) : T ω = if adjoint then negateOmegaReg ω else ω := by
      cases adjoint <;> rfl
    simp only [E, E₀, a, hT]
  have HE₀ : MemLp E₀ 80 μ := hE
  have HE' : MemLp E 80 μ := heq.symm ▸ HE₀
  have hEb' : eLpNorm E 80 μ ≤ ENNReal.ofReal (Ce * Real.sqrt γ) := by
    rw [heq]
    exact hEb
  let D := fun ω => (ENNReal.ofReal (ν.1 / σ)) ^ (1 / 2 : ℝ) *
    eLpNorm (fun x => HilbertVec.ofVec ((w ω).grad x)) 2 (necasCubeMeasure z r)
  let L := fun ω => (ENNReal.ofReal σ)⁻¹ *
    ENNReal.ofReal (Real.rpow 3 (3 / 8 * (j : ℝ))) *
      eLpNorm (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two (g ω))
        2 ((necasCubeMeasure z r).prod (volume.restrict U))
  have HD' : MemLp D 20 μ := hD
  have HL' : MemLp L (ENNReal.ofReal (40 / 3)) μ := hL
  have heqb : b = fun ω => E ω * D ω + (1 + E ω ^ 2) * L ω := by
    funext ω
    simp only [b, E, D, L, radialPhysicalBudget, r, U, mul_assoc]
  obtain ⟨hB, hBb⟩ := reinsertion_first_radial_budget_moment HE' HD' HL'
  have hE₂₀ : eLpNorm E 20 μ ≤ ENNReal.ofReal (Ce * Real.sqrt γ) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 20) (q := 80) (by norm_num)).trans hEb'
  have hγ' : γ ≤ 1 := hg1.trans (h32.trans (by norm_num))
  have hsqrt : Real.sqrt γ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hγ'
  have hE' := hEb'.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCe.le hsqrt))
  refine ⟨⟨heqb.symm ▸ hB, ?_⟩, hK⟩
  rw [heqb]
  refine hBb.trans ?_
  exact reinsertion_first_budget_constant hCe.le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk.le) hCload (Real.sqrt_nonneg γ)
    hE₂₀ hDb' (hLb.trans hNb) hE'

end SpontaneousStochasticity.Reinsert
