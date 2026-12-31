module

public import AZCondensed.Local.Iteration.Harmonic
public import AZCondensed.Local.Iteration.Chain
import AZCondensed.Local.Iteration.Sums

/-! # Affine excess and oscillation on concentric cubes. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed

open Local.Iteration

noncomputable section

section

variable (d : ℕ) [NeZero d]

variable (caccioppoli :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) w g →
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
          C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
            (oscillationScaled n (cube y n) w.toFun +
              (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal))
    (inherit :
      ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
        (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
        (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
        (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
        (_hs : 0 < s) (_hst : s ≤ t)
        (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
        let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
        Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
          homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
          homogenizationError y l s a σ ≤
            (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (partition :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (_hc : c ≤ n),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) u g →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
        HasZeroTraceDifferenceOn (cube y n) u v →
        let B := ⨆ j : {j // j ∈ cellIndex d c n},
          homogenizationError (y + (3 : ℝ) ^ c • fun i ↦ (j.1 i : ℝ)) c (1 / 16) a σ
        (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
          C * homogenizationError y n (1 / 16) a σ *
            Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
          C * σ⁻¹ * (B * (1 + B) *
            (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
            vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)))
variable (chain :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a b : ℤ), a ≤ b →
    ∀ (R : ℤ → Matrix.orthogonalGroup (Fin d) ℝ) (z : ℤ → Vec d),
    (∀ j ∈ Finset.Ioc a b, rotCube (R (j - 1)).1 (z (j - 1)) (j - 1) ⊆ rotCube (R j).1 (z j) j) →
    (∀ j ∈ Finset.Ioc a b, ∀ x ∈ rotCube (R (j - 1)).1 (z (j - 1)) (j - 1),
      ∀ y ∈ frontier (rotCube (R j).1 (z j) j), (3 : ℝ) ^ (j - 2) ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ (u : Vec d → ℝ) (v : ℤ → Vec d → ℝ), MemL2On (rotCube (R b).1 (z b) b) u →
    (∀ j ∈ Finset.Ioc a b, MemL2On (rotCube (R j).1 (z j) j) (v j) ∧
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.IsWeaklyHarmonicOn (rotCube (R j).1 (z j) j) (v j)) →
    let r := fun j ↦ (3 : ℝ) ^ (-j) * normalizedL2On (rotCube (R j).1 (z j) j) (fun x ↦ u x - v j x)
    oscillationScaled a (rotCube (R a).1 (z a) a) u ≤
      C * oscillationScaled b (rotCube (R b).1 (z b) b) u + C * ∑ j ∈ Finset.Ioc a b, r j ∧
    affineExcessScaled a (rotCube (R a).1 (z a) a) u ≤
      C * (3 : ℝ) ^ (-(b - a)) * affineExcessScaled b (rotCube (R b).1 (z b) b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j - a)) * r j)

include caccioppoli inherit partition chain

private theorem concentric_iteration_estimates :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    affineExcessScaled i (cube x i) u.toFun ≤
      C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
      C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
      C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
        oscillationScaled j (cube x j) u.toFun ∧
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal +
        C * ∑ j ∈ Finset.Ioc i b, eps j * oscillationScaled j (cube x j) u.toFun := by
  obtain ⟨A, hA, ha⟩ := harmonic_approximation_at_scale_of_inputs d caccioppoli inherit partition
  obtain ⟨D, hD, hchain⟩ := concentric_bounds_of_harmonic_comparators_of_inputs d chain
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  let C := D * max 1 A
  have hCD : D ≤ C := le_mul_of_one_le_right hD₀ (le_max_left ..)
  have hCA : D * A ≤ C := mul_le_mul_of_nonneg_left (le_max_right ..) hD₀
  refine ⟨C, hD.trans hCD, ?_⟩
  intro M cstar Cscalar hcstar hcscalar hscalar x b L hbL ω u g hu hN i hi eps
  have hB (j : ℤ) (_ : j ≤ b) : 0 ≤ eps j * oscillationScaled j (cube x j) u.toFun :=
    mul_nonneg (le_min zero_le_one (Real.sqrt_nonneg _)) (oscillationScaled_nonneg ..)
  have hδ : 0 ≤ (sizeDelta M b (cube x b) g).toReal := ENNReal.toReal_nonneg
  have hδtop : sizeDelta M b (cube x b) g ≠ ⊤ :=
    ((le_add_left le_rfl : sizeDelta M b (cube x b) g ≤ normalizedSize M b (cube x b) u g).trans_lt hN).ne
  have hnorm : (normalizedSize M b (cube x b) u g).toReal =
      oscillationScaled b (cube x b) u.toFun + (sizeDelta M b (cube x b) g).toReal := by
    rw [normalizedSize, ENNReal.toReal_add ENNReal.ofReal_ne_top hδtop,
      ENNReal.toReal_ofReal (oscillationScaled_nonneg ..)]
  have hv (j : ℤ) (hj : j ≤ b) := ha M cstar Cscalar hcstar hcscalar hscalar x b L hbL ω u g hu hN j hj
  obtain ⟨hE, hM⟩ := hchain A hA x b u.toFun _ _ u.memL2 hδ hB
    (fun j hj ↦ by
      obtain ⟨v, hhar, _, _, _, hdef⟩ := hv j hj
      exact ⟨v, hhar, by simpa only [mul_assoc] using hdef⟩) i hi
  rw [hnorm]
  have hEb : 0 ≤ affineExcessScaled b (cube x b) u.toFun :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg ..)
  have hsum : 0 ≤ ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
      oscillationScaled j (cube x j) u.toFun := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (hB j (Finset.mem_Ioc.1 hj).2)
  have hsum' : 0 ≤ ∑ j ∈ Finset.Ioc i b, eps j * oscillationScaled j (cube x j) u.toFun :=
    Finset.sum_nonneg fun j hj ↦ hB j (Finset.mem_Ioc.1 hj).2
  rw [Finset.sum_congr rfl fun j _ ↦ (mul_assoc ((3 : ℝ) ^ (-(j - i))) (eps j) _).symm] at hE
  exact ⟨hE.trans (by gcongr), hM.trans (by gcongr)⟩

/-- Equation (3.52). The excess decays with the affine weight, up to the forcing and weighted
defects. -/
theorem weighted_affine_excess_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    affineExcessScaled i (cube x i) u.toFun ≤
      C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
      C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
      C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
        oscillationScaled j (cube x j) u.toFun := by
  obtain ⟨C, hC, h⟩ := concentric_iteration_estimates d caccioppoli inherit partition chain
  exact ⟨C, zero_lt_one.trans_le hC, fun M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi ↦
    (h M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi).1⟩

/-- Lemma 3.7 (oscillation recurrence). The oscillation is bounded by the initial normalization and
the unweighted defects. -/
theorem oscillation_recurrence_of_inputs :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal +
        C * ∑ j ∈ Finset.Ioc i b, eps j * oscillationScaled j (cube x j) u.toFun := by
  obtain ⟨C, hC, h⟩ := concentric_iteration_estimates d caccioppoli inherit partition chain
  exact ⟨C, hC, fun M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi ↦
    (h M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi).2⟩

/-- Equation (3.53). The oscillation grows at most exponentially in the sum of the truncated errors. -/
theorem oscillation_iteration_le_of_inputs :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j) := by
  obtain ⟨C, hC, h⟩ := oscillation_recurrence_of_inputs d caccioppoli inherit partition chain
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨C, hC₀, ?_⟩
  intro M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi eps
  let O := fun j ↦ oscillationScaled j (cube x j) u.toFun
  have he (j : ℤ) : 0 ≤ eps j := le_min zero_le_one (Real.sqrt_nonneg _)
  have hrec (k : ℤ) (hk : k ≤ b) : O k ≤ C * (normalizedSize M b (cube x b) u g).toReal +
      ∑ j ∈ Finset.Ioc k b, (C * eps j) * O j := by
    simpa only [Finset.mul_sum, mul_assoc] using h M cstar Cs hc hCs hs x b L hb ω u g hu hN k hk
  simpa only [Finset.mul_sum] using le_exp_sum_of_backward_recurrence (fun j ↦ C * eps j) O
    (C * (normalizedSize M b (cube x b) u g).toReal) (by positivity) b
    (fun j _ ↦ mul_nonneg hC₀.le (he j)) hrec i hi

/-- Lemma 3.7.
The weighted excess and exponential oscillation bounds hold with one dimensional constant. -/
theorem affine_excess_on_concentric_cubes_of_inputs :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
    (∀ j : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
        sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
      Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
      (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
    ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
    ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
    IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
    normalizedSize M b (cube x b) u g < ⊤ →
    ∀ i : ℤ, i ≤ b →
    let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
    affineExcessScaled i (cube x i) u.toFun ≤
      C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
      C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
      C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
        oscillationScaled j (cube x j) u.toFun ∧
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j) := by
  obtain ⟨A, hA, hE⟩ := weighted_affine_excess_le_of_inputs d caccioppoli inherit partition chain
  obtain ⟨B, hB, hO⟩ := oscillation_iteration_le_of_inputs d caccioppoli inherit partition chain
  let C := max A B
  have hAC : A ≤ C := le_max_left ..
  have hBC : B ≤ C := le_max_right ..
  refine ⟨C, hA.trans_le hAC, ?_⟩
  intro M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi eps
  have he (j : ℤ) : 0 ≤ eps j := le_min zero_le_one (Real.sqrt_nonneg _)
  have hs₀ : 0 ≤ ∑ j ∈ Finset.Ioc i b, eps j := Finset.sum_nonneg fun j _ ↦ he j
  have hsum : 0 ≤ ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
      oscillationScaled j (cube x j) u.toFun :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by positivity) (he j)) (oscillationScaled_nonneg ..)
  have hEb : 0 ≤ affineExcessScaled b (cube x b) u.toFun :=
    mul_nonneg (by positivity) (affineExcessRaw_nonneg ..)
  have hδ : 0 ≤ (sizeDelta M b (cube x b) g).toReal := ENNReal.toReal_nonneg
  have hN₀ : 0 ≤ (normalizedSize M b (cube x b) u g).toReal := ENNReal.toReal_nonneg
  exact ⟨(hE M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi).trans (by gcongr),
    (hO M cstar Cs hc hCs hs x b L hb ω u g hu hN i hi).trans (by gcongr)⟩

end

end

end AZCondensed
