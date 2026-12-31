module

public import AZCondensed.TwoLevel.Comparison.Equation
public import AZCondensed.Frozen.Defs.normalizedSize
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
import AZCondensed.TwoLevel.Comparison.Range
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.TwoLevel.Comparison.ResidualData

/-! # The 16p gradient moment of the parent-child difference -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.TwoLevel

private theorem oscillationScaled_ae_eq {d : ℕ} {S : Set (Vec d)} (j : ℤ)
    {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict S] g) :
    oscillationScaled j S f = oscillationScaled j S g := by
  have ha : volumeAverage S f = volumeAverage S g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  rw [oscillationScaled, oscillationScaled, ha]
  congr 1
  apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

private theorem sizeDelta_ae_eq {d : ℕ} (M : ABKModel d) (j : ℤ)
    {S : Set (Vec d)} {f g : Vec d → Vec d} (h : f =ᵐ[volume.restrict S] g) :
    sizeDelta M j S f = sizeDelta M j S g := by
  unfold sizeDelta holderHalfSeminorm
  congr 1
  apply iInf_congr
  intro F
  apply le_antisymm
  · exact le_iInf fun hF ↦ iInf_le _ (hF.trans h.symm)
  · exact le_iInf fun hF ↦ iInf_le _ (hF.trans h)

/-- Proposition 7.3 (difference energy). The normalized gradient of the parent-child difference has
the 16p moment bound on all the cubes in the interior chain. -/
theorem twoLevel_difference_energy_of_inputs (d : ℕ) (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (local_sigma :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
      sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
      ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
        8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (forced_energy :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z x : Vec d) (m j : ℤ), x ∈ cube z (m - 2) →
    3 ≤ m - j → ((m - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ (U : (ℤ → ShellField d) → H1Function (cube z m)) (g : (ℤ → ShellField d) → VectorL2 (cube z m)),
    (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) (U ω) (g ω)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x j) (U ω).grad)) ^ (4 * q / 3)
          ∂M.P.toMeasure) ^ (3 / (4 * q)) ≤
      ENNReal.ofReal C *
        (∫⁻ ω, (normalizedSize M m (cube z m) (U ω) (g ω)) ^ (2 * q) ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (local_drift :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m L₁ c : ℤ), n + 2 ≤ c →
    ∀ (_hML : blockLength γ ≤ m - L₁) (_hLc : (J : ℤ) * blockLength γ ≤ L₁ - c),
    m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    ∀ (_hz : z ∈ cube 0 (m - 2)), z' - z ∈ cube 0 (L₁ - 2) →
    ∀ (_hS : cube z L₁ ⊆ cube 0 m) (_hD : cube z' c ⊆ cube z L₁),
    ∀ (ξ : Vec d) (q : ℝ), 1 ≤ q → q ≤ A * p →
      (∫⁻ ω,
        let u := harmonicCubeFun M 0 m ω ξ
        let w_pc := twoLevelDifference M m L₁ z ω ξ
        let g_b : Vec d → Vec d := fun x ↦
          (u x - volumeAverage (cube z L₁) u) •
            DivergenceFormProcess.Decay.skewFieldDiv
              (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L₁ ω y) x
        (ENNReal.ofReal (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled
          L₁ (cube z L₁) w_pc) + sizeDelta M L₁ (cube z L₁) g_b) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Book.Ch02.vecNorm ξ * Real.sqrt (q * γ))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k k' : Fin d → ℤ,
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun l ↦ (k l : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun l ↦ (k' l : ℝ)
    z ∈ cube 0 (m - 2) → z' - z ∈ cube 0 (L₁ - 2) →
    cube z L₁ ⊆ cube 0 m → cube z' c ⊆ cube z L₁ →
    ∀ (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
    ∀ i : ℤ, c < i → i ≤ L₁ - 3 →
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M c)) *
        (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube z' i)
          (harmonicCubeGrad M 0 m ω ξ -
            harmonicCubeGrad M z L₁ ω (matVecMul (freshPairMatrix M 0 z m L₁ ω) ξ)))) ^ (16 * p)
          ∂M.P.toMeasure) ^ (1 / (16 * p)) ≤ ENNReal.ofReal (C * Real.sqrt (p * γ)) := by
  classical
  obtain ⟨Cσ, hCσ, δσ, hδσ, _, Hσ⟩ := local_sigma
  obtain ⟨Cf, hCf, Hf⟩ := forced_energy
  obtain ⟨C₁, δ₁, hC₁, hδ₁, _, Hf⟩ := Hf 12 (by norm_num)
  obtain ⟨Cb, hCb, Hb⟩ := local_drift
  obtain ⟨C₂, δ₂, hC₂, hδ₂, _, Hb⟩ := Hb 24 (by norm_num)
  obtain ⟨δ, hδ, Hδ⟩ := exists_twoLevel_scale_bounds J (by omega)
  let C₀ := max Cσ (max Cf Cb)
  have hcσ : Cσ ≤ C₀ := le_max_left ..
  have hcf : Cf ≤ C₀ := (le_max_left Cf Cb).trans (le_max_right ..)
  have hcb : Cb ≤ C₀ := (le_max_right Cf Cb).trans (le_max_right ..)
  have hc₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hCσ.trans hcσ
  have hpos : 0 < max 256 (3 * (J : ℝ)) := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  let δ₀ := min (min δ (1 / 4)) (min δσ (min δ₁ δ₂))
  refine ⟨C₀, hc₀, 2 * C₁ * C₂ * Real.sqrt 24, min δ₀ C₀⁻¹, ?_,
    lt_min (lt_min (lt_min hδ (by norm_num)) (lt_min hδσ (lt_min hδ₁ hδ₂)))
      (inv_pos.mpr (hpos.trans_le hc₀)), min_le_right .., ?_⟩
  · have hs : (1 : ℝ) ≤ Real.sqrt 24 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 24 by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hC₁) hC₂) hs
  intro γ hγ hγmax p hp hpγ M hM hR n m L c hc hm hL hgap k k' z z' hz hz' hS hD ξ hξ i hci hiL
  have hγ₀ : γ ≤ δ₀ := hγmax.trans (min_le_left ..)
  have hγ₁ : γ ≤ min δ (1 / 4) := hγ₀.trans (min_le_left ..)
  have hγ₂ : γ ≤ min δσ (min δ₁ δ₂) := hγ₀.trans (min_le_right ..)
  have hpγ' : p ^ 2 * γ * blockLength γ ≤ 1 :=
    hpγ.trans (inv_le_one_of_one_le₀
      ((by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left ..).trans hc₀)))
  obtain ⟨hh, hgapγ, _, _⟩ := Hδ γ hγ hγ₁ p hp hpγ'
  have hmL : L ≤ m := by omega
  have hcenter : z' ∈ cube z (L - 2) := by
    rw [Prelim.mem_cube_iff_coord] at hz' ⊢
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using hz'
  have hiS := twoLevel_inner_cube_subset hcenter (show i < L by omega)
  have hgap' : ((L - i : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) := by
    refine le_trans ?_ hgapγ
    exact_mod_cast (show L - i ≤ 3 * (J : ℤ) * blockLength γ by omega)
  let u := fun ω ↦ harmonicCubeFun M 0 m ω ξ
  let G := fun ω ↦ harmonicCubeGrad M 0 m ω ξ -
    harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) ξ)
  let gb := fun ω x ↦ (u ω x - volumeAverage (cube z L) (u ω)) •
    DivergenceFormProcess.Decay.skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x
  have hrep := fun ω ↦ twoLevel_difference_equation M m L hmL z hS ω ξ
  choose W hW hG hgb hweak _ using hrep
  let g (ω : ℤ → ShellField d) := (hgb ω).toLp (gb ω)
  have hg (ω : ℤ → ShellField d) : (g ω : Vec d → Vec d) =ᵐ[volume.restrict (cube z L)] gb ω :=
    (hgb ω).coeFn_toLp
  have hsolution : ∀ᵐ ω ∂M.P.toMeasure,
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube z L) (W ω) (g ω) := by
    refine Filter.Eventually.of_forall fun ω φ ↦ ?_
    have he := integral_congr_ae ((hg ω).mono fun x hx ↦ congrArg (vecDot · (φ.toH1Function.grad x)) hx)
    rw [he]
    exact hweak ω φ
  have hgrad_eq (ω : ℤ → ShellField d) :
      vectorNormalizedL2On (cube z' i) (W ω).grad = vectorNormalizedL2On (cube z' i) (G ω) := by
    unfold vectorNormalizedL2On
    exact Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset hiS (hG ω)).mono fun x hx ↦ congrArg euclideanNorm hx)
  have hsize (ω : ℤ → ShellField d) : normalizedSize M L (cube z L) (W ω) (g ω) =
      ENNReal.ofReal (oscillationScaled L (cube z L) (twoLevelDifference M m L z ω ξ)) +
        sizeDelta M L (cube z L) (gb ω) := by
    unfold normalizedSize
    rw [oscillationScaled_ae_eq L (hW ω), sizeDelta_ae_eq M L (hg ω)]
  have hforced := Hf γ hγ (hγ₂.trans ((min_le_right ..).trans (min_le_left ..))) p hp
    (hpγ.trans (inv_anti₀ (hpos.trans_le hCf) hcf))
    M hM hR z z' L i hcenter (by omega) hgap' W g hsolution (12 * p) (by linarith only [hp]) le_rfl
  have halg : 4 * (12 * p) / 3 = 16 * p := by ring
  have halg' : 3 / (4 * (12 * p)) = 1 / (16 * p) := by
    have : p ≠ 0 := by linarith only [hp]
    field_simp; ring
  rw [halg, halg', show 2 * (12 * p) = 24 * p by ring] at hforced
  simp_rw [hgrad_eq, hsize] at hforced
  have hdrift := Hb γ hγ (hγ₂.trans ((min_le_right ..).trans (min_le_right ..))) p hp
    (hpγ.trans (inv_anti₀ (hpos.trans_le hCb) hcb))
    M hM hR n m L c hc hm hL hgap k k' hz hz' hS hD ξ (24 * p) (by linarith only [hp]) le_rfl
  rw [hξ, mul_one] at hdrift
  have hbound := (Hσ γ hγ (hγ₂.trans (min_le_left ..)) p hp
    (hpγ.trans (inv_anti₀ (hpos.trans_le hCσ) hcσ))
    M hM hR c i (by omega) (by omega)).2.1
  have hσc : 0 < sigmaBar M c := (Annealed.sigmaBar M c).2
  have hσi : 0 < sigmaBar M i := (Annealed.sigmaBar M i).2
  have hnorm : Real.sqrt (M.nu / sigmaBar M c) ≤ 2 * Real.sqrt (M.nu / sigmaBar M i) := by
    calc
      _ ≤ Real.sqrt (4 * (M.nu / sigmaBar M i)) := by
        apply Real.sqrt_le_sqrt
        rw [← mul_div_assoc, div_le_div_iff₀ hσc hσi]
        exact (mul_le_mul_of_nonneg_left hbound M.nu_pos.le).trans_eq (by ring)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  change ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M c)) * _ ≤ _
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hnorm) le_rfl).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  refine (mul_le_mul' le_rfl (hforced.trans (mul_le_mul' le_rfl hdrift))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hC₁), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [show 24 * p * γ = 24 * (p * γ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
  ring

end AZCondensed.TwoLevel
