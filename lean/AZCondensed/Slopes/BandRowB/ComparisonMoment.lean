module

public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Slopes.BandRowB.CellDefect
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.Misc2.LadderArithmetic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! The auxiliary moment of the defect on a lower comparison cell. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Slopes

noncomputable section

/-- The nonnegative moment formula for the real-valued extended Lᵖ seminorm. -/
theorem band_nonneg_auxiliary_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r : ℝ} (hr : 0 < r) {f : Ω → ℝ} (hm : AEMeasurable f μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ ω, (ENNReal.ofReal (f ω)) ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hn] with ω hω
  rw [Real.enorm_of_nonneg hω]

/-- Equation (8.37). The lower-cell defect has a bounded auxiliary moment. The sum used in Minkowski
also gives an almost-everywhere measurable majorant. -/
theorem affine_comparison_cell_defect_moment_of_inputs
    (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J) (C₁ cstar : ℝ) (hC₁ : 1 ≤ C₁)
    (e_local_osc_defect :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (e_max_restriction :
      ∀ A : ℝ, 1 ≤ A → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p q : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (i j : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ q ∂M.P.toMeasure.completion) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
          ∀ (u : H1Function (cube y j)) (g : VectorL2 (cube y j)),
            IsNormalizedPair M j (cube y j) (coeffField M.nu j ω) u g →
            let V := cube z i
            let K := fun x ↦ coeffField M.nu j ω x - coeffField M.nu i ω x
            let g' := fun x ↦ g x + (u x - volumeAverage V u.toFun) • skewFieldDiv K x
            sizeDelta M i V (fun x ↦ g' x - g x) ≤ ENNReal.ofReal (Real.sqrt (q * γ) * D ω)) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
      let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
      ∀ a ∈ cellIndex d (j - 2) (L' - 2), ∀ ξ : Vec d, vecNorm ξ = 1 →
      let z : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a i : ℝ)
      let V := cube z j
      let u := fun ω ↦ harmonicCubeFun M 0 L' ω ξ
      let v := fun ω ↦ harmonicCubeFun M z j ω ξ
      let f (ω : ℤ → ShellField d) (x : Vec d) := (u ω x - volumeAverage V (u ω)) •
        skewFieldDiv (fun x ↦ coeffField M.nu L' ω x - coeffField M.nu j ω x) x
      let N (ω : ℤ → ShellField d) := ENNReal.ofReal (oscillationScaled j V (fun x ↦ u ω x - v ω x)) +
        sizeDelta M j V (f ω)
      let B := ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ))
      (∫⁻ ω, (N ω) ^ (2 * p) ∂M.P.toMeasure) ^ (1 / (2 * p)) ≤ B ∧
        ∃ X : (ℤ → ShellField d) → ℝ, AEMeasurable X M.P.toMeasure ∧
          (∀ᵐ ω ∂M.P.toMeasure, 0 ≤ X ω ∧ N ω ≤ ENNReal.ofReal (X ω)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂M.P.toMeasure) ^ (1 / (2 * p)) ≤ B := by
  obtain ⟨C₀, hC₀, hosc⟩ := e_local_osc_defect
  obtain ⟨Cₒ, δₒ, hCₒ, hδₒ, hδₒ', hosc⟩ := hosc 2 (by norm_num)
  obtain ⟨Cᵣ, δᵣ, hCᵣ, hδᵣ, hres⟩ := e_max_restriction 2 (by norm_num)
  obtain ⟨δⱼ, hδⱼ, hchoice⟩ := Maximal.exists_fluctuation_scale_gap C₁ hC₁
  let δ := min δₒ (min δᵣ δⱼ)
  let C := Cₒ * (C₁ + 3) * Real.sqrt 2 + Real.sqrt d * Cᵣ * (3 : ℝ) ^ Cᵣ * Real.sqrt 2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨C₀, C, δ, hC₀, by dsimp only [C]; positivity, lt_min hδₒ (lt_min hδᵣ hδⱼ),
    (min_le_left _ _).trans hδₒ', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' j a ha ξ hξ z V u v f N B
  have hC₀' : 256 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hγC₀ := (hγmax.trans (min_le_left _ _)).trans hδₒ'
  have hγlt : γ < 1 := hγC₀.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hh : 0 < h := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγlt).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hp₀ : 0 < p := by linarith
  have hp' : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hg := mul_pos hγ hhR
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hg.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hg)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hg.le, ← mul_assoc, one_pow]
    exact hrange.trans (inv_le_one_of_one_le₀ (by linarith))
  have hg := hchoice γ p C₀ n g₀ J k hC₀ hJ hk hγ
    ((hγmax.trans (min_le_right _ _)).trans (min_le_right _ _)) hγC₀ hp hrange hg₀ hg₁
  have hgap : h ≤ L' - j := hg.2.1
  have hΔ : ((L' - j : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) := hg.2.2.1.trans hg.2.2.2.1
  have hz : z ∈ cube 0 (L' - 2) := by rw [cube, zero_vadd]; exact ha
  let q := 2 * p
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hq₀ : 0 < q := by linarith
  let μ := M.P.toMeasure
  obtain ⟨D, hDm, hDmomt, hD⟩ := hres γ hγ ((hγmax.trans (min_le_right _ _)).trans (min_le_left _ _))
    M hM hR p q hp hp' hq le_rfl 0 z j L' hz hgap
  let D₀ : (ℤ → ShellField d) → ℝ := D
  have hDm' : AEMeasurable D₀ μ := (show NullMeasurable D₀ μ from hDm).aemeasurable
  have hD₀ : ∀ᵐ ω ∂μ, 1 ≤ D₀ ω := hD.mono fun _ hw ↦ hw.1
  have hN := affine_comparison_cell_defect_le_of_inputs hd M γ q hγ hγlt hq L' j hgap z hz D₀
    (hD.mono fun _ hw ↦ hw.2)
  let A (ω : ℤ → ShellField d) := oscillationScaled j V (fun x ↦ u ω x - vecDot ξ x)
  let At (ω : ℤ → ShellField d) := oscillationScaled j V (fun x ↦ v ω x - vecDot ξ x)
  let α := Real.sqrt d * Real.sqrt (q * γ)
  let X (ω : ℤ → ShellField d) := A ω + At ω + α * D₀ ω
  obtain ⟨hAm, hA⟩ := hosc γ hγ (hγmax.trans (min_le_left _ _)) p hp hrange M hM hR
    0 z L' j (by omega) (by simpa only [neg_div] using hΔ) (Or.inl ⟨hz, by omega⟩) (fun _ ↦ ξ) aemeasurable_const q hq le_rfl
  obtain ⟨hAtm, hAt⟩ := hosc γ hγ (hγmax.trans (min_le_left _ _)) p hp hrange M hM hR
    z z j j (by omega) (by simp [Real.rpow_nonneg hγ.le]) (Or.inr ⟨rfl, rfl⟩)
    (fun _ ↦ ξ) aemeasurable_const q hq le_rfl
  simp only [hξ, ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_const, measure_univ, mul_one] at hA hAt
  have hA₀ : ∀ ω, 0 ≤ A ω := fun _ ↦ oscillationScaled_nonneg _ _ _
  have hAt₀ : ∀ ω, 0 ≤ At ω := fun _ ↦ oscillationScaled_nonneg _ _ _
  have hAm' : AEMeasurable A μ := hAm
  have hAtm' : AEMeasurable At μ := hAtm
  have hXm : AEMeasurable X μ := (hAm'.add hAtm').add (hDm'.const_mul _)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω := hD₀.mono fun ω hω ↦
    add_nonneg (add_nonneg (hA₀ ω) (hAt₀ ω)) (mul_nonneg hα (zero_le_one.trans hω))
  have hNX : ∀ᵐ ω ∂μ, N ω ≤ ENNReal.ofReal (X ω) := by
    filter_upwards [hN, hD₀] with ω hw hDw
    have hh := hw ξ hξ
    change N ω ≤ ENNReal.ofReal (A ω + At ω) + ENNReal.ofReal (α * D₀ ω) at hh
    rwa [← ENNReal.ofReal_add (add_nonneg (hA₀ ω) (hAt₀ ω))
      (mul_nonneg hα (zero_le_one.trans hDw))] at hh
  have hMA : eLpNorm A (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (Cₒ * (1 + ((L' - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) := by
    rw [band_nonneg_auxiliary_moment hq₀ hAm' (ae_of_all _ hA₀)]
    simpa only [A, u, V] using hA
  have hMAt : eLpNorm At (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (Cₒ * Real.sqrt (q * γ)) := by
    rw [band_nonneg_auxiliary_moment hq₀ hAtm' (ae_of_all _ hAt₀)]
    simpa only [At, v, V, sub_self, Int.cast_zero, add_zero, mul_one] using hAt
  have hΔexp : Real.sqrt γ * ((L' - j : ℤ) : ℝ) ≤ 1 := by
    have hpos := Real.sqrt_pos.2 hγ
    have hx := mul_le_mul_of_nonneg_left hΔ hpos.le
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow,
      mul_inv_cancel₀ hpos.ne'] at hx
    exact hx
  have hMD : eLpNorm D₀ (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (Cᵣ * (3 : ℝ) ^ Cᵣ) := by
    rw [band_nonneg_auxiliary_moment hq₀ hDm' (hD₀.mono fun _ hh ↦ by linarith),
      ← conditional_lintegral_completion μ _ (hDm'.ennreal_ofReal.pow_const q)]
    refine hDmomt.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCᵣ.le))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc, ← Int.cast_sub]
    exact (mul_le_mul_of_nonneg_left hΔexp hCᵣ.le).trans_eq (mul_one Cᵣ)
  let Λ := Cₒ * (1 + ((L' - j : ℤ) : ℝ)) * Real.sqrt (q * γ) + Cₒ * Real.sqrt (q * γ) +
    α * (Cᵣ * (3 : ℝ) ^ Cᵣ)
  have hMX : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal Λ := by
    have hq' : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
    have htri : eLpNorm (A + At + α • D₀) (ENNReal.ofReal q) μ ≤
        eLpNorm (A + At) (ENNReal.ofReal q) μ + eLpNorm (α • D₀) (ENNReal.ofReal q) μ := eLpNorm_add_le hq' 
    have htri' : eLpNorm (A + At) (ENNReal.ofReal q) μ ≤
        eLpNorm A (ENNReal.ofReal q) μ + eLpNorm At (ENNReal.ofReal q) μ := eLpNorm_add_le hq' 
    calc
      _ ≤ _ := htri
      _ ≤ (ENNReal.ofReal (Cₒ * (1 + ((L' - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) +
          ENNReal.ofReal (Cₒ * Real.sqrt (q * γ))) +
          ENNReal.ofReal α * ENNReal.ofReal (Cᵣ * (3 : ℝ) ^ Cᵣ) := by
        refine add_le_add (htri'.trans (add_le_add hMA hMAt)) ?_
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg hα]
        exact mul_le_mul' le_rfl hMD
      _ = _ := by
        dsimp only [Λ]
        have h₁ : 0 ≤ Cₒ * (1 + ((L' - j : ℤ) : ℝ)) * Real.sqrt (q * γ) :=
          mul_nonneg (mul_nonneg (by linarith) (add_nonneg zero_le_one (by exact_mod_cast (show 0 ≤ L' - j by omega))))
            (Real.sqrt_nonneg _)
        have h₂ : 0 ≤ Cₒ * Real.sqrt (q * γ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        rw [← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_add h₁ h₂,
          ← ENNReal.ofReal_add (add_nonneg h₁ h₂) (by positivity)]
  have hC : Λ ≤ C * (p + (h : ℝ)) * Real.sqrt (p * γ) := by
    have hs : Real.sqrt (q * γ) = Real.sqrt 2 * Real.sqrt (p * γ) := by
      dsimp only [q]
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hΔ₂ : 2 + ((L' - j : ℤ) : ℝ) ≤ (C₁ + 3) * (p + (h : ℝ)) := by
      have hh' : 1 ≤ p + (h : ℝ) := by linarith
      have he : ((L' - j : ℤ) : ℝ) ≤ (C₁ + 1) * (p + (h : ℝ)) := hg.2.2.1
      linarith only [he, hh']
    have hCᵣ₃ : 0 ≤ Real.sqrt d * Cᵣ * (3 : ℝ) ^ Cᵣ * Real.sqrt 2 := by positivity
    dsimp only [Λ, α, C]
    rw [hs]
    calc
      _ = (Cₒ * (2 + ((L' - j : ℤ) : ℝ)) * Real.sqrt 2 +
          Real.sqrt d * Cᵣ * (3 : ℝ) ^ Cᵣ * Real.sqrt 2) * Real.sqrt (p * γ) := by ring
      _ ≤ (Cₒ * (C₁ + 3) * Real.sqrt 2 * (p + (h : ℝ)) +
          Real.sqrt d * Cᵣ * (3 : ℝ) ^ Cᵣ * Real.sqrt 2 * (p + (h : ℝ))) *
            Real.sqrt (p * γ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        refine add_le_add ?_ (le_mul_of_one_le_right hCᵣ₃ (by linarith))
        calc
          _ ≤ Cₒ * ((C₁ + 3) * (p + (h : ℝ))) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ₂ (by linarith)) (Real.sqrt_nonneg _)
          _ = _ := by ring
      _ = _ := by ring
  have hXB : (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂μ) ^ (1 / q) ≤ B := by
    rw [← band_nonneg_auxiliary_moment hq₀ hXm hX₀]
    exact hMX.trans (ENNReal.ofReal_le_ofReal hC)
  exact ⟨(ENNReal.rpow_le_rpow (lintegral_mono_ae (hNX.mono fun _ hw ↦
    ENNReal.rpow_le_rpow hw hq₀.le)) (by positivity)).trans hXB,
    X, hXm, hX₀.and hNX, hXB⟩

end

end AZCondensed.Slopes
