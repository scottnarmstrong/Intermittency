module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.compositionPotential

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Second.Local.Field
import IntermittentField.Second.Profiles.Marked
import IntermittentField.Second.Spectrum.Nondegenerate
import IntermittentField.Second.Witness.Estimates
import IntermittentField.Second.Witness.Main

/-! # Proof of the theorem `markedMoment_witness` (`sections/10-second.tex:92-140`)

If no rotation-invariant shell model has the law `μ₀` of `j_0`, the statement is empty. Otherwise
`I₀₁` is the constant of the covariance of one shell, the moments are the integrals (e.second.M) of
the profiles (`scprof_A`, `scprof_C`), and these are localized at `x_*` (`scwit_A`, `scwit_C`) and
computed by Plancherel's identity (`scwit_main`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

theorem markedMoment_witness (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (ShellField d)) :
    haveI : NeZero d := ⟨by omega⟩
    let e₁ : Vec d := Pi.single ⟨0, by omega⟩ 1
    ∃ I₀₁ : ℝ, 0 < I₀₁ ∧
      ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
        HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
        (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
      ∃ C : ℝ, ∀ k₀ : ℕ, ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
          shellResponseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
          fderiv ℝ (shellResponseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (Pi.single ⟨1, by omega⟩ 1)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            shellResponseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂M.P.toMeasure
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂M.P.toMeasure
        let r : ℝ := ((3 : ℝ) ^ k₀)⁻¹
        let d₀₁ : ℝ := 2 * (d + 1) * (d + 3) / ((3 : ℝ) ^ d * d * (d + 2) * (d + 4))
        |𝔐A + d₀₁ * I₀₁ * r ^ d| ≤ C * r ^ (d + 1) ∧
          |𝔐C k₀ (k₀ + 1)| + |𝔐C (k₀ + 1) k₀| ≤ C * r ^ (d + 2) := by
  intro e₁
  have : NeZero d := ⟨by omega⟩
  by_cases h : ∃ M : ABKModel d, ∃ γ cstar : ℝ, IsShellModel M γ cstar ∧ IsRotationInvariant M ∧
      M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ ↦ ⟨0, fun _ cstar _ _ γ _ M hM hR hlaw _ ↦
      (h ⟨M, γ, cstar, hM, hR, hlaw⟩).elim⟩⟩
  obtain ⟨M₀, γ₀, c₀, hM₀, hR₀, hlaw₀⟩ := h
  refine ⟨sospecI01 μ₀ hd, sospec_I01_pos hlaw₀ hM₀.2.2 hR₀ hd, ?_⟩
  rintro xstar hxstar 𝔥 h𝔥 hc hsupp ⟨c, haff⟩
  set i : Fin d := ⟨0, by omega⟩ with hi
  set j : Fin d := ⟨1, by omega⟩ with hj
  have hij : i ≠ j := by simp [hi, hj, Fin.ext_iff]
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := by
    simpa using cube_sub_two_subset (0 : Vec d) 0
  have hx := hAD hxstar
  have hDo : IsOpen (cube (0 : Vec d) 0) := soloc_cube (d := d) ▸ Metric.isOpen_ball
  obtain ⟨ϑ, hϑ, hϑs⟩ := Metric.eventually_nhds_iff_ball.1 (haff.and (hDo.mem_nhds hx))
  set φ₀ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1) with hφ₀
  set g : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ₀ y l) x (Pi.single l 1) with hg
  have hmem : ∀ y : Vec d, ‖y - xstar‖ < ϑ → y ∈ Metric.ball xstar ϑ := fun y hy ↦
    mem_ball_iff_norm.2 hy
  have hconst : ∀ y ∈ Metric.ball xstar ϑ, φ₀ y = Pi.single i 1 := by
    intro y hy
    have heq : 𝔥 =ᶠ[𝓝 y] fun z ↦ (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ ℝ) i) z + c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      rw [(hϑs z hz).1, single_dotProduct, one_mul]
      rfl
    funext l
    simp only [hφ₀]
    rw [heq.fderiv_eq, fderiv_add_const, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
  have hg0 : ∀ y, ‖y - xstar‖ < ϑ → g y = 0 := by
    intro y hy
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have heq : (fun z ↦ φ₀ z l) =ᶠ[𝓝 y] fun _ ↦ (Pi.single i 1 : Vec d) l := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hmem y hy)] with z hz
      rw [hconst z hz]
    rw [heq.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  have hφs : ∀ l, ContDiff ℝ (⊤ : ℕ∞) fun y ↦ φ₀ y l := fun l ↦
    (h𝔥.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  have hφc : Continuous φ₀ := continuous_pi fun l ↦ (hφs l).continuous
  obtain ⟨Φ, hΦ⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (h𝔥.continuous_fderiv (by simp))
  have hΦ' : ∀ y a, |φ₀ y a| ≤ Φ := fun y a ↦ by
    refine ((fderiv ℝ 𝔥 y).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hΦ y
  have hgc : Continuous g := continuous_finsetSum _ fun l _ ↦
    ((hφs l).continuous_fderiv (by simp)).clm_apply continuous_const
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro hc fun y hy ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have heq : (fun z ↦ φ₀ z l) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport 𝔥).isOpen_compl.mem_nhds hy] with z hz
      simp only [hφ₀, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply]
    rw [heq.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
  obtain ⟨Λ, hΛ⟩ := hgs.exists_bound_of_continuous hgc
  obtain ⟨C₁, hC₁, hA⟩ := scwit_A μ₀ hd j i hx hϑ hφc hΦ'
    (fun y hy ↦ hconst y (hmem y hy)) (fun y hy ↦ (hϑs y (hmem y hy)).2)
  obtain ⟨C₂, hC₂, hC⟩ := scwit_C μ₀ hd j i hx hϑ hΛ hg0
  refine ⟨2 * C₁ + 2 * C₂, fun k₀ cstar _ _ γ _ M hM hR hlaw m ↦ ?_⟩
  intro J V L φ lap𝔥 𝔐A 𝔐C r d₀₁
  have hs : PointRangeDependence M := hM.2.2
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hr3 : 0 < r / 3 := by positivity
  have hr3le : r / 3 ≤ r := by linarith
  have hr' : ((3 : ℝ) ^ (k₀ + 1))⁻¹ = r / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hk : k₀ ≠ k₀ + 1 := by omega
  constructor
  · have hAeq := (scprof_A M hM hlaw m hk i j hx h𝔥 hc (hsupp.trans hAD)).2
    change 𝔐A = _ at hAeq
    rw [hr'] at hAeq
    obtain ⟨hi1, h1⟩ := hA M hlaw hs hR r hr hr1 r (r / 3) hr le_rfl hr3 hr3le
    obtain ⟨hi2, h2⟩ := hA M hlaw hs hR r hr hr1 (r / 3) r hr3 hr3le hr le_rfl
    rw [scwit_main hlaw hs hR hd hij hr (Or.inl ⟨rfl, rfl⟩)] at h1
    rw [scwit_main hlaw hs hR hd hij hr (Or.inr ⟨rfl, rfl⟩)] at h2
    simp only [add_mulVec, dotProduct_add] at hAeq
    rw [integral_add hi1 hi2] at hAeq
    have e : d₀₁ * sospecI01 μ₀ hd * r ^ d =
        2 * (((d : ℝ) + 1) * (d + 3) / (d * (d + 2) * (d + 4)) *
          (((3 : ℝ) ^ d)⁻¹ * r ^ d * sospecI01 μ₀ hd)) := by
      simp only [d₀₁, div_eq_mul_inv, mul_inv]
      ring
    rw [hAeq, e]
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    have h5 : 0 ≤ C₂ * r ^ (d + 1) := mul_nonneg hC₂ (pow_nonneg hr.le _)
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  · have h01 := (scprof_C M hM hlaw m hk i j hx hgc).2
    have h10 := (scprof_C M hM hlaw m hk.symm i j hx hgc).2
    have e01 : 𝔐C k₀ (k₀ + 1) = -∫ y in cube (0 : Vec d) 0, g y *
        (soloc_U μ₀ j i (r / 3) xstar y ⬝ᵥ (soloc_W μ₀ j i r xstar y *ᵥ Pi.single i 1)) := by
      rw [← hr']
      exact h01
    have e10 : 𝔐C (k₀ + 1) k₀ = -∫ y in cube (0 : Vec d) 0, g y *
        (soloc_U μ₀ j i r xstar y ⬝ᵥ (soloc_W μ₀ j i (r / 3) xstar y *ᵥ Pi.single i 1)) := by
      rw [← hr']
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)) h10
      exact mul_right_comm _ _ _
    have h1 := hC M hlaw hs hR r hr hr1 (r / 3) r hr3 hr3le hr le_rfl
    have h2 := hC M hlaw hs hR r hr hr1 r (r / 3) hr le_rfl hr3 hr3le
    rw [e01, e10, abs_neg, abs_neg]
    have h3 : r ^ (2 * d) ≤ r ^ (d + 2) := pow_le_pow_of_le_one hr.le hr1 (by omega)
    have h4 := mul_le_mul_of_nonneg_left h3 hC₂
    have h5 : 0 ≤ C₁ * r ^ (d + 2) := mul_nonneg hC₁ (pow_nonneg hr.le _)
    linarith

end

end IntermittentField.Provider
