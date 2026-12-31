module

public import LagrangianIntermittency.PathWings.Tilt.Bounds
public import LagrangianIntermittency.PathWings.Tilt.Moments
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Similarity.Moments.Sigma
import LagrangianIntermittency.Similarity.Share.Cells
import LagrangianIntermittency.Similarity.WingsGradient.Cube
import IntermittentField.Exponents.Conventions.Real

/-! # `(e.sim.input)` for the increment and its maximum (`sections/04:104-107`)

For `Z = 3^{-n}|𝖬_{τ_n}|` and `Z = 3^{-n}𝖬*_{τ_n}`, under the joint law and a slope law `π ∈ {σ, δ_{±e_i}}`,
`𝔼[Z^t] = 3^{-nt} S^L_t(m,n)` (resp. `S^{L,*}`), or `(m,n;ξ)`. Theorem 3.1(b) and Corollary 3.3(a), (b) in
the form of `ljwing_bounds` then give, with `F = A_d`, `(β, v) = (a, b)`,
`|log 𝔼[Z^t] − F(t)H| ≤ C' t² (1 + H/h)` for `2 ≤ t ≤ c₁ (γh)^{-1/2}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter AnomalousScaling IntermittentField
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- The constant `K = C(1 + log(1+R)) + log C − log c + 1 ≥ 1` of `ljwing_sim_core`. -/
theorem ljwing_K_ge_one {c C R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    1 ≤ C * (1 + Real.log (1 + max R 0)) + Real.log C - Real.log c + 1 := by
  have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + max R 0 by linarith [le_max_right R 0])
  have h2 := Real.log_nonneg hC
  have h3 := Real.log_nonpos hc.le hc1
  nlinarith

private theorem ljwing_sim_restrict_to_axes
    {P : ℝ → ℝ → ℝ → (γ : ℝ) → (0 < γ ∧ γ ≤ 1 / 32) → Measure (Vec d) → Prop}
    (h : ∃ cs : ℝ, 0 < cs ∧ cs ≤ 1 ∧ ∀ R : ℝ, ∃ g C : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ g →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π],
        ljwing_IsSlopeLawOn (fun ξ ↦ ∃ i : Fin d, ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d))) π →
        P cs R C γ hγ π) :
    ∃ cs : ℝ, 0 < cs ∧ cs ≤ 1 ∧ ∀ R : ℝ, ∃ g C : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ g →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π → P cs R C γ hγ π := by
  obtain ⟨cs, hcs, hcs1, h⟩ := h
  refine ⟨cs, hcs, hcs1, fun R ↦ ?_⟩
  obtain ⟨g, C, hg, hg1, hC, h⟩ := h R
  exact ⟨g, C, hg, hg1, hC, fun γ hγ hγR π _ hπ ↦ h γ hγ hγR π (ljwing_slopeLaw_axis hπ)⟩

/-- Moment control for slope laws supported by the given fixed-slope lower bound. -/
theorem ljwing_sim_lag_of_axis_lower (star : Bool) (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    {S : Vec d → Prop} (hunit : ∀ ξ, S ξ → Homogenization.Book.Ch02.vecNorm ξ = 1)
    (hlower :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, S ξ →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLawOn S π →
    ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
    ∀ m n : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ t : ℝ, 2 ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H : ℝ := height M.nu γ cstar m n
      let μ : ℝ≥0∞ := ∫⁻ y, (bif star then ljwing_obsMax else ljwing_obsInc) M m n (y.1.1, y.2) ^ t
        ∂ljwing_law M hM hcstar.1 hd hγ π m
      0 < μ ∧ μ < ⊤ ∧
        |Real.log μ.toReal - (d / (2 * (d + 2)) * t + 1 / (d + 2) / 2 * t ^ 2) * H| ≤
          C' * t ^ 2 * (1 + H / blockLength κ γ) := by
  obtain ⟨cs, c, C, hcs, hcs1, hc, hc1, hC, hb⟩ := ljwing_bounds_of_axis_lower d hd cstar hcstar κ hκ hunit hlower
  refine ⟨cs, hcs, hcs1, fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR1, hb'⟩ := hb (max R 0)
  obtain ⟨γ₀, hγ₀, -, hthr⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min γR γ₀, C * (1 + Real.log (1 + max R 0)) + Real.log C - Real.log c + 1,
    lt_min hγR hγ₀, (min_le_left _ _).trans hγR1, ljwing_K_ge_one hc hc1 hC, ?_⟩
  intro γ hγ hγγ π _ hπ M hM hrot m n hnm hρ t ht2 htc H μ
  have hh : 1 ≤ (blockLength κ γ : ℝ) := (hthr γ hγ.1 (hγγ.trans (min_le_right _ _))).1
  have hρ' : molecularRatio M.nu γ cstar (n + 2) ≤ max R 0 := hρ.trans (le_max_left _ _)
  obtain ⟨hR0, hH0⟩ := ljwing_RH_nonneg hcstar ⟨hγ.1, hγ.2.trans (by norm_num)⟩ M.nu_pos.le hnm hρ'
  have hB := hb' γ hγ (hγγ.trans (min_le_left _ _)) M hM hrot n m hnm hρ' t ht2 htc
  have : NeZero d := ⟨by omega⟩
  have ht0 : 0 ≤ t := by linarith
  -- the quenched function of the observable, with its bounds for `σ` and for `δ_ξ`
  obtain ⟨f, hf, hmom, hAvg, hfix⟩ : ∃ f : (ℤ → ShellField d) × Vec d → ℝ≥0∞, Measurable f ∧
      μ = ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * t)) * ∫⁻ q, f q ∂(M.P.toMeasure.prod π) ∧
      ljwing_Bnd c C t (growthExponent d t * H)
        (C / blockLength κ γ * growthExponent d t * heightError (max R 0) H)
        (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * t)) * ∫⁻ ξ, ∫⁻ ω,
          f (ω, WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂M.P.toMeasure ∂sphereProb d) ∧
      ∀ ξ : Vec d, S ξ →
        ljwing_Bnd c C t (growthExponent d t * H)
          (C / blockLength κ γ * growthExponent d t * heightError (max R 0) H)
          (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * t)) * ∫⁻ ω, f (ω, ξ) ∂M.P.toMeasure) := by
    cases star
    · exact ⟨_, Paths.measurable_quenchedLagStructureFn M hM hcstar.1 hd hγ t m n,
        ljwing_mom_inc M hM hcstar.1 hd hγ π m n ht0, hB.1, fun ξ hξ ↦ (hB.2.2.2 ξ hξ).1⟩
    · exact ⟨_, Paths.measurable_quenchedLagMaxStructureFn M hM hcstar.1 hd hγ t m n,
        ljwing_mom_max M hM hcstar.1 hd hγ π m n ht0, hB.2.1, fun ξ hξ ↦ (hB.2.2.2 ξ hξ).2.1⟩
  have hA : d / (2 * (d + 2)) * t + 1 / (d + 2) / 2 * t ^ 2 = growthExponent d t :=
    (WingsGradient.growthExponent_eq d t).symm
  rw [hA]
  have key := fun X (hX : μ = ENNReal.ofReal 1 * X) hB ↦
    ljwing_sim_core (Mom := μ) (X := X) (κ := 1) (A' := growthExponent d t * H) (H := H) d one_pos hc hc1 hC
      ht2 hH0 hh hR0 hX hB
  rcases ljwing_slope_cases_on M.P.toMeasure hπ hf with h | ⟨ξ, hξ, h⟩
  · obtain ⟨a, b, e⟩ := key _
      (by rw [ENNReal.ofReal_one, one_mul]; exact hmom.trans (by rw [h])) hAvg
    exact ⟨a, b, by simpa using e⟩
  · obtain ⟨a, b, e⟩ := key _ (by rw [ENNReal.ofReal_one, one_mul]; exact hmom.trans (by rw [h]))
      (hfix ξ hξ)
    exact ⟨a, b, by simpa using e⟩

/-- `(e.sim.input)` for `Z = 3^{-n}|𝖬_{τ_n}|` (`star = false`) and `Z = 3^{-n}𝖬*_{τ_n}`
(`star = true`). -/
theorem ljwing_sim_lag (star : Bool) (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π →
    ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
    ∀ m n : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ t : ℝ, 2 ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H : ℝ := height M.nu γ cstar m n
      let μ : ℝ≥0∞ := ∫⁻ y, (bif star then ljwing_obsMax else ljwing_obsInc) M m n (y.1.1, y.2) ^ t
        ∂ljwing_law M hM hcstar.1 hd hγ π m
      0 < μ ∧ μ < ⊤ ∧
        |Real.log μ.toReal - (d / (2 * (d + 2)) * t + 1 / (d + 2) / 2 * t ^ 2) * H| ≤
          C' * t ^ 2 * (1 + H / blockLength κ γ) :=
  ljwing_sim_restrict_to_axes (ljwing_sim_lag_of_axis_lower star d hd cstar hcstar κ hκ
    (fun _ ⟨_, hξ⟩ ↦ ljwing_vecNorm_axis hξ) (ljwing_axis_lower_on d hd cstar hcstar κ hκ))

/-- `(2τ_nσ̄_m)^{-t} = κ_t · 3^{-2nt}` with `κ_t = ((2σ̄_m/σ̄_n)^t)⁻¹`, in `ℝ≥0∞`. -/
theorem ljwing_diss_factor (M : ABKModel d) (n m : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m) ^ t)⁻¹ =
      ENNReal.ofReal ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ *
        ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * (2 * t))) := by
  have hσpos := LagrangianIntermittency.Share.sigmaBar_pos M n
  have hσpos' := LagrangianIntermittency.Share.sigmaBar_pos M m
  set r : ℝ := 2 * (sigmaBar M m / sigmaBar M n) with hr
  have hrpos : 0 < r := by positivity
  have hκpos : 0 < (r ^ t)⁻¹ := by positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * n) := by positivity
  have e1 : 2 * diffusiveTime M n * sigmaBar M m = (3 : ℝ) ^ (2 * n) * r := by
    unfold diffusiveTime; rw [hr]; field_simp
  have e2 : ((3 : ℝ) ^ (2 * n)) ^ t = (3 : ℝ) ^ (((2 * n : ℤ) : ℝ) * t) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  have e3 : (3 : ℝ) ^ (-(n : ℝ) * (2 * t)) = (((3 : ℝ) ^ (2 * n)) ^ t)⁻¹ := by
    rw [e2, ← Real.rpow_neg (by norm_num)]; congr 1; push_cast; ring
  rw [e1, ENNReal.ofReal_rpow_of_nonneg (by positivity) ht,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hκpos.le, e3,
    Real.mul_rpow h3.le hrpos.le]
  congr 1
  field_simp

/-- The final arithmetic of `ljwing_sim_diss`. -/
theorem ljwing_diss_final {M : ABKModel d} {n m : ℤ} {t H h K a A : ℝ}
    (hL : |Real.log (sigmaBar M m / sigmaBar M n) - H| ≤ 1) (ht : 1 ≤ t) (hH : 0 ≤ H) (hh : 1 ≤ h)
    (ha : a ≤ |Real.log ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ + A - (A - t * H)| +
      K * (2 * t) ^ 2 * (1 + H / h)) :
    a ≤ (4 * K + Real.log 2 + 1) * t ^ 2 * (1 + H / h) := by
  have hσpos := LagrangianIntermittency.Share.sigmaBar_pos M n
  have hσpos' := LagrangianIntermittency.Share.sigmaBar_pos M m
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrpos : 0 < 2 * (sigmaBar M m / sigmaBar M n) := by positivity
  have hlogκ : |Real.log ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ + t * H| ≤ t * Real.log 2 + t := by
    have h1 : Real.log ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ =
        -(t * (Real.log 2 + Real.log (sigmaBar M m / sigmaBar M n))) := by
      rw [Real.log_inv, Real.log_rpow hrpos, Real.log_mul (by norm_num) (by positivity)]
    have h2 := abs_le.1 hL
    rw [abs_le]
    constructor <;> nlinarith [h2.1, h2.2, mul_nonneg (by linarith : (0 : ℝ) ≤ t) hl2]
  have hW : 1 ≤ 1 + H / h := by
    have : 0 ≤ H / h := div_nonneg hH (by linarith)
    linarith
  have e : Real.log ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ + A - (A - t * H) =
      Real.log ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ + t * H := by ring
  rw [e] at ha
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have h4 : (t * Real.log 2 + t) ≤ (Real.log 2 + 1) * t ^ 2 := by nlinarith
  have h5 : (Real.log 2 + 1) * t ^ 2 ≤ (Real.log 2 + 1) * t ^ 2 * (1 + H / h) := by
    have : 0 ≤ (Real.log 2 + 1) * t ^ 2 := by positivity
    nlinarith
  nlinarith

/-- Moment control for slope laws supported by the given fixed-slope lower bound. -/
theorem ljwing_sim_diss_of_axis_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    {S : Vec d → Prop} (hunit : ∀ ξ, S ξ → Homogenization.Book.Ch02.vecNorm ξ = 1)
    (hlower :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, S ξ →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLawOn S π →
    ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
    ∀ G : (ℤ → ShellField d) → Vec d → Vec d → Vec d,
    (Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2) →
    ∀ m n : ℤ, (∀ ω ξ, G ω ξ =ᵐ[volume.restrict (cube 0 m)]
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) →
    n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ t : ℝ, 1 ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H : ℝ := height M.nu γ cstar m n
      let μ : ℝ≥0∞ := ∫⁻ y, ljwing_obsDiss M G m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hcstar.1 hd hγ π m
      0 < μ ∧ μ < ⊤ ∧
        |Real.log μ.toReal - 2 * (1 / (d + 2)) * t * (t - 1) * H| ≤
          C' * t ^ 2 * (1 + H / blockLength κ γ) := by
  obtain ⟨cs, c, C, hcs, hcs1, hc, hc1, hC, hb⟩ := ljwing_bounds_of_axis_lower d hd cstar hcstar κ hκ hunit hlower
  refine ⟨cs / 2, by positivity, by linarith, fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR1, hb'⟩ := hb (max R 0)
  obtain ⟨γ₀, hγ₀, -, hthr⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  obtain ⟨γs, hγs, -, hσ⟩ := limomA_sigma d hd cstar hcstar
  set K : ℝ := C * (1 + Real.log (1 + max R 0)) + Real.log C - Real.log c + 1 with hKdef
  have hK : 1 ≤ K := ljwing_K_ge_one hc hc1 hC
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨min (min γR γ₀) γs, 4 * K + Real.log 2 + 1, lt_min (lt_min hγR hγ₀) hγs,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hγR1, by linarith, ?_⟩
  intro γ hγ hγγ π _ hπ M hM hrot G hG m n hae hnm hρ t ht1 htc H μ
  have hγ1 : γ ≤ γR := hγγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 : γ ≤ γ₀ := hγγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ3 : γ ≤ γs := hγγ.trans (min_le_right _ _)
  have hh : 1 ≤ (blockLength κ γ : ℝ) := (hthr γ hγ.1 hγ2).1
  have hρ' : molecularRatio M.nu γ cstar (n + 2) ≤ max R 0 := hρ.trans (le_max_left _ _)
  obtain ⟨hR0, hH0⟩ := ljwing_RH_nonneg hcstar ⟨hγ.1, hγ.2.trans (by norm_num)⟩ M.nu_pos.le hnm hρ'
  have hp2 : 2 ≤ 2 * t := by linarith
  have hpc : 2 * t ≤ cs * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by linarith
  obtain ⟨-, -, hAvg, hfix⟩ := hb' γ hγ hγ1 M hM hrot n m hnm hρ' (2 * t) hp2 hpc
  have hmom := ljwing_mom_diss M hM hcstar.1 hd hγ π m n hG hae (t := t) (by linarith)
  have hfac := ljwing_diss_factor M n m (t := t) (by linarith)
  have hκpos : 0 < ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ := by
    have := LagrangianIntermittency.Share.sigmaBar_pos M n
    have := LagrangianIntermittency.Share.sigmaBar_pos M m
    positivity
  have hA : 2 * (1 / (d + 2)) * t * (t - 1) * H = growthExponent d (2 * t) * H - t * H := by
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    rw [WingsGradient.growthExponent_eq]; field_simp; ring
  rw [hA]
  have key := fun X (hX : μ = ENNReal.ofReal ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ * X) hB ↦
    ljwing_sim_core (Mom := μ) (X := X) (κ := ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹) (A' := growthExponent d (2 * t) * H - t * H)
      (H := H) d hκpos hc hc1 hC hp2 hH0 hh hR0 hX hB
  have hL := (hσ γ hγ.1 hγ3 M hM hrot).1 n m hnm
  have hfin := fun a (ha : _) ↦ ljwing_diss_final (M := M) (n := n) (m := m) (K := K) hL ht1 hH0 hh (A := growthExponent d (2 * t) * H) (a := a) ha
  have hX : ∀ Y, (∫⁻ q, quenchedLagDissipationFn M hd hγ (2 * t) m n q.2 q.1
        ∂(M.P.toMeasure.prod π)) = Y →
      μ = ENNReal.ofReal ((2 * (sigmaBar M m / sigmaBar M n)) ^ t)⁻¹ * (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * (2 * t))) * Y) := fun Y h ↦
    by rw [show μ = _ from hmom, hfac, mul_assoc, h]
  rcases ljwing_slope_cases_on M.P.toMeasure hπ
    (Paths.measurable_quenchedLagDissipationFn M hM hcstar.1 hd hγ (2 * t) m n) with h | ⟨ξ, hξ, h⟩
  · obtain ⟨a, b, e⟩ := key _ (hX _ h) hAvg
    exact ⟨a, b, hfin _ e⟩
  · obtain ⟨a, b, e⟩ := key _ (hX _ h) (hfix ξ hξ).2.2
    exact ⟨a, b, hfin _ e⟩

/-- `(e.sim.input)` for `Z = A_{τ_n}/(2τ_nσ̄_m)`: `F(t) = 2b t (t-1)`, `b = 1/(d+2)`, `t ≥ 1`,
`t ≤ c₁ (γh)^{-1/2}`; `G` is a Borel gradient representative. -/
theorem ljwing_sim_diss (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π →
    ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
    ∀ G : (ℤ → ShellField d) → Vec d → Vec d → Vec d,
    (Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2) →
    ∀ m n : ℤ, (∀ ω ξ, G ω ξ =ᵐ[volume.restrict (cube 0 m)]
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) →
    n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ t : ℝ, 1 ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H : ℝ := height M.nu γ cstar m n
      let μ : ℝ≥0∞ := ∫⁻ y, ljwing_obsDiss M G m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hcstar.1 hd hγ π m
      0 < μ ∧ μ < ⊤ ∧
        |Real.log μ.toReal - 2 * (1 / (d + 2)) * t * (t - 1) * H| ≤
          C' * t ^ 2 * (1 + H / blockLength κ γ) :=
  ljwing_sim_restrict_to_axes (ljwing_sim_diss_of_axis_lower d hd cstar hcstar κ hκ
    (fun _ ⟨_, hξ⟩ ↦ ljwing_vecNorm_axis hξ) (ljwing_axis_lower_on d hd cstar hcstar κ hκ))


/-- Moment control for slope laws supported by the given fixed-slope lower bound. -/
theorem ljwing_sim_dissC_of_axis_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    {S : Vec d → Prop} (hunit : ∀ ξ, S ξ → Homogenization.Book.Ch02.vecNorm ξ = 1)
    (hlower :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, S ξ →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLawOn S π →
    ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
    ∀ m n : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ t : ℝ, 1 ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H : ℝ := height M.nu γ cstar m n
      let μ : ℝ≥0∞ := ∫⁻ y, ljwing_obsDissC M m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hcstar.1 hd hγ π m
      0 < μ ∧ μ < ⊤ ∧
        |Real.log μ.toReal - (-(2 * (1 / (d + 2))) * t + 4 * (1 / (d + 2)) / 2 * t ^ 2) * H| ≤
          C' * t ^ 2 * (1 + H / blockLength κ γ) := by
  obtain ⟨c₁, h1, h2, h⟩ := ljwing_sim_diss_of_axis_lower d hd cstar hcstar κ hκ hunit hlower
  refine ⟨c₁, h1, h2, fun R ↦ ?_⟩
  obtain ⟨γ', C', a, b, c, h⟩ := h R
  refine ⟨γ', C', a, b, c, fun γ hγ hγγ π _ hπ M hM hrot m n hnm hρ t ht htc ↦ ?_⟩
  have e : (-(2 * (1 / ((d : ℝ) + 2))) * t + 4 * (1 / ((d : ℝ) + 2)) / 2 * t ^ 2) =
      2 * (1 / ((d : ℝ) + 2)) * t * (t - 1) := by ring
  rw [e]
  exact h γ hγ hγγ π hπ M hM hrot (ljwing_G M m) (ljwing_G_meas M m) m n (ljwing_G_ae M m) hnm hρ t
    ht htc

/-- `ljwing_sim_diss` for the chosen gradient representative `ljwing_G`. -/
theorem ljwing_sim_dissC (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
    ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π →
    ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
    ∀ m n : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ t : ℝ, 1 ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H : ℝ := height M.nu γ cstar m n
      let μ : ℝ≥0∞ := ∫⁻ y, ljwing_obsDissC M m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hcstar.1 hd hγ π m
      0 < μ ∧ μ < ⊤ ∧
        |Real.log μ.toReal - (-(2 * (1 / (d + 2))) * t + 4 * (1 / (d + 2)) / 2 * t ^ 2) * H| ≤
          C' * t ^ 2 * (1 + H / blockLength κ γ) :=
  ljwing_sim_restrict_to_axes (ljwing_sim_dissC_of_axis_lower d hd cstar hcstar κ hκ
    (fun _ ⟨_, hξ⟩ ↦ ljwing_vecNorm_axis hξ) (ljwing_axis_lower_on d hd cstar hcstar κ hκ))

end

end LagrangianIntermittency.PathWings
