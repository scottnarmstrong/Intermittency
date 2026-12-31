module
public import QuenchedIntermittencyChallenges.«LAG-AE».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.AS
import QuenchedIntermittencyChallenges.Bridge.Cells
import QuenchedIntermittencyChallenges.Bridge.Lag
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Similarity.Ratios.Third
import LagrangianIntermittency.Similarity.Ratios.Measurable
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Frozen.existsUnique_isContinuousRep_cube
import LagrangianIntermittency.Frozen.lagStructureFn_two_comparable
import LagrangianIntermittency.Frozen.lagStructureFn_moments
import LagrangianIntermittency.Frozen.lagStructureFn_molecular
import LagrangianIntermittency.Frozen.lagMaxStructureFn_fixed_upper
import LagrangianIntermittency.Frozen.lagStructureFn_axis_lower
import LagrangianIntermittency.Frozen.lagMaxStructureFn_quenched_limsup
import LagrangianIntermittency.Frozen.lagStructureFn_two_near_two
import LagrangianIntermittency.Frozen.log_structureFn_ess
import LagrangianIntermittency.Frozen.tendsto_ess_ratio
import LagrangianIntermittency.Frozen.lagFlatness_log
import LagrangianIntermittency.Frozen.log_dissipation_moment_sub_le
import LagrangianIntermittency.Frozen.tendsto_share_intense
import LagrangianIntermittency.Frozen.pointwiseGradMoment_peclet
import LagrangianIntermittency.Frozen.quenchedExponent_floor
import LagrangianIntermittency.Frozen.quenchedExponent_range
import LagrangianIntermittency.Frozen.face_increment_moment
import LagrangianIntermittency.Frozen.refined_similarity_cell
import LagrangianIntermittency.Frozen.annealedExponent_floor
import LagrangianIntermittency.Frozen.wings_fixed_gradient
import LagrangianIntermittency.Frozen.wings_fixed_dissipation
import LagrangianIntermittency.Frozen.wings_fixed_pathIncrement
import LagrangianIntermittency.Frozen.wings_fixed_pathMaxIncrement
import LagrangianIntermittency.Frozen.wings_fixed_pathDissipation
import LagrangianIntermittency.Frozen.wings_joint_gradient
import LagrangianIntermittency.Frozen.wings_joint_dissipation
import LagrangianIntermittency.Frozen.wings_joint_pathIncrement
import LagrangianIntermittency.Frozen.wings_joint_pathMaxIncrement
import LagrangianIntermittency.Frozen.wings_joint_pathDissipation

import QuenchedIntermittencyChallenges.«LAG-AE».Lemmas
import QuenchedIntermittencyChallenges.«LAG-AE».Lemmas2

/-! # Solution of the LAG-AE Challenge

The bridges transport compact shell laws and their observables to the theorems of *Lagrangian
intermittency*. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
open Bridge
variable {d : ℕ}

/-- Shell models satisfying Assumptions 2.1 and 2.2 of [AZ] exist for sufficiently small c*. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  exact Bridge.dirichlet_wellPosed hd hγ hcstar hP

open Bridge

/-- Existence and uniqueness of the effective diffusivity. -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar)
    (ν : ℝ) (hν : 0 < ν) (m : ℤ) : ∃! s, IsEffectiveDiffusivity P ν m s := by
  let : NeZero d := ⟨by omega⟩
  let ξ : Vec d := Pi.single 0 1
  have hξ : vnorm ξ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change vnorm ξ ^ 2 = 1 ^ 2
    rw [← lagae_vecNorm_eq, Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
    simp [ξ, Homogenization.vecNormSq, Homogenization.vecDot, Pi.single_apply]
  have hs := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  refine ⟨_, hs, fun s h ↦ ?_⟩
  have heq := congrArg ENNReal.toReal (tendsto_nhds_unique (h.2 ξ hξ) (hs.2 ξ hξ))
  simpa only [ENNReal.toReal_ofReal h.1.le, ENNReal.toReal_ofReal hs.1.le] using heq

/-- Almost-sure existence and uniqueness of the cutoff diffusion. -/
theorem existsUnique_diffusion (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
    ∀ᵐ ω ∂P, ∃! L, IsDiffusion (coeffField ν m ω) L := by
  filter_upwards [ae_isDiffusion_iff hd (lagae_quarter hγ.1 hγ.2) hcstar hν hP hγ m] with ω hω
  exact ⟨_, (hω _).2 rfl, fun L hL ↦ (hω L).1 hL⟩

/-- Almost-sure existence and uniqueness of the continuous Dirichlet solution. -/
theorem existsUnique_continuousSolution (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ)
    (hν : 0 < ν) (m : ℤ) : ∀ᵐ ω ∂P, ∀ ξ, ∃! u, IsContinuousSolution ν m ξ ω u := by
  let : NeZero d := ⟨by omega⟩
  filter_upwards [lagae_compact_continuousRep hd hγ hcstar hν hP m] with ω hω ξ
  obtain ⟨u, hu, huniq⟩ := LagrangianIntermittency.existsUnique_isContinuousRep_cube
    (toModel hd hγ hcstar hν hP) m 0 m ξ (envEquiv ω)
  exact ⟨u, (hω ξ u).2 hu, fun v hv ↦ huniq v ((hω ξ v).1 hv)⟩

/-- Corollary 3.2, e.A.mol and e.A.time. Molecular moment bounds and the time exponent. -/
theorem lagStructureFn_molecular (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (hCmol : 0 ≤ Cmol) :
    ∃ csharp c C γ₁ : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
      γ₁ ≤ 1 / 32 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let G : ℝ → ℝ := fun σ ↦
          (3 : ℝ) ^ (γ * growthExponent d p * (m - n) * (1 + σ * C / blockLength κ γ))
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagAvg .inc P ν p m n ∧
          lagAvg .inc P ν p m n ≤ lagAvg .max P ν p m n ∧
          s * lagAvg .max P ν p m n ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p * G 1) ∧
          ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagAvg .diss P ν p m n ∧
          s * lagAvg .diss P ν p m n ≤ ENNReal.ofReal ((C * p) ^ p * G 1)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (P : Measure (Env d)) (ν : ℕ → ℝ), (∀ N, 0 < ν N) → IsShellModel P γ cstar →
    IsRotationInvariant P → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ Cmol / blockLength κ γ) →
    Tendsto (fun N ↦ m N - n N) atTop atTop →
      let ϑ : ℝ := (p - γ * growthExponent d p) / (2 - γ)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        |Real.log ((3 : ℝ) ^ (-(m N : ℝ) * p) * (lagAvg .inc P (ν N) p (m N) (n N)).toReal) /
            Real.log ((diffusiveTime P (ν N) (n N) : ℝ) / (diffusiveTime P (ν N) (m N) : ℝ)) - ϑ| ≤
          C * γ * growthExponent d p / blockLength κ γ + ε := by
  obtain ⟨csharp, c, C, γ₁, hs, hs', hc, hc', hC, hγ₁, hγ₁', hb, ht⟩ :=
    LagrangianIntermittency.lagStructureFn_molecular d hd cstar hcstar κ hκ Cmol hCmol
  refine ⟨csharp, c, C, γ₁, hs, hs', hc, hc', hC, hγ₁, hγ₁', ?_, ?_⟩
  · intro γ hγ hsmall P ν hν hP hrot n m hm hmol p hp hp'
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hγ₁'⟩
    have hq := lagae_quarter hγ hγ'.2
    dsimp only
    rw [lagae_lagAvg_inc_eq hd hq hcstar.1 hν hP hγ', lagae_lagAvg_max_eq hd hq hcstar.1 hν hP hγ',
      lagae_lagAvg_diss_eq hd hq hcstar.1 hν hP hγ']
    exact hb γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
      (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) n m hm hmol p hp hp'
  · intro γ hγ hsmall p hp hp' P ν hν hP hrot m n hm hmol hdepth
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hγ₁'⟩
    have hq := lagae_quarter hγ hγ'.2
    let M N := toModel hd hq hcstar.1 (hν N) hP
    dsimp only
    intro ε hε
    filter_upwards [ht γ hγ' hsmall p hp hp' M
      (fun N ↦ isShellModel_toModel hd hq hcstar.1 (hν N) hP)
      (fun N ↦ isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot)
      (fun _ ↦ rfl) m n hm hmol hdepth ε hε] with N hN
    rw [lagae_lagAvg_inc_eq hd hq hcstar.1 (hν N) hP hγ', lagae_time_eq hd hq hcstar.1 (hν N) hP,
      lagae_time_eq hd hq hcstar.1 (hν N) hP]
    exact hN

private theorem lagae_blockLength_nonneg {κ γ : ℝ} (hκ : 2 / 3 < κ) :
    0 ≤ (blockLength κ γ : ℝ) := by
  exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _))

private theorem lagae_growthExponent_nonneg (d : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ growthExponent d p := by
  unfold growthExponent
  have : 0 ≤ p := by linarith only [hp]
  positivity

private theorem lagae_error_mono {κ γ ν cstar R p C₀ C : ℝ} {d : ℕ} {n m : ℤ}
    (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hcstar : 0 < cstar) (hnm : n + 2 ≤ m)
    (hmol : molecularRatio ν γ cstar (n + 2) ≤ R) (hp : 2 ≤ p) (hC : C₀ ≤ C) :
    C₀ / blockLength κ γ * growthExponent d p * heightError R (height ν γ cstar m n) ≤
      C / blockLength κ γ * growthExponent d p * heightError R (height ν γ cstar m n) := by
  have hR : 0 ≤ R := le_trans (show 0 ≤ molecularRatio ν γ cstar (n + 2) by
    unfold molecularRatio
    positivity) hmol
  have hH : 0 ≤ height ν γ cstar m n := by
    rw [height_eq ν γ cstar (by omega)]
    exact IntermittentField.gnsplit_height_nonneg hγ hcstar (by omega)
  have he : 0 ≤ heightError R (height ν γ cstar m n) := by
    unfold heightError
    exact le_min (mul_nonneg (by linarith only [hR]) hH)
      (add_nonneg hH (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hR]))))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (lagae_blockLength_nonneg hκ))
    (lagae_growthExponent_nonneg d hp)) he

private theorem lagae_lower_mono {p c c₀ A E₀ E : ℝ} (hp : 2 ≤ p) (hc : 0 ≤ c)
    (hle : c ≤ c₀) (he : E₀ ≤ E) :
    ENNReal.ofReal (c ^ p * Real.exp (A - E)) ≤ ENNReal.ofReal (c₀ ^ p * Real.exp (A - E₀)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow hc hle (by linarith only [hp]))
    (Real.exp_le_exp.mpr (sub_le_sub_left he A))
    (Real.exp_pos _).le (Real.rpow_nonneg (hc.trans hle) _))

private theorem lagae_upper_mono {p k C₀ C A E₀ E : ℝ} (hp : 2 ≤ p) (hk : 0 ≤ k)
    (hC₀ : 0 ≤ C₀) (hle : C₀ ≤ C) (he : E₀ ≤ E) :
    ENNReal.ofReal ((C₀ * k) ^ p * Real.exp (A + E₀)) ≤
      ENNReal.ofReal ((C * k) ^ p * Real.exp (A + E)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg hC₀ hk) (mul_le_mul_of_nonneg_right hle hk) (by linarith only [hp]))
    (Real.exp_le_exp.mpr (add_le_add_right he A))
    (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg (hC₀.trans hle) hk) _))

/-- Theorem 3.1(b), e.A.law and e.A.dissipation. Higher moments for a uniform slope. -/
private theorem lagae_lagStructureFn_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height ν γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagAvg .inc P ν p m n ∧
        lagAvg .inc P ν p m n ≤ lagAvg .max P ν p m n ∧
        s * lagAvg .max P ν p m n ≤
          ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagAvg .diss P ν p m n ∧
        s * lagAvg .diss P ν p m n ≤
          ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep)) := by
  obtain ⟨csharp, c, C, hs, hs', hc, hc', hC, h⟩ :=
    LagrangianIntermittency.lagStructureFn_moments d hd cstar hcstar κ hκ
  refine ⟨csharp, c, C, hs, hs', hc, hc', hC, fun R ↦ ?_⟩
  obtain ⟨γR, hR, hR', h⟩ := h R
  refine ⟨γR, hR, hR', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot n m hm hmol p hp hp'
  have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
  have hq := lagae_quarter hγ hγ'.2
  dsimp only
  rw [height_eq ν γ cstar (by omega), lagae_lagAvg_inc_eq hd hq hcstar.1 hν hP hγ',
    lagae_lagAvg_max_eq hd hq hcstar.1 hν hP hγ', lagae_lagAvg_diss_eq hd hq hcstar.1 hν hP hγ']
  exact h γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) n m hm hmol p hp hp'

/-- Corollary 3.8, e.E.flatness, e.E.path.ratio and e.E.near2. Flatness and both asymptotic bounds. -/
private theorem lagae_lagFlatness_log (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let F := lagFlatness P ν p m n
        0 < F ∧ F < ⊤ ∧
        |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
          C / blockLength κ γ * growthExponent d p * heightError R H + C * p * Real.log (1 + p)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR →
    ∀ (P : Measure (Env d)) (ν : ℕ → ℝ), (∀ N, 0 < ν N) → IsShellModel P γ cstar →
    IsRotationInvariant P → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (ν N) γ cstar (m N) (n N)) atTop atTop →
      let psharp : ℝ := csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      let h : ℝ := blockLength κ γ
      let δ : ℝ → ℝ := fun r ↦ growthExponent d r - r / 2
      let H : ℕ → ℝ := fun N ↦ height (ν N) γ cstar (m N) (n N)
      let LF : ℝ → ℕ → ℝ := fun r N ↦
        Real.log (lagFlatness P (ν N) r (m N) (n N)).toReal
      (∀ p q : ℝ, 2 < p → p ≤ psharp → 2 < q → q ≤ psharp → C / h * growthExponent d q < δ q →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          (δ p - C / h * growthExponent d p) / (δ q + C / h * growthExponent d q) - ε ≤
              LF p N / LF q N ∧
            LF p N / LF q N ≤
              (δ p + C / h * growthExponent d p) / (δ q - C / h * growthExponent d q) + ε) ∧
      ∀ p : ℝ, 2 < p → p ≤ psharp → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        LF p N / H N ≤ δ p * (1 + C / Real.sqrt h) + ε := by
  obtain ⟨csharp, C, hs, hs', hC, h⟩ :=
    LagrangianIntermittency.lagFlatness_log d hd cstar hcstar κ hκ
  refine ⟨csharp, C, hs, hs', hC, fun R ↦ ?_⟩
  obtain ⟨γR, hR, hR', hb, ht⟩ := h R
  refine ⟨γR, hR, hR', ?_, ?_⟩
  · intro γ hγ hsmall P ν hν hP hrot n m hm hmol p hp hp'
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
    have hq := lagae_quarter hγ hγ'.2
    dsimp only
    rw [height_eq ν γ cstar (by omega), lagae_flatness_eq hd hq hcstar.1 hν hP hγ']
    exact hb γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
      (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) n m hm hmol p hp hp'
  · intro γ hγ hsmall P ν hν hP hrot m n hm hmol hH
    have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hR'⟩
    have hq := lagae_quarter hγ hγ'.2
    let M N := toModel hd hq hcstar.1 (hν N) hP
    have heq N : height (ν N) γ cstar (m N) (n N) =
        IntermittentField.height (M N).nu γ cstar (m N) (n N) :=
      height_eq _ _ _ (by have := hm N; omega)
    have ht' := ht γ hγ' hsmall M
      (fun N ↦ isShellModel_toModel hd hq hcstar.1 (hν N) hP)
      (fun N ↦ isRotationInvariant_toModel hd hq hcstar.1 (hν N) hP hrot)
      (fun _ ↦ rfl) m n hm hmol (hH.congr heq)
    dsimp only at ht' ⊢
    simp only [heq, lagae_flatness_eq hd hq hcstar.1 (hν _) hP hγ']
    exact ht'

/-- Theorem 3.1 and Corollaries 3.3 and 3.8, with a shared moment range. -/
theorem lagStructureFn_moments_fixed_and_averaged (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C Cflat γ₁ : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ Cflat ∧
    0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, vnorm ξ = 1 →
      ENNReal.ofReal (c * (diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m) ≤ lag .inc P ν 2 m n ξ ∧
      lag .inc P ν 2 m n ξ = lag .diss P ν 2 m n ξ ∧
      lag .inc P ν 2 m n ξ ≤ ENNReal.ofReal (C * (diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m)) ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ γ₁ ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lagAvg .inc P ν p m n ∧
          lagAvg .inc P ν p m n ≤ lagAvg .max P ν p m n ∧
          s * lagAvg .max P ν p m n ≤
            ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
          ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lagAvg .diss P ν p m n ∧
          s * lagAvg .diss P ν p m n ≤
            ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep))) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        s * lag .max P ν p m n ξ ≤
            ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
          s * lag .diss P ν p m n ξ ≤
            ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep))) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (i : Fin d), ∀ ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)),
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lag .inc P ν p m n ξ ∧
          ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lag .diss P ν p m n ξ) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ᵐ ω ∂P,
        ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ R →
          Filter.limsup (fun m : ℤ ↦
              ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
                  quenchedLag .max P ν p m n ξ ω) *
                ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / blockLength κ γ) : ℝ) : EReal)) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
        ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
        ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          let H := height ν γ cstar m n
          let F := lagFlatness P ν p m n
          0 < F ∧ F < ⊤ ∧
          |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
            Cflat / blockLength κ γ * growthExponent d p * heightError R H + Cflat * p * Real.log (1 + p)) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℕ → ℝ), (∀ N, 0 < ν N) → IsShellModel P γ cstar →
      IsRotationInvariant P → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (ν N) γ cstar (m N) (n N)) atTop atTop →
        let psharp : ℝ := csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
        let h : ℝ := blockLength κ γ
        let δ : ℝ → ℝ := fun r ↦ growthExponent d r - r / 2
        let H : ℕ → ℝ := fun N ↦ height (ν N) γ cstar (m N) (n N)
        let LF : ℝ → ℕ → ℝ := fun r N ↦
          Real.log (lagFlatness P (ν N) r (m N) (n N)).toReal
        (∀ p q : ℝ, 2 < p → p ≤ psharp → 2 < q → q ≤ psharp → Cflat / h * growthExponent d q < δ q →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
            (δ p - Cflat / h * growthExponent d p) / (δ q + Cflat / h * growthExponent d q) - ε ≤
                LF p N / LF q N ∧
              LF p N / LF q N ≤
                (δ p + Cflat / h * growthExponent d p) / (δ q - Cflat / h * growthExponent d q) + ε) ∧
        ∀ p : ℝ, 2 < p → p ≤ psharp → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          LF p N / H N ≤ δ p * (1 + Cflat / Real.sqrt h) + ε) := by
  obtain ⟨c₂, C₂, γ₁, hc₂, hc₂', hC₂, hγ₁, hγ₁', htwo⟩ :=
    lagae_lagStructureFn_two_comparable d hd cstar hcstar
  obtain ⟨sₘ, cₘ, Cₘ, hsₘ, hsₘ', hcₘ, hcₘ', hCₘ, hmom⟩ :=
    lagae_lagStructureFn_moments d hd cstar hcstar κ hκ
  obtain ⟨sᵤ, Cᵤ, hsᵤ, hsᵤ', hCᵤ, hupper⟩ :=
    lagae_lagMaxStructureFn_fixed_upper d hd cstar hcstar κ hκ
  obtain ⟨sₗ, cₗ, Cₗ, hsₗ, hsₗ', hcₗ, hcₗ', hCₗ, hlower⟩ :=
    lagae_lagStructureFn_axis_lower d hd cstar hcstar κ hκ
  obtain ⟨s_q, C_q, hs_q, hs_q', hC_q, hquenched⟩ :=
    lagae_lagMaxStructureFn_quenched_limsup d hd cstar hcstar κ hκ
  obtain ⟨sflat, Cflat, hsflat, _, hCflat, hflat⟩ :=
    lagae_lagFlatness_log d hd cstar hcstar κ hκ
  let csharp := min sflat (min (min sₘ sᵤ) (min sₗ s_q))
  let c := min c₂ (min cₘ cₗ)
  let C := max C₂ (max (max Cₘ Cᵤ) (max Cₗ C_q))
  have hs : csharp ≤ sₘ ∧ csharp ≤ sᵤ ∧ csharp ≤ sₗ ∧ csharp ≤ s_q := by
    have hsmin : csharp ≤ min (min sₘ sᵤ) (min sₗ s_q) := min_le_right _ _
    exact ⟨hsmin.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hsmin.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hsmin.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hsmin.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hc : c ≤ c₂ ∧ c ≤ cₘ ∧ c ≤ cₗ :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hC : C₂ ≤ C ∧ Cₘ ≤ C ∧ Cᵤ ≤ C ∧ Cₗ ≤ C ∧ C_q ≤ C := by
    dsimp [C]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hcpos : 0 < c := lt_min hc₂ (lt_min hcₘ hcₗ)
  have hCpos : 0 ≤ C := zero_le_one.trans (hC₂.trans hC.1)
  refine ⟨csharp, c, C, Cflat, γ₁, lt_min hsflat (lt_min (lt_min hsₘ hsᵤ) (lt_min hsₗ hs_q)),
    hs.1.trans hsₘ', hcpos, hc.1.trans hc₂', hC₂.trans hC.1, hCflat, hγ₁, hγ₁', ?_, ?_⟩
  · intro γ hγ hsmall P ν hν hP hrot n m hnm ξ hξ
    obtain ⟨hl, he, hu⟩ := htwo γ hγ hsmall P ν hν hP hrot n m hnm ξ hξ
    have hτ : 0 ≤ (diffusiveTime P ν n : ℝ) := NNReal.coe_nonneg _
    have hσ : 0 ≤ effectiveDiffusivity P ν m :=
      (Classical.epsilon_spec (p := IsEffectiveDiffusivity P ν m)
        (existsUnique_effectiveDiffusivity d hd γ cstar
          (lagae_quarter hγ (hsmall.trans hγ₁')) hcstar.1 P hP ν hν m).exists).1.le
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.1 hτ) hσ)).trans hl, he,
      hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC.1 hτ) hσ))⟩
  intro R
  obtain ⟨γₘ, hγₘ, _, hmom⟩ := hmom R
  obtain ⟨γᵤ, hγᵤ, _, hupper⟩ := hupper R
  obtain ⟨γₗ, hγₗ, _, hlower⟩ := hlower R
  obtain ⟨γ_q, hγ_q, _, hquenched⟩ := hquenched R
  obtain ⟨γflat, hγflat, _, hflatBound, hflatLimits⟩ := hflat R
  let γR := min γ₁ (min γflat (min (min γₘ γᵤ) (min γₗ γ_q)))
  have hb : γR ≤ γₘ ∧ γR ≤ γᵤ ∧ γR ≤ γₗ ∧ γR ≤ γ_q := by
    have hbmin : γR ≤ min (min γₘ γᵤ) (min γₗ γ_q) :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hbmin.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hbmin.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hbmin.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hbmin.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hbflat : γR ≤ γflat := (min_le_right _ _).trans (min_le_left _ _)
  have hsflat' : csharp ≤ sflat := min_le_left _ _
  refine ⟨γR, lt_min hγ₁ (lt_min hγflat (lt_min (lt_min hγₘ hγᵤ) (lt_min hγₗ hγ_q))),
    min_le_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ hsmall P ν hν hP hrot n m hnm hmol p hp hp'
    obtain ⟨hi, him, hm, hdlo, hdhi⟩ := hmom γ hγ (hsmall.trans hb.1) P ν hν hP hrot n m hnm hmol p hp
      (hp'.trans (mul_le_mul_of_nonneg_right hs.1
        (Real.rpow_nonneg (mul_nonneg hγ.le (lagae_blockLength_nonneg hκ.1)) _)))
    have he := lagae_error_mono (d := d) hκ.1 hγ hcstar.1 hnm hmol hp hC.2.1
    exact ⟨(lagae_lower_mono hp hcpos.le hc.2.1 he).trans hi, him,
      hm.trans (lagae_upper_mono hp (Real.sqrt_nonneg p) (zero_le_one.trans hCₘ) hC.2.1 he),
      (lagae_lower_mono hp hcpos.le hc.2.1 he).trans hdlo,
      hdhi.trans (lagae_upper_mono hp (by linarith only [hp]) (zero_le_one.trans hCₘ) hC.2.1 he)⟩
  · intro γ hγ hsmall P ν hν hP hrot ξ hξ n m hnm hmol p hp hp'
    obtain ⟨hm, hdhi⟩ := hupper γ hγ (hsmall.trans hb.2.1) P ν hν hP hrot ξ hξ n m hnm hmol p hp
      (hp'.trans (mul_le_mul_of_nonneg_right hs.2.1
        (Real.rpow_nonneg (mul_nonneg hγ.le (lagae_blockLength_nonneg hκ.1)) _)))
    have he := lagae_error_mono (d := d) hκ.1 hγ hcstar.1 hnm hmol hp hC.2.2.1
    exact ⟨hm.trans (lagae_upper_mono hp (Real.sqrt_nonneg p) (zero_le_one.trans hCᵤ) hC.2.2.1 he),
      hdhi.trans (lagae_upper_mono hp (by linarith only [hp]) (zero_le_one.trans hCᵤ) hC.2.2.1 he)⟩
  · intro γ hγ hsmall P ν hν hP hrot i ξ hξ n m hnm hmol p hp hp'
    obtain ⟨hi, hdlo⟩ := hlower γ hγ (hsmall.trans hb.2.2.1) P ν hν hP hrot i ξ hξ n m hnm hmol p hp
      (hp'.trans (mul_le_mul_of_nonneg_right hs.2.2.1
        (Real.rpow_nonneg (mul_nonneg hγ.le (lagae_blockLength_nonneg hκ.1)) _)))
    have he := lagae_error_mono (d := d) hκ.1 hγ hcstar.1 hnm hmol hp hC.2.2.2.1
    exact ⟨(lagae_lower_mono hp hcpos.le hc.2.2 he).trans hi,
      (lagae_lower_mono hp hcpos.le hc.2.2 he).trans hdlo⟩
  · intro γ hγ hsmall P ν hν hP hrot ξ hξ
    filter_upwards [hquenched γ hγ (hsmall.trans hb.2.2.2) P ν hν hP hrot ξ hξ] with ω hω
    intro p hp hp' n hmol
    have hpow := Real.rpow_nonneg (x := γ * blockLength κ γ)
      (mul_nonneg hγ.le (lagae_blockLength_nonneg hκ.1)) (-(1 / 2 : ℝ))
    refine (hω p hp (hp'.trans (mul_le_mul_of_nonneg_right hs.2.2.2 hpow)) n hmol).trans ?_
    apply EReal.coe_le_coe_iff.mpr
    have hh := lagae_blockLength_nonneg (γ := γ) hκ.1
    have hA := lagae_growthExponent_nonneg d hp
    exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right hC.2.2.2.2 hh) 1)
      (mul_nonneg hγ.le hA)
  · intro γ hγ hsmall P ν hν hP hrot n m hnm hmol p hp hp'
    have hpow := Real.rpow_nonneg (x := γ * blockLength κ γ)
      (mul_nonneg hγ.le (lagae_blockLength_nonneg hκ.1)) (-(1 / 2 : ℝ))
    exact hflatBound γ hγ (hsmall.trans hbflat) P ν hν hP hrot n m hnm hmol p hp
      (hp'.trans (mul_le_mul_of_nonneg_right hsflat' hpow))
  · intro γ hγ hsmall P ν hν hP hrot m n hnm hmol hH
    have hpow := Real.rpow_nonneg (x := γ * blockLength κ γ)
      (mul_nonneg hγ.le (lagae_blockLength_nonneg hκ.1)) (-(1 / 2 : ℝ))
    have hrange := mul_le_mul_of_nonneg_right hsflat' hpow
    obtain ⟨hratio, hnear⟩ := hflatLimits γ hγ (hsmall.trans hbflat) P ν hν hP hrot m n hnm hmol hH
    exact ⟨fun p q hp hp' hq hq' ↦ hratio p q hp (hp'.trans hrange) hq (hq'.trans hrange),
      fun p hp hp' ↦ hnear p hp (hp'.trans hrange)⟩

/-- Theorem 3.5, e.C. The mean dissipation constant at large depth. -/
theorem lagStructureFn_two_near_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∃ γε : ℝ, 0 < γε ∧ γε ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γε →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → n + N₀ ≤ m → ∀ ξ : Vec d, vnorm ξ = 1 →
      lag .inc P ν 2 m n ξ < ⊤ ∧
      |(lag .inc P ν 2 m n ξ).toReal / ((diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m) - 2| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, γε, hγε, hγε', h⟩ :=
    LagrangianIntermittency.lagStructureFn_two_near_two d hd cstar hcstar ε hε
  refine ⟨N₀, γε, hγε, hγε', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot n m hm hdepth ξ hξ
  have hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ, hsmall.trans hγε'⟩
  have hq := lagae_quarter hγ hγ'.2
  rw [lag_inc_eq hd hq hcstar.1 hν hP hγ', lagae_time_eq hd hq hcstar.1 hν hP,
    effectiveDiffusivity_eq hd hq hcstar.1 hν hP]
  exact h γ hγ' hsmall _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) n m hm hdepth ξ (by rwa [lagae_vecNorm_eq])

/-- Corollary 3.7, e.E.ess, e.E.gess and e.E.profile. Three logarithmic cell-gradient estimates. -/
theorem log_structureFn_ess (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hflat : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hflat ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hflat * (1 + R) ≤ blockLength κ γ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, vnorm e' = 1 →
    ∀ m : ℤ, n + 2 ≤ m →
      let H := height ν γ cstar m n
      let X : ℝ → ℝ := fun q ↦ Real.log ((structureFn P ν e' q m n).toReal /
        (structureFn P ν e' q (n + 2) n).toReal)
      0 < structureFn P ν e' p m n ∧ structureFn P ν e' p m n < ⊤ ∧
      |X p - growthExponent d p * X 2| ≤
          C * growthExponent d p * Real.sqrt γ +
            C * (1 + R) / blockLength κ γ * growthExponent d p * |X 2| ∧
      |X p - p / 2 * X 2 - (growthExponent d p - p / 2) * H| ≤
          C * p * Real.sqrt γ + C * (1 + R) / blockLength κ γ * growthExponent d p * H ∧
      |Real.log (structureFn P ν e' p m n).toReal - growthExponent d p * H| ≤
          C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ * heightError R H := by
  obtain ⟨c, γhat, C, Hflat, hc, hc', hhat, hhat', hC, hH, h⟩ :=
    LagrangianIntermittency.log_structureFn_ess d hd cstar hcstar κ hκ
  refine ⟨c, γhat, C, Hflat, hc, hc', hhat, hhat', hC, hH, ?_⟩
  intro R hR γ hγ hsmall hblock P ν hν hP hrot n hmol p hp hp' e' he' m hm
  have hq := lagae_quarter hγ (hsmall.trans (hhat'.trans (by norm_num)))
  dsimp only
  rw [height_eq ν γ cstar (by omega)]
  simp only [structureFn_eq hd hq hcstar.1 hν hP e' _ m n hm,
    structureFn_eq hd hq hcstar.1 hν hP e' _ (n + 2) n le_rfl]
  exact h R hR γ hγ hsmall hblock _ (isShellModel_toModel hd hq hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hq hcstar.1 hν hP hrot) n hmol p hp hp' e'
    (by rwa [lagae_vecNorm_eq]) m hm

/-- Corollary 3.7, e.E.ratio. The ratio of generalized excess logarithms. -/
theorem tendsto_ess_ratio (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R p q : ℝ) (hp : 2 < p) (hq : 2 < q)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N) / Real.sqrt (γ N)) atTop atTop)
    (e' : Vec d) (he' : vnorm e' = 1) :
    let X : ℝ → ℕ → ℝ := fun r N ↦ Real.log ((structureFn (P N) (ν N) e' r (m N) (n N)).toReal /
      (structureFn (P N) (ν N) e' r (n N + 2) (n N)).toReal)
    Tendsto (fun N ↦ (X p N - p / 2 * X 2 N) / (X q N - q / 2 * X 2 N)) atTop
      (𝓝 (p * (p - 2) / (q * (q - 2)))) := by
  let M N := toModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have heq N : height (ν N) (γ N) cstar (m N) (n N) =
      IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
    height_eq _ _ _ (by have := hn N; omega)
  have hH' := hH.congr fun N ↦ congrArg (· / Real.sqrt (γ N)) (heq N)
  have ht := LagrangianIntermittency.tendsto_ess_ratio d hd cstar hcstar R p q hp hq γ
    (fun N ↦ (hγ N).1) hγ0 M (fun N ↦ isShellModel_toModel hd (hγ N) hcstar.1 (hν N) (hP N))
    (fun N ↦ isRotationInvariant_toModel hd (hγ N) hcstar.1 (hν N) (hP N) (hRot N))
    m n hn hϱ hH' e' (by rwa [lagae_vecNorm_eq])
  refine ht.congr (fun N ↦ ?_)
  simp only [structureFn_eq hd (hγ N) hcstar.1 (hν N) (hP N) e' _ (m N) (n N) (hn N),
    structureFn_eq hd (hγ N) hcstar.1 (hν N) (hP N) e' _ (n N + 2) (n N) le_rfl]
  rfl

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- Theorem 3.9, e.F.moments. Cell dissipation moments under a ceiling and in the molecular regime. -/
theorem log_dissipation_moment_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧
    (∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
          (cellDissipationRatio P ν m n ξ y ω) ^ q) ∂P
        (∀ y ∈ cells d n (m - 2),
          AEMeasurable (fun ω ↦ dissipation ν m (cube (latticePt n y) n) ξ ω) P) ∧
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * H| ≤
          CR * (q + q ^ 2 * H / blockLength κ γ)) ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₁ C : ℝ, 0 < γ₁ ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
          (cellDissipationRatio P ν m n ξ y ω) ^ q) ∂P
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * (γ * (m - n) * Real.log 3)| ≤
          C * (q + q ^ 2 * γ * (m - n) / blockLength κ γ) := by
  obtain ⟨cflat, hf, hf', hh, hmol⟩ :=
    LagrangianIntermittency.log_dissipation_moment_sub_le d hd cstar hcstar κ hκ
  refine ⟨cflat, hf, hf', fun R ↦ ?_, fun Cmol hCmol ↦ ?_⟩
  · obtain ⟨γR, CR, hR, hC, h⟩ := hh R
    refine ⟨min γR (1 / 4), CR, lt_min hR (by norm_num), hC, ?_⟩
    intro γ hγ hsmall P ν hν hP hrot n m hm hr ξ hξ q hq hq'
    have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
    let M := toModel hd hg hcstar.1 hν hP
    obtain ⟨hMeas, hbound⟩ := h γ hγ (hsmall.trans (min_le_left _ _)) M
      (isShellModel_toModel hd hg hcstar.1 hν hP) (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot)
      n m hm hr ξ (by rwa [lagae_vecNorm_eq]) q hq hq'
    dsimp only
    rw [height_eq ν γ cstar (by omega),
      lagae_dissRatio_integral_eq hd hg hcstar.1 hν hP m n hm ξ (· ^ q)]
    refine ⟨?_, hbound⟩
    intro z hz
    have hz' := hz
    rw [cells_eq] at hz'
    have hmap : M.P.toMeasure = P.map envEquiv := rfl
    have hMeas' := hMeas z hz'
    rw [hmap] at hMeas'
    apply (hMeas'.comp_measurable envEquiv.measurable).congr
    filter_upwards [ae_dissipation hd hg hcstar.1 hν hP] with ω hω
    rw [Function.comp_apply, ← cube_eq]
    exact (hω m _ ξ (lagae_cell_subset hm hz)).symm
  · obtain ⟨γ₁, C, hγ₁, hC, h⟩ := hmol Cmol hCmol
    refine ⟨min γ₁ (1 / 4), C, lt_min hγ₁ (by norm_num), hC, ?_⟩
    intro γ hγ hsmall P ν hν hP hrot n m hm hr ξ hξ q hq hq'
    have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
    dsimp only
    rw [lagae_dissRatio_integral_eq hd hg hcstar.1 hν hP m n hm ξ (· ^ q)]
    exact h γ hγ (hsmall.trans (min_le_left _ _)) _ (isShellModel_toModel hd hg hcstar.1 hν hP)
      (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot) n m hm hr ξ (by rwa [lagae_vecNorm_eq]) q hq hq'

attribute [-instance] Homogenization.instMeasurableSpaceVec in
theorem wings_fixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (o : WingObs) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ p : ℝ, o.start ≤ p →
    p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ (ν : ℕ → ℝ) (n m : ℕ → ℤ), (∀ N, 0 < ν N) → (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (ν N) γ cstar (m N) (n N)) atTop atTop →
    ∀ π : Measure (Vec d), o.IsSlopeLaw π →
      let H : ℕ → ℝ := fun N ↦ height (ν N) γ cstar (m N) (n N)
      let x : ℝ := o.slope d p
      let Z : ℕ → Env d × Vec d → ℝ≥0∞ := fun N ↦
        o.prob P (ν N) (m N) (n N) (Real.exp (x * H N))
      (∀ N, AEMeasurable (Z N) (P.prod π)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-o.rate d x * (1 + CR / √(blockLength κ γ)) - ε))) ≤
          (∫⁻ q, Z N q ∂P.prod π) ∧ (∫⁻ q, Z N q ∂P.prod π) ≤
        ENNReal.ofReal (Real.exp (H N * (-o.rate d x * (1 - CR / blockLength κ γ) + ε))) := by
  exact lagae_wings_fixed d hd cstar hcstar κ hκ o

attribute [-instance] Homogenization.instMeasurableSpaceVec in
/-- The joint small-γ wing limit for each of the five observables. -/
theorem wings_joint (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (o : WingObs) (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N) (P : ℕ → Measure (Env d))
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hrot : ∀ N, IsRotationInvariant (P N))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop atTop)
    (π : Measure (Vec d)) (hπ : o.IsSlopeLaw π) (x : ℝ) (hx : o.slope d o.start ≤ x) :
    let H : ℕ → ℝ := fun N ↦ height (ν N) (γ N) cstar (m N) (n N)
    let Z : ℕ → Env d × Vec d → ℝ≥0∞ := fun N ↦
      o.prob (P N) (ν N) (m N) (n N) (Real.exp (x * H N))
    (∀ N, AEMeasurable (Z N) ((P N).prod π)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ENNReal.ofReal (Real.exp (H N * (-o.rate d x - ε))) ≤ (∫⁻ q, Z N q ∂(P N).prod π) ∧
        (∫⁻ q, Z N q ∂(P N).prod π) ≤ ENNReal.ofReal (Real.exp (H N * (-o.rate d x + ε))) := by
  exact lagae_wings_joint d hd cstar hcstar R o γ ν hγ hγ0 hν P hP hrot m n hn hϱ hH π hπ x hx

/-- Corollary 3.12, e.share. The fraction and dissipation share of the intense cells. -/
theorem tendsto_share_intense (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 < lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) (z : ℝ) :
    let b : ℝ := 1 / (d + 2)
    let s : ℝ := Real.exp (-2 * b * lam - 2 * Real.sqrt (b * lam) * z)
    let Y : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      cellDissipationRatio (P N) (ν N) (m N) (n N) ξ y ω
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        if s < Y N y ω then 1 else 0) ∂P N) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) z))) ∧
    Tendsto (fun N ↦ (∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
          if s < Y N y ω then Y N y ω else 0) ∂P N) /
        ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦ Y N y ω)
          ∂P N) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (z + 2 * Real.sqrt (b * lam))))) := by
  let M N := toModel hd (hγ N) hcstar.1 (hν N) (hP N)
  have heq N : height (ν N) (γ N) cstar (m N) (n N) =
      IntermittentField.height (M N).nu (γ N) cstar (m N) (n N) :=
    height_eq _ _ _ (by have := hn N; omega)
  have ht := LagrangianIntermittency.tendsto_share_intense d hd cstar hcstar R γ
    (fun N ↦ (hγ N).1) hγ0 M (fun N ↦ isShellModel_toModel hd (hγ N) hcstar.1 (hν N) (hP N))
    (fun N ↦ isRotationInvariant_toModel hd (hγ N) hcstar.1 (hν N) (hP N) (hRot N)) m n hn hϱ
    lam hlam (hlim.congr heq) ξ (by rwa [lagae_vecNorm_eq]) z
  dsimp only at ht ⊢
  let s := Real.exp (-2 * (1 / ((d : ℝ) + 2)) * lam -
    2 * Real.sqrt (1 / ((d : ℝ) + 2) * lam) * z)
  have he (N : ℕ) (f : ℝ → ℝ) := lagae_dissRatio_integral_eq hd (hγ N) hcstar.1
    (hν N) (hP N) (m N) (n N) (hn N) ξ f
  constructor
  · exact ht.1.congr (fun N ↦ (he N (fun y ↦ if s < y then 1 else 0)).symm)
  · exact ht.2.congr (fun N ↦ congrArg₂ (· / ·)
      (he N (fun y ↦ if s < y then y else 0)).symm (he N id).symm)

/-- Theorem 3.13, e.G. Pointwise gradient bounds in terms of the Péclet number. -/
theorem pointwiseGradMoment_peclet (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cG C C₀ γ₁ : ℝ, 0 < cG ∧ cG ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ cG * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp Cγp : ℝ, 0 < cγp ∧ cγp ≤ Cγp ∧
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ m : ℤ, C₀ ≤ pecletNumber P ν m →
      ENNReal.ofReal (cγp * pecletNumber P ν m ^ (growthExponent d p * (1 - C / blockLength κ γ))) ≤
          pointwiseGradMoment P ν p m ∧
        pointwiseGradMoment P ν p m ≤
          ENNReal.ofReal (Cγp * pecletNumber P ν m ^ (growthExponent d p * (1 + C / blockLength κ γ))) := by
  obtain ⟨cG, C, C₀, γ₁, hc, hc', hC, hC₀, hγ₁, h⟩ :=
    LagrangianIntermittency.pointwiseGradMoment_peclet d hd cstar hcstar κ hκ
  refine ⟨cG, C, C₀, min γ₁ (1 / 4), hc, hc', hC, hC₀, lt_min hγ₁ (by norm_num), ?_⟩
  intro γ hγ hsmall p hp hp'
  obtain ⟨cγp, Cγp, hcp, hCp, h⟩ := h γ hγ (hsmall.trans (min_le_left _ _)) p hp hp'
  refine ⟨cγp, Cγp, hcp, hCp, ?_⟩
  intro P ν hν hP hrot m hPe
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
  unfold pecletNumber at hPe ⊢
  rw [effectiveDiffusivity_eq hd hg hcstar.1 hν hP] at hPe ⊢
  rw [lagae_pointwiseGradMoment_eq hd hg hcstar.1 hν hP]
  exact h _ (isShellModel_toModel hd hg hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot) m hPe

/-- Theorem 3.15(a), e.H.floor. The almost-sure floor and strict deviation from the quadratic law. -/
theorem quenchedExponent_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ n : ℤ, ∀ p : ℝ, 0 < p →
      (((1 - Creg * Real.sqrt γ) * p : ℝ) : EReal) ≤ quenchedExponent ν p n ξ ω ∧
      (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d < p →
        ((p - γ * growthExponent d p : ℝ) : EReal) < quenchedExponent ν p n ξ ω) := by
  obtain ⟨Creg, γSS, hC, hSS, hSS', h⟩ :=
    LagrangianIntermittency.quenchedExponent_floor d hd cstar hcstar
  refine ⟨Creg, γSS, hC, hSS, hSS', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot
  have hg := lagae_quarter hγ (hsmall.trans hSS')
  have hlib := h γ hγ hsmall _ (isShellModel_toModel hd hg hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot)
  filter_upwards [ae_of_lib hd hg hcstar.1 hν hP hlib, lagae_ae_quenchedExponent hd hg hcstar.1 hν hP]
    with ω hω heq ξ hξ n p hp
  rw [heq]
  exact hω ξ (by rwa [lagae_vecNorm_eq]) n p hp

/-- Theorem 3.15(b), e.H.range and e.H.beyond. The floor in the moment range and its continuation. -/
theorem quenchedExponent_range (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Creg γSS c : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS → γ ≤ γ₀ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ξ : Vec d, vnorm ξ = 1 →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ᵐ ω ∂P,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          ((p - γ * growthExponent d p * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent ν p n ξ ω) ∧
        (2 ≤ pstar → ∀ p : ℝ, pstar ≤ p → ∀ n : ℤ,
          molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          (((1 - Creg * Real.sqrt γ) * (p - pstar) + pstar -
              γ * growthExponent d pstar * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent ν p n ξ ω) := by
  obtain ⟨Creg, γSS, c, hC, hSS, hSS', hc, hc', h⟩ :=
    LagrangianIntermittency.quenchedExponent_range d hd cstar hcstar κ hκ
  refine ⟨Creg, γSS, c, hC, hSS, hSS', hc, hc', fun Cmol hCmol ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, h⟩ := h Cmol hCmol
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ hγ hsmall hsmall' P ν hν hP hrot ξ hξ
  have hg := lagae_quarter hγ (hsmall.trans hSS')
  have hlib := h γ hγ hsmall hsmall' _ (isShellModel_toModel hd hg hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot) ξ (by rwa [lagae_vecNorm_eq])
  filter_upwards [ae_of_lib hd hg hcstar.1 hν hP hlib, lagae_ae_quenchedExponent hd hg hcstar.1 hν hP]
    with ω hω heq
  simp_rw [heq]
  exact hω

/-- Proposition 3.14, e.faces. Moments of increments between opposite faces. -/
theorem face_increment_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let i₁ : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩
      let e₁ : Vec d := Pi.single i₁ 1
      let E : ℝ≥0∞ := ∫⁻ ω, (∫⁻ ξ, ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
          ∫ t in cube (0 : Vec d) 0,
            |(3 : ℝ) ^ (-n) * (continuousSolution ν m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
                (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2) + (3 : ℝ) ^ n • e₁) -
              continuousSolution ν m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
                (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2)))| ^ p)
          ∂sphereProb d) ∂P
      0 < E ∧ E < ⊤ ∧
      |Real.log E.toReal - growthExponent d p * γ * (m - n) * Real.log 3| ≤
        C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n) := by
  intro Cmol hCmol
  obtain ⟨c, C, γ₁, hc, hc', hC, hγ₁, h⟩ :=
    LagrangianIntermittency.face_increment_moment d hd cstar hcstar κ hκ Cmol hCmol
  refine ⟨c, C, min γ₁ (1 / 4), hc, hc', hC, lt_min hγ₁ (by norm_num), ?_⟩
  intro γ hγ hsmall P ν hν hP hrot n m hm hr p hp hp'
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
  let M := toModel hd hg hcstar.1 hν hP
  let i₁ : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let obs (u : Vec d → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
      ∫ t in cube (0 : Vec d) 0,
        |(3 : ℝ) ^ (-n) * (u (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2) +
              (3 : ℝ) ^ n • Pi.single i₁ 1) -
          u (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2)))| ^ p)
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  have he :
      (∫⁻ ω, (∫⁻ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        obs (continuousSolution ν m ξ.1.ofLp ω) ∂sphereProb d) ∂P) =
      (∫⁻ ω, (∫⁻ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        obs (LagrangianIntermittency.continuousSolution M m ξ.1.ofLp ω) ∂sphereProb d)
        ∂M.P.toMeasure) := by
    rw [hmap, lintegral_map_equiv]
    apply lintegral_congr_ae
    filter_upwards [ae_continuousSolution hd hg hcstar.1 hν hP m] with ω hω
    simp only [hω]
    rfl
  dsimp only
  change 0 < (∫⁻ ω, (∫⁻ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      obs (continuousSolution ν m ξ.1.ofLp ω) ∂sphereProb d) ∂P) ∧ _
  have hlib := h γ hγ (hsmall.trans (min_le_left _ _)) M (isShellModel_toModel hd hg hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot) n m hm hr p hp hp'
  dsimp only at hlib
  rw [he]
  simp only [obs, lagae_avg_eq, cube_eq]
  exact hlib

/-- Proposition 3.10, e.ratios. Three normalized comparison ratios in a cell. -/
theorem refined_similarity_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ y ∈ cells d n (m - 2), ∀ ξ : Vec d, vnorm ξ = 1 →
      let Q := cube (latticePt n y) n
      let Qhat := cube (latticePt n y) (n + 2)
      let TD : Env d → ℝ := fun ω ↦ (diffusiveTime P ν n : ℝ) * dissipation ν m Q ξ ω
      let r₁ : Env d → ℝ := fun ω ↦
        (3 : ℝ) ^ n * vnorm (cellMatrix ν m Q ω *ᵥ ξ) / Real.sqrt (TD ω)
      let r₂ : Env d → ℝ := fun ω ↦
        cellOscillation Q (continuousSolution ν m ξ ω) / Real.sqrt (TD ω)
      let r₃ : Env d → ℝ := fun ω ↦
        Real.sqrt (TD ω) / cellOscillation Qhat (continuousSolution ν m ξ ω)
      ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
        AEMeasurable r₁ P ∧ AEMeasurable r₂ P ∧
        AEMeasurable r₃ P ∧
        eLpNorm r₁ (ENNReal.ofReal r) P ≤ ENNReal.ofReal C ∧
        eLpNorm r₂ (ENNReal.ofReal r) P ≤ ENNReal.ofReal C ∧
        eLpNorm r₃ (ENNReal.ofReal r) P ≤ ENNReal.ofReal C := by
  obtain ⟨C, c, hC, hc, hc', h⟩ :=
    LagrangianIntermittency.refined_similarity_cell d hd cstar hcstar κ hκ
  refine ⟨C, min c (1 / 4), hC, lt_min hc (by norm_num), (min_le_left _ _).trans hc', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot n m hm y hy ξ hξ
  have hg : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
  let M := toModel hd hg hcstar.1 hν hP
  let : NeZero d := ⟨by omega⟩
  have hy' := hy
  rw [cells_eq] at hy'
  have hlib := h γ hγ (hsmall.trans (min_le_left _ _)) M (isShellModel_toModel hd hg hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot) n m hm y hy' ξ (by rwa [lagae_vecNorm_eq])
  dsimp only
  intro r hr hr'
  have hratio := hlib r hr (hr'.trans (div_le_div_of_nonneg_right (min_le_left _ _) hγ.le))
  let Q := cube (latticePt n y) n
  let Qhat := cube (latticePt n y) (n + 2)
  let A (ω : Env d) := Real.sqrt ((diffusiveTime P ν n : ℝ) * dissipation ν m Q ξ ω)
  let B (ω : Env d) := (3 : ℝ) ^ n * vnorm (cellMatrix ν m Q ω *ᵥ ξ)
  let O (S : Set (Vec d)) (ω : Env d) := cellOscillation S (continuousSolution ν m ξ ω)
  have hsub : Q ⊆ cube (0 : Vec d) m := lagae_cell_subset hm hy
  have hhsub : Qhat ⊆ cube (0 : Vec d) m := by
    change cube (latticePt n y) (n + 2) ⊆ cube (0 : Vec d) m
    rw [cube_eq, cube_eq]
    exact LagrangianIntermittency.liratio_hat_subset hm hy'
  have hmap : M.P.toMeasure = P.map envEquiv := rfl
  have hosc : ∀ᵐ ω ∂P, ∀ i : ℤ, cube (latticePt n y) i ⊆ cube (0 : Vec d) m →
      O (cube (latticePt n y) i) ω = (3 : ℝ) ^ i *
        IntermittentField.chainOscillation M m ξ n y i (envEquiv ω) := by
    filter_upwards [lagae_compact_continuousRep hd hg hcstar.1 hν hP m] with ω hω i hi
    have hcRep := (hω ξ _).1 (Classical.epsilon_spec
      ⟨_, (hω ξ _).2 (LagrangianIntermittency.existsUnique_isContinuousRep_cube M m 0 m ξ
        (envEquiv ω)).exists.choose_spec⟩)
    have ha := hcRep.2.2
    have ha' := ae_restrict_of_ae_restrict_of_subset (hi.trans (cube_eq 0 m).subset) ha
    change continuousSolution ν m ξ ω =ᵐ[volume.restrict (cube (latticePt n y) i)] _ at ha'
    have hmean := average_congr ha'
    unfold O cellOscillation IntermittentField.chainOscillation AnomalousScaling.cubeOscillation
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    rw [one_mul, Algsuperdiff.Section4.Support.normalizedL2On]
    have hvol (f : Vec d → ℝ) : Homogenization.volumeAverage
        (AnomalousScaling.cube (AnomalousScaling.latticePt n y) i) f =
        ⨍ x in cube (latticePt n y) i, f x := by
      rw [setAverage_eq, cube_eq]
      rfl
    rw [hvol, hvol]
    congr 1
    apply average_congr
    filter_upwards [ha'] with x hx
    rw [hx, hmean]
    rfl
  have hAB : ∀ᵐ ω ∂P,
      A ω = Real.sqrt (LagrangianIntermittency.diffusiveTime M n *
        LagrangianIntermittency.dissipation M m (AnomalousScaling.cube (latticePt n y) n) ξ
          (envEquiv ω)) ∧
      B ω = (3 : ℝ) ^ n * Homogenization.Book.Ch02.vecNorm (Homogenization.matVecMul
        (IntermittentField.cubeMatrix hν m 0 (AnomalousScaling.cube (latticePt n y) n) (envEquiv ω)) ξ) := by
    filter_upwards [ae_dissipation hd hg hcstar.1 hν hP, ae_cellMatrix hd hg hcstar.1 hν hP] with ω hD hB
    exact ⟨by unfold A; rw [lagae_time_eq hd hg hcstar.1 hν hP, hD m _ ξ hsub]; unfold Q; rw [cube_eq],
      by unfold B; rw [hB m _ hsub]; unfold Q; rw [cube_eq]; rfl⟩
  have transfer {f : _ → ℝ} {g : Env d → ℝ} (hf : AEMeasurable f M.P.toMeasure)
      (hb : eLpNorm f (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C)
      (he : g =ᵐ[P] f ∘ envEquiv) :
      AEMeasurable g P ∧ eLpNorm g (ENNReal.ofReal r) P ≤ ENNReal.ofReal C := by
    rw [hmap] at hf hb
    refine ⟨(hf.comp_measurable envEquiv.measurable).congr he.symm, ?_⟩
    rw [eLpNorm_congr_ae he, ← eLpNorm_map_measure hf.aestronglyMeasurable envEquiv.measurable.aemeasurable]
    exact hb
  obtain ⟨ha, hb, hc, ha', hb', hc'⟩ := hratio
  have h₁ := transfer ha ha' (g := fun ω ↦ B ω / A ω) (by
    filter_upwards [hAB] with ω hω
    exact congrArg₂ (· / ·) hω.2 hω.1)
  have h₂ := transfer hb hb' (g := fun ω ↦ O Q ω / A ω) (by
    filter_upwards [hAB, hosc] with ω hω hO
    exact congrArg₂ (· / ·) (hO n hsub) hω.1)
  have h₃ := transfer hc hc' (g := fun ω ↦ A ω / O Qhat ω) (by
    filter_upwards [hAB, hosc] with ω hω hO
    exact congrArg₂ (· / ·) hω.1 (hO (n + 2) hhsub))
  exact ⟨h₁.1, h₂.1, h₃.1, h₁.2, h₂.2, h₃.2⟩

/-- Proposition 3.16, e.H.annealed. Lower bounds for the exponent of the expected cell moment. -/
theorem annealedExponent_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ξ : Vec d, vnorm ξ = 1 → ∀ n : ℤ,
      (∀ p : ℝ, 0 < p → p < 2 / (Creg * γ * Real.log 3) →
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal) ≤
          annealedExponent P ν p n ξ) ∧
      (∀ p : ℝ, (Creg * γ * Real.log 3)⁻¹ ≤ p →
        (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal) ≤ annealedExponent P ν p n ξ) := by
  obtain ⟨Creg, γSS, hC, hSS, hSS', h⟩ :=
    LagrangianIntermittency.annealedExponent_floor d hd cstar hcstar
  refine ⟨Creg, γSS, hC, hSS, hSS', ?_⟩
  intro γ hγ hsmall P ν hν hP hrot ξ hξ n
  have hg := lagae_quarter hγ (hsmall.trans hSS')
  simp only [lagae_annealedExponent_eq hd hg hcstar.1 hν hP]
  exact h γ hγ hsmall _ (isShellModel_toModel hd hg hcstar.1 hν hP)
    (isRotationInvariant_toModel hd hg hcstar.1 hν hP hrot) ξ (by rwa [lagae_vecNorm_eq]) n

end
end IntermittencyChallenge
end
