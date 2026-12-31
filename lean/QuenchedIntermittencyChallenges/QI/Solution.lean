module
public import QuenchedIntermittencyChallenges.QI.Vocabulary
import QuenchedIntermittencyChallenges.Bridge.Cells
import QuenchedIntermittencyChallenges.Bridge.AN
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.exists_isEnergyMeasure
import QuenchedIntermittency.Frozen.lower_bound_interior
import QuenchedIntermittency.Frozen.lower_bound_ninth
import QuenchedIntermittency.Frozen.exponents_one_realization
import QuenchedIntermittency.Frozen.flat_zone_prob_le
import QuenchedIntermittency.Frozen.no_flat_zones
import QuenchedIntermittency.Frozen.centralNinthLimit_not_mem
import QuenchedIntermittency.Frozen.exponents_every_slope
import QuenchedIntermittency.Frozen.rate_two_every_slope
import QuenchedIntermittency.Frozen.tendsto_prob_degenerate
import QuenchedIntermittency.Frozen.separation
import QuenchedIntermittencyChallenges.QI.Lemmas
import QuenchedIntermittencyChallenges.QI.Lemmas2
import IntermittentField.NonVacuity.Model
import IntermittentField.NonVacuity.Profile
import IntermittentField.NonVacuity.Range
import IntermittentField.NonVacuity.Rotation
import SpontaneousStochasticity.Frozen.Gaussian.ShellLawGaussianShellLaw
import SpontaneousStochasticity.Gaussian.Sequence.Law
import SpontaneousStochasticity.Gaussian.Profile.Autocorr
/-! # Solutions for the quenched intermittency Challenge -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Distributions

namespace IntermittencyChallenge
variable {d : ℕ}

/-- Non-vacuity: the hypotheses of Theorem 1.1 are satisfied by some model -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  exact Bridge.exists_isShellModel d hd

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  exact Bridge.ae_summable hd hγ hcstar hP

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


namespace QI
noncomputable section

open Bridge Lemmas
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {d : ℕ} {P : Measure (Env d)} {γ cstar ν : ℝ}

/-- Existence and uniqueness of the effective diffusivity. -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) {P : Measure (Env d)}
    {γ cstar ν : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar)
    (hP : IsShellModel P γ cstar) (hν : 0 < ν) (m : ℤ) :
    ∃! s, IsEffectiveDiffusivity P ν m s := by
  obtain ⟨ξ, hξ⟩ := unit_exists hd
  refine ⟨_, isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m, fun s hs ↦ ?_⟩
  have ht := isEffectiveDiffusivity_sigmaBar hd hγ hcstar hν hP m
  have he := congrArg ENNReal.toReal (tendsto_nhds_unique (hs.2 ξ hξ) (ht.2 ξ hξ))
  simpa only [ENNReal.toReal_ofReal hs.1.le, ENNReal.toReal_ofReal ht.1.le] using he

/-- Existence and uniqueness of the inviscid solutions, and existence of energy measures. -/
theorem inviscid_wellPosed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        (∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u) ∧
        ∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γe, hγe, he⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  refine ⟨min γa (min γe (1 / 4)), lt_min hγa (lt_min hγe (by norm_num)), by simp, ?_⟩
  intro γ hγ hsmall P hP hR
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, le_trans hsmall (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hA := ha γ hγ (le_trans hsmall (min_le_left _ _)) M hM hMR
  have hE := (he γ hγ (le_trans hsmall ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR).1
  constructor
  · filter_upwards [ae_isInviscidLimit_iff hd hcap hcstar.1 hP,
      ae_of_lib hd hcap hcstar.1 hν hP hA] with ω hω heω m ξ
    exact (existsUnique_congr (hω m ξ)).mpr (heω m ξ)
  · intro m
    obtain ⟨μ, hμ⟩ := hE m
    refine ⟨μ ∘ envEquiv, (isEnergyMeasure_iff hd hcap hcstar.1 hν hP m _).2 ?_⟩
    simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hμ

/-- Theorem 4.1. One event bounds the interior cell average for every unit slope carrying energy. -/
private theorem lower_bound_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ Cexp Cα C₆ C₁ : ℝ) (k₀ Δ : ℕ), 0 < cflat ∧ cflat ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      1 ≤ Cexp ∧ 1 ≤ Cα ∧ 1 ≤ C₆ ∧ 1 ≤ C₁ ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
    ∀ cflat' ≤ cflat, ∀ C₁', C₁ ≤ C₁' →
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ cs γstar : ℝ, 0 < cs ∧ cs ≤ 1 ∧ 0 < γstar ∧ γstar ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat' * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ν : ℝ, 0 < ν →
      ∀ e' : Vec d, vnorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      let kin : ℤ := max 2 ⌈C₆ * p / h⌉ * blockLength κ γ + 2
      ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
      ∀ (m m' : ℤ) (y : Fin d → ℤ),
        cube (latticePt m' y) m' ⊆ cube 0 (m - 2) → (k₀ : ℤ) + kin ≤ m' - n →
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
      ∃ G : Set (Env d),
        P Gᶜ ≤ ENNReal.ofReal (C₁' * Real.exp (-(c₀ * k))) ∧
        ∀ η : ℝ, 0 < η →
          C₁' * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
        ∀ ω ∈ G, ∀ ξ : Vec d, vnorm ξ = 1 →
          η ≤ ξ ⬝ᵥ (energyTensor P ν m (cube (latticePt m' y) m') ω *ᵥ ξ) →
          ENNReal.ofReal (cs ^ p * η ^ (p / 2) *
              (3 : ℝ) ^ (-(γ * (growthExponent d p * (1 + Cexp / h) - p / 2) *
                ((m - m' + k : ℤ) : ℝ)))) * structureFn P ν e' p m n ≤
            ENNReal.ofReal (avg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'}
              fun z ↦ vnorm
                (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ) ^ p) := by
  let := fin_dim hd
  obtain ⟨cf, c₀, Ce, Cα, C₆, C₁, k₀, Δ, hcf, hcf', h₀, h₀', he, hα, h₆, h₁, hk₀, hΔ, h⟩ :=
    QuenchedIntermittency.lower_bound_interior d hd cstar hcstar κ hκ
  refine ⟨cf, c₀, Ce, Cα, C₆, C₁, k₀, Δ, hcf, hcf', h₀, h₀', he, hα, h₆, h₁, hk₀, hΔ, ?_⟩
  intro cf' hcfle C₁' hC₁le Cmol hmol
  obtain ⟨cs, γstar, hcs, hcs', hγstar, h⟩ := h Cmol hmol
  refine ⟨cs, min γstar (1 / 4), hcs, hcs', lt_min hγstar (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hsmall hlen pflat P hP hR ν hν e' he' p hp hp' kin n hn m m' y hU hdepth k hk hk'
  have hcap := And.intro hγ (hsmall.trans (min_le_right _ _))
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hm' := scale_le_of_subset hd hU
  have hkin : 2 ≤ kin := by
    have hb : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
    dsimp [kin]
    nlinarith [le_max_left (2 : ℤ) ⌈C₆ * p / hlen⌉]
  have hl : n + 2 ≤ m := by omega
  have hnm' : n ≤ m' := by omega
  have hU' := hU.trans (cube_subset_scale (show m - 2 ≤ m by omega))
  have hlen_nonneg : 0 ≤ hlen := blockLength_nonneg (by linarith [hκ.1])
  have hp'' : p ≤ cf * (γ * hlen) ^ (-(1 / 2 : ℝ)) :=
    hp'.trans (mul_le_mul_of_nonneg_right hcfle (Real.rpow_nonneg (mul_nonneg hγ.le hlen_nonneg) _))
  obtain ⟨G, hG, hbound⟩ :=
    h γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR e' he' p hp hp'' n hn
      m hl m' y (by exact cube_eq _ _ ▸ cube_eq _ _ ▸ hU) hdepth k hk hk'
  let A : Set (Env d) := {ω | (∀ m Q, Q ⊆ cube (0 : Vec d) m →
      cellMatrix ν m Q ω = IntermittentField.cubeMatrix hν m 0 Q (envEquiv ω)) ∧
    ∀ m Q, Q ⊆ cube (0 : Vec d) m →
      energyTensor P ν m Q ω = IntermittentField.energyTensor M m Q (envEquiv ω)}
  have hA : ∀ᵐ ω ∂P, ω ∈ A :=
    (ae_cellMatrix hd hcap hcstar.1 hν hP).and (ae_energyTensor hd hcap hcstar.1 hν hP)
  refine ⟨(envEquiv ⁻¹' G) ∩ A, ?_, ?_⟩
  · rw [event_pullback M rfl hA G]
    exact hG.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁le (Real.exp_pos _).le))
  · intro η hη heta ω hω ξ hξ henergy
    have hωA := hω.2
    have henergy' : η ≤ ξ ⬝ᵥ (IntermittentField.energyTensor M m
        (AnomalousScaling.cube (AnomalousScaling.latticePt m' y) m') (envEquiv ω) *ᵥ ξ) := by
      rwa [← latticePt_eq, ← cube_eq (latticePt m' y) m', ← hωA.2 m _ hU']
    rw [structureFn_eq hd hcap hcstar.1 hν hP e' p m n hl, avg_eq]
    have havg : AnomalousScaling.cellAvg {z | latticePt n z ∈ cube (latticePt m' y) m'}
        (fun z ↦ vnorm (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ) ^ p) =
      AnomalousScaling.cellAvg {z | latticePt n z ∈ cube (latticePt m' y) m'}
        (fun z ↦ vnorm (IntermittentField.cubeMatrix hν m 0 (AnomalousScaling.cube (latticePt n z) n)
          (envEquiv ω) *ᵥ ξ) ^ p) := by
      unfold AnomalousScaling.cellAvg
      congr 1
      apply finsum_congr
      intro z
      dsimp only
      rw [hωA.1 m _ ((subcell_subset hnm' z.2).trans hU'), cube_eq]
    rw [havg]
    have hb := hbound η hη (by
      refine le_trans ?_ heta
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁le (by positivity)) (by positivity)) (by positivity))
      (envEquiv ω) hω.1 ξ hξ henergy'
    let S : Set (Fin d → ℤ) := {z | latticePt n z ∈ cube (latticePt m' y) m'}
    let T : Set (Fin d → ℤ) := {z | AnomalousScaling.latticePt n z ∈
      AnomalousScaling.cube (AnomalousScaling.latticePt m' y) m'}
    have hST : S = T := by
      ext z
      simp only [S, T, Set.mem_ofPred_eq, cube_eq, latticePt_eq]
    let f (z : Fin d → ℤ) := vnorm (IntermittentField.cubeMatrix hν m 0
      (AnomalousScaling.cube (latticePt n z) n) (envEquiv ω) *ᵥ ξ) ^ p
    let g (z : Fin d → ℤ) := Homogenization.Book.Ch02.vecNorm (Homogenization.matVecMul
      (IntermittentField.cubeMatrix hν m 0 (AnomalousScaling.cube
        (AnomalousScaling.latticePt n z) n) (envEquiv ω)) ξ) ^ p
    have hfg : f = g := by
      funext z
      simp only [f, g, latticePt_eq, vnorm_eq, matVec_eq]
    have hcomp : AnomalousScaling.cellAvg S (fun z ↦ f z) =
        AnomalousScaling.cellAvg T (fun z ↦ g z) := by
      simpa only [← avg_eq] using congrArg₂ avg hST hfg
    rw [hcomp]
    exact hb

/-- Corollary 4.2. The central ninth estimate and its almost-sure eventual form. -/
private theorem lower_bound_ninth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat C₁ Cn : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ 1 ≤ C₁ ∧
    ∀ cflat' ≤ cflat, ∀ C₁', C₁ ≤ C₁' →
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γstar cn : ℝ, 0 < γstar ∧ γstar ≤ 1 / 4 ∧ 0 < cn ∧ cn ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat' * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∃ N₀ : ℕ,
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ ν : ℝ, 0 < ν →
      ∀ e' : Vec d, vnorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∃ G : Set (Env d),
          P Gᶜ ≤ ENNReal.ofReal (C₁' * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
          ∀ ω ∈ G, ∀ ξ : Vec d, vnorm ξ = 1 →
            η ≤ ξ ⬝ᵥ (energyTensor P ν (n + N) (cube 0 (n + N - 2)) ω *ᵥ ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn P ν e' p (n + N) n ≤
              ENNReal.ofReal (spatialAvg ν p (n + N) n ξ ω)) ∧
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ν : ℝ, 0 < ν →
      ∀ e' : Vec d, vnorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, 2 ≤ N →
        ∀ ξ : Vec d, vnorm ξ = 1 →
          η ≤ ξ ⬝ᵥ (energyTensor P ν (n + N) (cube 0 (n + N - 2)) ω *ᵥ ξ) →
          ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
              ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
            structureFn P ν e' p (n + N) n ≤
            ENNReal.ofReal (spatialAvg ν p (n + N) n ξ ω) := by
  let := fin_dim hd
  obtain ⟨cf, C₁, Cn, hcf, hcf', h₁, h⟩ :=
    QuenchedIntermittency.lower_bound_ninth d hd cstar hcstar κ hκ
  refine ⟨cf, C₁, Cn, hcf, hcf', h₁, ?_⟩
  intro cf' hcfle C₁' hC₁le Cmol hmol
  obtain ⟨γstar, cn, hγstar, hcn, hcn', h⟩ := h Cmol hmol
  refine ⟨min γstar (1 / 4), cn, lt_min hγstar (by norm_num), min_le_right _ _, hcn, hcn', ?_⟩
  intro γ hγ hsmall hlen pflat η hη hη'
  obtain ⟨⟨N₀, hN₀⟩, htail⟩ := h γ hγ (hsmall.trans (min_le_left _ _)) η hη hη'
  have hcap := And.intro hγ (hsmall.trans (min_le_right _ _))
  have hlen_nonneg : 0 ≤ hlen := blockLength_nonneg (by linarith [hκ.1])
  have hpflat : pflat ≤ cf * (γ * hlen) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcfle (Real.rpow_nonneg (mul_nonneg hγ.le hlen_nonneg) _)
  constructor
  · refine ⟨N₀, ?_⟩
    intro P hP hR ν hν e' he' p hp hp' n hn N hN h₂
    let M := toModel hd hcap hcstar.1 hν hP
    have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
    have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
    have hl : n + 2 ≤ n + (N : ℤ) := by omega
    obtain ⟨G, hG, hb⟩ := hN₀ M hM hMR e' he' p hp (hp'.trans hpflat) n hn N hN hl
    have hA := (ae_energyTensor hd hcap hcstar.1 hν hP).and (ae_spatialAvg hd hcap hcstar.1 hν hP)
    let A : Set (Env d) := {ω | (∀ m Q, Q ⊆ cube (0 : Vec d) m →
        energyTensor P ν m Q ω = IntermittentField.energyTensor M m Q (envEquiv ω)) ∧
      ∀ p m n (hl : n + 2 ≤ m) ξ,
        spatialAvg ν p m n ξ ω = QuenchedIntermittency.spatialAvg M p m n hl ξ (envEquiv ω)}
    refine ⟨(envEquiv ⁻¹' G) ∩ A, ?_, ?_⟩
    · exact (event_pullback M rfl hA G).trans_le (hG.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁le (Real.rpow_nonneg (by positivity) _))))
    · intro ω hω ξ hξ hE
      have hω' := hω.2
      have hsub : cube (0 : Vec d) (n + N - 2) ⊆ cube 0 (n + N) :=
        cube_subset_scale (by omega)
      rw [structureFn_eq hd hcap hcstar.1 hν hP e' p _ _ hl, hω'.2 p _ _ hl ξ]
      apply hb (envEquiv ω) hω.1 ξ hξ
      rwa [← cube_eq, ← hω'.1 _ _ hsub]
  · intro P hP hR ν hν e' he' p hp hp' n hn
    let M := toModel hd hcap hcstar.1 hν hP
    have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
    have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
    filter_upwards [ae_energyTensor hd hcap hcstar.1 hν hP, ae_spatialAvg hd hcap hcstar.1 hν hP,
      ae_of_lib hd hcap hcstar.1 hν hP (htail M hM hMR e' he' p hp (hp'.trans hpflat) n hn)] with ω hE hX ht
    filter_upwards [ht] with N hN h₂ ξ hξ henergy
    have hl : n + 2 ≤ n + (N : ℤ) := by omega
    have hsub : cube (0 : Vec d) (n + N - 2) ⊆ cube 0 (n + N) :=
      cube_subset_scale (by omega)
    rw [structureFn_eq hd hcap hcstar.1 hν hP e' p _ _ hl, hX p _ _ hl ξ]
    apply hN hl ξ hξ
    rwa [← cube_eq, ← hE _ _ hsub]

/-- Theorem 4.3. Both quenched exponents along all unit slopes with positive energy. -/
private theorem exponents_one_realization (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γq cflat : ℝ, 0 < γq ∧ γq ≤ 1 / 4 ∧ 0 < cflat ∧ ∀ cflat' ≤ cflat, ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat' * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent P p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent P q x),
      ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
      ∀ᵐ ω ∂P, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, vnorm ξ = 1 →
          0 < ξ ⬝ᵥ (μ ω (cube 0 (-2)) *ᵥ ξ) →
          Tendsto (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop
            (𝓝 (inviscidExponent P p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidDissipationAvg μ q ((k : ℤ) + 2) ξ ω))) atTop
            (𝓝 (dissipationExponent P q (hμ q hq hq') : EReal)) := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γb, cf, hγb, hcf, hb⟩ := QuenchedIntermittency.exponents_one_realization d hd cstar hcstar κ hκ
  refine ⟨min γb (min γa (1 / 4)), cf, lt_min hγb (lt_min hγa (by norm_num)), by simp, hcf, ?_⟩
  intro cf' hcfle γ hγ hsmall hlen pflat P hP hR
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hA := ha γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR
  have hB := ae_inviscidCellMatrix hd hcap hcstar.1 hν hP hA
  obtain ⟨hξ, hμ, h⟩ := hb γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR
  have hlen_nonneg : 0 ≤ hlen := blockLength_nonneg (by linarith [hκ.1])
  have hpflat : pflat ≤ cf * (γ * hlen) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcfle (Real.rpow_nonneg (mul_nonneg hγ.le hlen_nonneg) _)
  have hqflat : pflat / 2 ≤ cf * (γ * hlen) ^ (-(1 / 2 : ℝ)) / 2 := by gcongr
  have hξ' (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) : ∃! x, IsInviscidExponent P p x :=
    unique_transport (lib_inviscidExponent_iff M rfl hB p) (hξ p hp (hp'.trans hpflat))
  have hμ' (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ pflat / 2) : ∃! x, IsDissipationExponent P q x :=
    unique_transport (lib_dissipationExponent_iff hd hcap hcstar.1 hν hP q) (hμ q hq (hq'.trans hqflat))
  refine ⟨hξ', hμ', ?_⟩
  intro μ hmeasure
  have hmeasure' := (isEnergyMeasure_iff hd hcap hcstar.1 hν hP 0 μ).1 hmeasure
  filter_upwards [ae_inviscidSpatialAvg hB, ae_of_lib hd hcap hcstar.1 hν hP (h _ hmeasure')]
    with ω hX hω p q hp hp' hq hq' ξ hunit henergy
  have he (k : ℕ) := hX p 0 (-((k : ℤ) + 2)) (by omega) ξ
  have hξeq : inviscidExponent P p (hξ' p hp hp') =
      QuenchedIntermittency.inviscidExponent M p (hξ p hp (hp'.trans hpflat)) :=
    choose_transport (lib_inviscidExponent_iff M rfl hB p) (hξ' p hp hp') (hξ p hp (hp'.trans hpflat))
  have hμeq : dissipationExponent P q (hμ' q hq hq') =
      QuenchedIntermittency.dissipationExponent M q (hμ q hq (hq'.trans hqflat)) :=
    choose_transport (lib_dissipationExponent_iff hd hcap hcstar.1 hν hP q) (hμ' q hq hq') (hμ q hq (hq'.trans hqflat))
  have henergy' : 0 < ξ ⬝ᵥ (μ (envEquiv.symm (envEquiv ω)) (AnomalousScaling.cube 0 (-2)) *ᵥ ξ) := by
    simpa only [← cube_eq, MeasurableEquiv.symm_apply_apply] using henergy
  simpa only [hξeq, hμeq, he, logRate, dissipationAvg_eq, MeasurableEquiv.symm_apply_apply] using
    hω p q hp (hp'.trans hpflat) hq (hq'.trans hqflat) ξ hunit henergy'

/-- Proposition 4.4. Quantitative probability bound for a prescribed flat cube. -/
theorem flat_zone_prob_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c γA : ℝ, 0 < c ∧ 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (x₀ : Vec d) (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 / 9 → Metric.ball x₀ (ℓ / 2) ⊆ cube 0 (-2) →
        P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
            ∃ a : ℝ, ∀ x ∈ Metric.ball x₀ (ℓ / 2), inviscidSolution 0 ξ ω x = a} ≤
          ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(c * ℓ ^ (2 + d) / γ))) := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨c, γb, hc, hγb, hb⟩ := QuenchedIntermittency.flat_zone_prob_le d hd cstar hcstar
  refine ⟨c, min γb (min γa (1 / 4)), hc, lt_min hγb (lt_min hγa (by norm_num)), by simp, ?_⟩
  intro γ hγ hsmall P hP hR x₀ ℓ hℓ hℓ' hQ
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hA := ha γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR
  refine (measure_event_eq M rfl ?_).trans_le
    (hb γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR x₀ ℓ hℓ hℓ' (by rwa [← cube_eq]))
  filter_upwards [ae_inviscidSolution hd hcap hcstar.1 hν hP hA] with ω hω
  simp only [hω]
  rfl

/-- Theorem 4.7(a)–(c). Nonconstancy, local Sobolev failure and positive definite energy. -/
theorem no_flat_zones (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∀ μ : ℤ → EnergyMeasure d,
        (∀ m, IsEnergyMeasure P m (μ m)) →
      ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), vnorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < ξ ⬝ᵥ (μ m ω V *ᵥ ξ) ∧ (μ m ω V).PosDef := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γb, hγb, hb⟩ := QuenchedIntermittency.no_flat_zones d hd cstar hcstar
  refine ⟨min γb (min γa (1 / 4)), lt_min hγb (lt_min hγa (by norm_num)), by simp, ?_⟩
  intro γ hγ hsmall P hP hR hAN μ hμ
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hAN' := (hasPropertyAN_iff hd hcap hcstar.1 hν hP).1 hAN
  have hA := ha γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR
  have hb' := hb γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR hAN'
    (fun m ω ↦ μ m (envEquiv.symm ω)) (fun m ↦ (isEnergyMeasure_iff hd hcap hcstar.1 hν hP m _).1 (hμ m))
  filter_upwards [ae_inviscidSolution hd hcap hcstar.1 hν hP hA,
    ae_of_lib hd hcap hcstar.1 hν hP hb'] with ω hω hω' m ξ hξ V hV hsub
  rw [hω m ξ, memLocalSobolev_iff]
  simpa only [MeasurableEquiv.symm_apply_apply, quad_eq] using
    hω' m ξ hξ V hV (by rwa [← cube_eq])

private theorem exponents_every_slope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γq cflat : ℝ, 0 < γq ∧ γq ≤ 1 / 4 ∧ 0 < cflat ∧ ∀ cflat' ≤ cflat, ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat' * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent P p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent P q x),
      ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
      ∀ᵐ ω ∂P, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, vnorm ξ = 1 →
          Tendsto (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop
            (𝓝 (inviscidExponent P p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidDissipationAvg μ q ((k : ℤ) + 2) ξ ω))) atTop
            (𝓝 (dissipationExponent P q (hμ q hq hq') : EReal)) := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γb, cf, hγb, hcf, hb⟩ := QuenchedIntermittency.exponents_every_slope d hd cstar hcstar κ hκ
  refine ⟨min γb (min γa (1 / 4)), cf, lt_min hγb (lt_min hγa (by norm_num)), by simp, hcf, ?_⟩
  intro cf' hcfle γ hγ hsmall hlen pflat P hP hR hAN
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hAN' := (hasPropertyAN_iff hd hcap hcstar.1 hν hP).1 hAN
  have hA := ha γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR
  have hB := ae_inviscidCellMatrix hd hcap hcstar.1 hν hP hA
  obtain ⟨hξ, hμ, h⟩ := hb γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR hAN'
  have hlen_nonneg : 0 ≤ hlen := blockLength_nonneg (by linarith [hκ.1])
  have hpflat : pflat ≤ cf * (γ * hlen) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hcfle (Real.rpow_nonneg (mul_nonneg hγ.le hlen_nonneg) _)
  have hqflat : pflat / 2 ≤ cf * (γ * hlen) ^ (-(1 / 2 : ℝ)) / 2 := by gcongr
  have hξ' (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) : ∃! x, IsInviscidExponent P p x :=
    unique_transport (lib_inviscidExponent_iff M rfl hB p) (hξ p hp (hp'.trans hpflat))
  have hμ' (q : ℝ) (hq : 1 ≤ q) (hq' : q ≤ pflat / 2) : ∃! x, IsDissipationExponent P q x :=
    unique_transport (lib_dissipationExponent_iff hd hcap hcstar.1 hν hP q) (hμ q hq (hq'.trans hqflat))
  refine ⟨hξ', hμ', ?_⟩
  intro μ hmeasure
  have hmeasure' := (isEnergyMeasure_iff hd hcap hcstar.1 hν hP 0 μ).1 hmeasure
  filter_upwards [ae_inviscidSpatialAvg hB, ae_of_lib hd hcap hcstar.1 hν hP (h _ hmeasure')]
    with ω hX hω p q hp hp' hq hq' ξ hunit
  have he (k : ℕ) := hX p 0 (-((k : ℤ) + 2)) (by omega) ξ
  have hξeq : inviscidExponent P p (hξ' p hp hp') =
      QuenchedIntermittency.inviscidExponent M p (hξ p hp (hp'.trans hpflat)) :=
    choose_transport (lib_inviscidExponent_iff M rfl hB p) (hξ' p hp hp') (hξ p hp (hp'.trans hpflat))
  have hμeq : dissipationExponent P q (hμ' q hq hq') =
      QuenchedIntermittency.dissipationExponent M q (hμ q hq (hq'.trans hqflat)) :=
    choose_transport (lib_dissipationExponent_iff hd hcap hcstar.1 hν hP q) (hμ' q hq hq') (hμ q hq (hq'.trans hqflat))
  simpa only [hξeq, hμeq, he, logRate, dissipationAvg_eq, MeasurableEquiv.symm_apply_apply] using
    hω p q hp (hp'.trans hpflat) hq (hq'.trans hqflat) ξ hunit

private theorem rate_two_every_slope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB : ℝ, 0 < γB ∧ γB ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
        Tendsto (fun k : ℕ ↦
            logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) ξ ω))) atTop (𝓝 (γ : EReal)) ∧
        ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γb, hγb, hb⟩ := QuenchedIntermittency.rate_two_every_slope d hd cstar hcstar κ hκ
  refine ⟨min γb (min γa (1 / 4)), lt_min hγb (lt_min hγa (by norm_num)), by simp, ?_⟩
  intro γ hγ hsmall P hP hR hAN
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hAN' := (hasPropertyAN_iff hd hcap hcstar.1 hν hP).1 hAN
  have hA := ha γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR
  have hB := ae_inviscidCellMatrix hd hcap hcstar.1 hν hP hA
  have h := hb γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR hAN'
  filter_upwards [ae_inviscidSpatialAvg hB, ae_of_lib hd hcap hcstar.1 hν hP h] with ω hX hω ξ hξ p hp
  have he (r : ℝ) (k : ℕ) := hX r 0 (-((k : ℤ) + 2)) (by omega) ξ
  simpa only [he, logRate] using hω ξ hξ p hp

private theorem tendsto_prob_degenerate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
      ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
        Tendsto (fun ε : ℝ ↦ P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
            ξ ⬝ᵥ (μ ω (Metric.ball c r) *ᵥ ξ) < ε}) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε : ℝ ↦ P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
            Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
              ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}) (𝓝[>] 0) (𝓝 0) := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γb, hγb, hb⟩ := QuenchedIntermittency.tendsto_prob_degenerate d hd cstar hcstar
  refine ⟨min γb (min γa (1 / 4)), lt_min hγb (lt_min hγa (by norm_num)), by simp, ?_⟩
  intro γ hγ hsmall P hP hR hAN μ hμ c r hr hQ
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (by simp)⟩
  have hν : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν hP
  have hM := isShellModel_toModel hd hcap hcstar.1 hν hP
  have hMR := isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR
  have hAN' := (hasPropertyAN_iff hd hcap hcstar.1 hν hP).1 hAN
  have hA := ha γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hMR
  have hb' := hb γ hγ (hsmall.trans (min_le_left _ _)) M hM hMR hAN' _
    ((isEnergyMeasure_iff hd hcap hcstar.1 hν hP 0 μ).1 hμ) c r hr (by rwa [← cube_eq])
  constructor
  · refine hb'.1.congr (fun ε ↦ (measure_event_eq M rfl ?_).symm)
    exact Filter.Eventually.of_forall fun ω ↦ by
      simp only [Set.mem_ofPred_eq, MeasurableEquiv.symm_apply_apply]
      rfl
  · refine hb'.2.congr (fun ε ↦ (measure_event_eq M rfl ?_).symm)
    filter_upwards [ae_inviscidSolution hd hcap hcstar.1 hν hP hA] with ω hω
    simp only [hω]
    rfl

/-- Theorem 4.7, last sentence. Along every unit slope, the central-ninth gradient limit
of [AZ3, Remark 4.3] fails the endpoint Sobolev bound almost surely.
The matrix pairing represents the rank-one readout `(T ξ) ξᵀ`. -/
theorem centralNinthLimit_not_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∃ T : Env d → NinthTest d → ℝ, IsNinthLimit P γ T ∧
        ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 →
          ninthSobolevNegNorm (γ / 2)
            (fun Φ ↦ T ω (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤ := by
  let := fin_dim hd
  obtain ⟨γA, hγA, h⟩ := QuenchedIntermittency.centralNinthLimit_not_mem d hd cstar hcstar
  refine ⟨min γA (1 / 4), lt_min hγA (by norm_num), min_le_right _ _, ?_⟩
  intro γ hγ hsmall P hP hR hAN
  have hcap : 0 < γ ∧ γ ≤ 1 / 4 := ⟨hγ, hsmall.trans (min_le_right _ _)⟩
  let M := toModel hd hcap hcstar.1 one_pos hP
  obtain ⟨hu, hend⟩ := h γ hγ (hsmall.trans (min_le_left _ _)) M
    (isShellModel_toModel hd hcap hcstar.1 one_pos hP)
    (isRotationInvariant_toModel hd hcap hcstar.1 one_pos hP hR)
    ((hasPropertyAN_iff hd hcap hcstar.1 one_pos hP).1 hAN)
  obtain ⟨T, hT, hG⟩ := (Classical.choose_spec hu).1
  have hend' : ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vnorm ξ = 1 →
      ninthSobolevNegNorm (γ / 2) (fun Φ ↦ T ω (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤ := by
    change (T : Filter.Germ (ae M.P.toMeasure) (NinthTest d → ℝ)) = _ at hG
    unfold QuenchedIntermittency.centralNinthLimit at hend
    rw [← hG] at hend
    exact hend
  exact ⟨T ∘ envEquiv, ninthLimit_of_lib hd hcap hcstar.1 hP hT,
    ae_of_lib hd hcap hcstar.1 one_pos hP hend'⟩

/-- Theorem 4.10(a)–(c). Annealed and quenched logarithmic rates at both viscosities. -/
theorem separation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ cG : ℝ, 0 < cG →
    ∃ a b Λstar : ℝ, 0 < a ∧
    ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 → ∀ Λ : ℝ, Λstar ≤ Λ → ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let h : ℝ := blockLength κ γ
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        HasGaussianComponent P γ cG →
      -- (a), positive viscosity
      (∀ (ν : ℝ), 0 < ν → ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' : Vec d, vnorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (structureFn P ν e' p (n + 2 + k) n)) atTop) ∧
      -- (a), zero viscosity
      (∀ e' : Vec d, vnorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (inviscidStructureFn P e' p ((k : ℤ) + 2))) atTop) ∧
      -- (b), positive viscosity
      (∀ ν : ℝ, 0 < ν → ∀ᵐ ω ∂P, ∀ (n : ℤ) (ξ : Vec d), vnorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (ENNReal.ofReal (spatialAvg ν r (n + 2 + k) n ξ ω))) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (b), zero viscosity, `m = 0`
      (∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) ξ ω))) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (c)
      Creg * Λ < a * Λ ^ 2 - b ∧
      ∀ r : ℝ, p ≤ r →
        (∀ (ν : ℝ), 0 < ν → ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          ∀ e' : Vec d, vnorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            logRate ((k : ℝ) + 2) (structureFn P ν e' r (n + 2 + k) n)) atTop) ∧
        (∀ e' : Vec d, vnorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            logRate ((k : ℝ) + 2) (inviscidStructureFn P e' r ((k : ℤ) + 2))) atTop) ∧
        Creg * Real.sqrt γ * r < r / p * (a * Λ ^ 2 - b) := by
  let := fin_dim hd
  obtain ⟨γa, hγa, ha⟩ := IntermittentField.existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨Creg, hCreg, h⟩ := QuenchedIntermittency.separation d hd cstar hcstar
  refine ⟨Creg, hCreg, ?_⟩
  intro cG hcG
  obtain ⟨a, b, Λstar, ha', h⟩ := h cG hcG
  refine ⟨a, b, Λstar, ha', ?_⟩
  intro κ hκ Λ hΛ Cmol hmol
  obtain ⟨γ₀, hγ₀, hp₀, h⟩ := h κ hκ Λ hΛ Cmol hmol
  let δ := min γ₀ (min γa (1 / 4))
  have hδ : 0 < δ := lt_min hγ₀ (lt_min hγa (by norm_num))
  have hΛpos : 0 < Λ := by
    have hz : 0 < γ₀ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hγ₀ _
    by_contra! hΛneg
    linarith [mul_nonpos_of_nonpos_of_nonneg hΛneg hz.le]
  have hδ₀ : δ ≤ γ₀ := min_le_left _ _
  have hδa : δ ≤ γa := (min_le_right _ _).trans (min_le_left _ _)
  have hδcap : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδcap,
    hp₀.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hδ₀ (by norm_num)) hΛpos.le), ?_⟩
  intro γ hγ hsmall hlen p P hP hR hG
  have hcap := And.intro hγ (hsmall.trans hδcap)
  have hlib (ν : ℝ) (hν : 0 < ν) :=
    h γ hγ (hsmall.trans hδ₀) (toModel hd hcap hcstar.1 hν hP)
      (isShellModel_toModel hd hcap hcstar.1 hν hP)
      (isRotationInvariant_toModel hd hcap hcstar.1 hν hP hR)
      (hasGaussianComponent hd hcap hcstar.1 hν hP cG hcG hG)
  have hν₁ : (0 : ℝ) < 1 := zero_lt_one
  let M := toModel hd hcap hcstar.1 hν₁ hP
  have hA := ha γ hγ (hsmall.trans hδa) M
    (isShellModel_toModel hd hcap hcstar.1 hν₁ hP)
    (isRotationInvariant_toModel hd hcap hcstar.1 hν₁ hP hR)
  have hB := ae_inviscidCellMatrix hd hcap hcstar.1 hν₁ hP hA
  have hS (e' : Vec d) (r : ℝ) (k : ℕ) :=
    inviscidStructureFn_eq M rfl hB e' r ((k : ℤ) + 2) (by omega)
  have hSν (ν : ℝ) (hν : 0 < ν) (e' : Vec d) (r : ℝ) (n : ℤ) (k : ℕ) :=
    structureFn_eq hd hcap hcstar.1 hν hP e' r (n + 2 + k) n (by omega)
  refine ⟨?_, ?_, ?_, ?_, (hlib 1 hν₁).2.2.2.2.1, ?_⟩
  · intro ν hν n hn e' he'
    simpa only [logRate, hSν ν hν] using (hlib ν hν).1 n hn e' he'
  · intro e' he'
    simpa only [logRate, hS] using (hlib 1 hν₁).2.1 e' he'
  · intro ν hν
    filter_upwards [ae_spatialAvg hd hcap hcstar.1 hν hP,
      ae_of_lib hd hcap hcstar.1 hν hP (hlib ν hν).2.2.1] with ω hX hω n ξ hξ r hr
    have he (k : ℕ) := hX r (n + 2 + k) n (by omega) ξ
    simpa only [logRate, he] using hω n ξ hξ r hr
  · filter_upwards [ae_inviscidSpatialAvg hB,
      ae_of_lib hd hcap hcstar.1 hν₁ hP (hlib 1 hν₁).2.2.2.1] with ω hX hω ξ hξ r hr
    have he (k : ℕ) := hX r 0 (-((k : ℤ) + 2)) (by omega) ξ
    simpa only [logRate, he] using hω ξ hξ r hr
  · intro r hr
    refine ⟨?_, ?_, ((hlib 1 hν₁).2.2.2.2.2 r hr).2.2⟩
    · intro ν hν n hn e' he'
      simpa only [logRate, hSν ν hν] using ((hlib ν hν).2.2.2.2.2 r hr).1 n hn e' he'
    · intro e' he'
      simpa only [logRate, hS] using ((hlib 1 hν₁).2.2.2.2.2 r hr).2.1 e' he'

/-- Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.8, with a common order range and shared lower-bound constants. -/
theorem lower_bounds_and_quenched_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ Cexp Cα C₆ C₁ Cn : ℝ) (k₀ Δ : ℕ),
      0 < cflat ∧ cflat ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      1 ≤ Cexp ∧ 1 ≤ Cα ∧ 1 ≤ C₆ ∧ 1 ≤ C₁ ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
      (∀ Cmol : ℝ, 0 ≤ Cmol →
        ∃ cs cn γstar : ℝ, 0 < cs ∧ cs ≤ 1 ∧ 0 < cn ∧ cn ≤ 1 ∧ 0 < γstar ∧ γstar ≤ 1 / 4 ∧
        -- Theorem 4.1
        (∀ γ : ℝ, 0 < γ → γ ≤ γstar →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ ν : ℝ, 0 < ν →
        ∀ e' : Vec d, vnorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        let kin : ℤ := max 2 ⌈C₆ * p / h⌉ * blockLength κ γ + 2
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ (m m' : ℤ) (y : Fin d → ℤ),
          cube (latticePt m' y) m' ⊆ cube 0 (m - 2) → (k₀ : ℤ) + kin ≤ m' - n →
        ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
        ∃ G : Set (Env d),
          P Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
          ∀ η : ℝ, 0 < η →
            C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
                ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                  (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, vnorm ξ = 1 →
            η ≤ ξ ⬝ᵥ (energyTensor P ν m (cube (latticePt m' y) m') ω *ᵥ ξ) →
            ENNReal.ofReal (cs ^ p * η ^ (p / 2) *
                (3 : ℝ) ^ (-(γ * (growthExponent d p * (1 + Cexp / h) - p / 2) *
                  ((m - m' + k : ℤ) : ℝ)))) * structureFn P ν e' p m n ≤
              ENNReal.ofReal (avg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'}
                fun z ↦ vnorm
                  (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ) ^ p)) ∧
        -- Corollary 4.2
        (∀ γ : ℝ, 0 < γ → γ ≤ γstar →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ η : ℝ, 0 < η → η ≤ 1 →
        (∃ N₀ : ℕ,
          ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
          ∀ ν : ℝ, 0 < ν →
        ∀ e' : Vec d, vnorm e' = 1 →
          ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
          ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
          ∃ G : Set (Env d),
            P Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vnorm ξ = 1 →
              η ≤ ξ ⬝ᵥ (energyTensor P ν (n + N) (cube 0 (n + N - 2)) ω *ᵥ ξ) →
              ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                  ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
                structureFn P ν e' p (n + N) n ≤
                ENNReal.ofReal (spatialAvg ν p (n + N) n ξ ω)) ∧
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ ν : ℝ, 0 < ν →
        ∀ e' : Vec d, vnorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, 2 ≤ N →
          ∀ ξ : Vec d, vnorm ξ = 1 →
            η ≤ ξ ⬝ᵥ (energyTensor P ν (n + N) (cube 0 (n + N - 2)) ω *ᵥ ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn P ν e' p (n + N) n ≤
              ENNReal.ofReal (spatialAvg ν p (n + N) n ξ ω))) ∧
      ∃ γq γB γA : ℝ, 0 < γq ∧ γq ≤ γB ∧ γB ≤ γA ∧ γA ≤ 1 / 4 ∧
        -- Theorem 4.3
        (∀ γ : ℝ, 0 < γ → γ ≤ γq →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent P p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent P q x),
        ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
        ∀ᵐ ω ∂P, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
            (hq' : q ≤ pflat / 2),
          ∀ ξ : Vec d, vnorm ξ = 1 →
            0 < ξ ⬝ᵥ (μ ω (cube 0 (-2)) *ᵥ ξ) →
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop
              (𝓝 (inviscidExponent P p (hξ p hp hp') : EReal)) ∧
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidDissipationAvg μ q ((k : ℤ) + 2) ξ ω))) atTop
              (𝓝 (dissipationExponent P q (hμ q hq hq') : EReal))) ∧
        -- Corollary 4.8(a)
        (∀ γ : ℝ, 0 < γ → γ ≤ γq →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent P p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent P q x),
        ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
        ∀ᵐ ω ∂P, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
            (hq' : q ≤ pflat / 2),
          ∀ ξ : Vec d, vnorm ξ = 1 →
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop
              (𝓝 (inviscidExponent P p (hξ p hp hp') : EReal)) ∧
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidDissipationAvg μ q ((k : ℤ) + 2) ξ ω))) atTop
              (𝓝 (dissipationExponent P q (hμ q hq hq') : EReal))) ∧
        -- Corollary 4.8(b)
        (∀ γ : ℝ, 0 < γ → γ ≤ γB →
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
        ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
          Tendsto (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) ξ ω))) atTop (𝓝 (γ : EReal)) ∧
          ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop) ∧
        -- Corollary 4.8(c)
        (∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
        ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
        ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
          Tendsto (fun ε : ℝ ↦ P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
              ξ ⬝ᵥ (μ ω (Metric.ball c r) *ᵥ ξ) < ε}) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε : ℝ ↦ P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
              Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
                ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}) (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨cf₁, c₀, Ce, Cα, C₆, C₁, k₀, Δ, hcf₁, hcf₁', h₀, h₀', he, hα, h₆, h₁, hk₀, hΔ, hI⟩ :=
    lower_bound_interior d hd cstar hcstar κ hκ
  obtain ⟨cf₂, C₂, Cn, hcf₂, _, _, hN⟩ := lower_bound_ninth d hd cstar hcstar κ hκ
  obtain ⟨γ₃, cf₃, hγ₃, _, hcf₃, hE⟩ := exponents_one_realization d hd cstar hcstar κ hκ
  obtain ⟨γ₄, cf₄, hγ₄, _, hcf₄, hS⟩ := exponents_every_slope d hd cstar hcstar κ hκ
  obtain ⟨γB, hγB, _, hB⟩ := rate_two_every_slope d hd cstar hcstar κ hκ
  obtain ⟨γA, hγA, hcap, hA⟩ := tendsto_prob_degenerate d hd cstar hcstar
  let cf := min (min cf₁ cf₂) (min cf₃ cf₄)
  let C := max C₁ C₂
  have hc₁ : cf ≤ cf₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂ : cf ≤ cf₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hc₃ : cf ≤ cf₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₄ : cf ≤ cf₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cf, c₀, Ce, Cα, C₆, C, Cn, k₀, Δ,
    lt_min (lt_min hcf₁ hcf₂) (lt_min hcf₃ hcf₄), hc₁.trans hcf₁',
    h₀, h₀', he, hα, h₆, h₁.trans (le_max_left _ _), hk₀, hΔ, ?_, ?_⟩
  · intro Cmol hmol
    obtain ⟨cs, γI, hcs, hcs', hγI, hcapI, hI⟩ := hI cf hc₁ C (le_max_left _ _) Cmol hmol
    obtain ⟨γN, cn, hγN, _, hcn, hcn', hN⟩ := hN cf hc₂ C (le_max_right _ _) Cmol hmol
    exact ⟨cs, cn, min γI γN, hcs, hcs', hcn, hcn', lt_min hγI hγN,
      (min_le_left _ _).trans hcapI, fun γ hγ hsmall ↦ hI γ hγ (hsmall.trans (min_le_left _ _)),
      fun γ hγ hsmall ↦ hN γ hγ (hsmall.trans (min_le_right _ _))⟩
  · refine ⟨min (min γ₃ γ₄) (min γB γA), min γB γA, γA,
      lt_min (lt_min hγ₃ hγ₄) (lt_min hγB hγA), min_le_right _ _, min_le_right _ _, hcap,
      ?_, ?_, ?_, hA⟩
    · exact fun γ hγ hsmall ↦ hE cf hc₃ γ hγ ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _))
    · exact fun γ hγ hsmall ↦ hS cf hc₄ γ hγ ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _))
    · exact fun γ hγ hsmall ↦ hB γ hγ (hsmall.trans (min_le_left _ _))

/-- Proposition 4.6(a)–(c). Gaussian shells, Gaussian addition with support containment, and locally finite expansions with conditionally independent atomless weights, respectively. -/
theorem laws_with_propertyAN (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (hrot : IsRotationInvariant P) :
    (IsCentredGaussian
      (fun (t : Vec d × Fin d × Fin d) (ω : Env d) ↦ (ω 0).1 t.1 t.2.1 t.2.2)
      P →
      HasPropertyAN P) ∧
    (∀ (Ω' : Type) [_mΩ : MeasurableSpace Ω'] (P' : Measure Ω') [_prob : IsProbabilityMeasure P']
    (j g r : Ω' → Shell d) (_hj : Measurable j) (_hg : Measurable g) (_hr : Measurable r)
    (_hlaw : P'.map j = P.map (fun ω ↦ ω 0))
    (_hsum : ∀ ω' x, (j ω').1 x = (g ω').1 x + (r ω').1 x)
    (_hindep : IndepFun g r P')
    (_hG : IsCentredGaussian
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').1 t.1 t.2.1 t.2.2) P')
    (_hsupp : (P'.map r).support ⊆ (P'.map g).support),
      HasPropertyAN P) ∧
    (∀ (Ω' : Type) [_mΩ : MeasurableSpace Ω'] [_borelΩ : StandardBorelSpace Ω'] (P' : Measure Ω')
    [_prob : IsProbabilityMeasure P'] (I : Type) [_countI : Countable I] (W : I → Ω' → ℝ)
    (F : I → Ω' → Shell d) (j : Ω' → Shell d) (_hW : ∀ i, Measurable (W i))
    (hF : Measurable fun ω' i ↦ F i ω') (_hj : Measurable j)
    (_hlaw : P'.map j = P.map (fun ω ↦ ω 0))
    (_hfin : ∀ᵐ ω' ∂P', ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i ω').1 x ≠ 0}.Finite)
    (_hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').1 x = ∑' i, W i ω' • (F i ω').1 x)
    (_hcond : iCondIndepFun (MeasurableSpace.comap (fun ω' i ↦ F i ω') inferInstance)
      hF.comap_le W P')
    (_hatom : ∀ i, ∀ᵐ ω' ∂P', NullSingletonClass (condDistrib (W i) (fun ω' i ↦ F i ω') P' fun i ↦ F i ω')),
      HasPropertyAN P) := by
  refine ⟨hasPropertyAN_of_gaussian d hd cstar hcstar γ hγ P hP hrot, ?_, ?_⟩
  · intro Ω' m P' hprob j g r hj hg hr hlaw hsum hindep hG hsupp
    exact hasPropertyAN_of_gaussian_add d hd cstar hcstar γ hγ P hP hrot Ω' P'
      j g r hj hg hr hlaw hsum hindep hG hsupp
  · intro Ω' m hs P' hprob I hI W F j hW hF hj hlaw hfin hsum hcond hatom
    exact hasPropertyAN_of_atomless_weights d hd cstar hcstar γ hγ P hP hrot Ω' P'
      I W F j hW hF hj hlaw hfin hsum hcond hatom

/-- Theorem 4.10, last sentence. Gaussian shells give a Gaussian component of strength `cstar`. -/
theorem gaussianComponent_of_gaussian {P : Measure (Env d)} {γ cstar : ℝ}
    (hP : IsShellModel P γ cstar) (hR : IsRotationInvariant P)
    (h0 : IsCentredGaussian (fun (t : Vec d × Fin d × Fin d) (ω : Env d) ↦
      (ω 0).1 t.1 t.2.1 t.2.2) P) : HasGaussianComponent P γ cstar :=
  gaussianComponent_of_gaussian_shells hP hR h0

section
open Homogenization Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions SpontaneousStochasticity
open SpontaneousStochasticity.Gaussian IntermittentField.NonVacuity

private theorem gaussianCstar_mul_amplitude {d : ℕ} (a r : ℝ) (psi : Homogenization.Vec d → ℝ) :
    gaussianCstar d (a * r) psi = gaussianCstar d a psi * r ^ 2 := by
  simp only [gaussianCstar, mul_pow, div_mul_eq_mul_div₀]
  congr 1
  ac_rfl

private theorem centredGaussian_zeroShell {psi : Homogenization.Vec d → ℝ} (hpsi : IsShellProfile d psi) (a γ : ℝ)
    (M : ABKModel d) (hM : M.P = gaussianShellLaw d γ a psi) :
    IsCentredGaussian (zeroShellEntry (d := d)) (compactLaw M.P) := by
  set μ := gaussianZeroShellLaw d a psi
  have hμ := isGaussianZeroShellLaw_gaussianZeroShellLaw hpsi a
  have he : Measurable (fun ω : ℤ → ShellField d => ω 0) := measurable_pi_apply 0
  have hmap : M.P.toMeasure.map (fun ω => ω 0) = μ.toMeasure := by
    have h := congrArg ProbabilityMeasure.toMeasure (zeroShellLaw_shellSequenceLawOf γ μ)
    simp only [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map] at h
    rw [hM]
    exact h
  refine ⟨⟨fun I ↦ ⟨?_, ?_⟩⟩, fun t ↦ ?_⟩
  · exact (Measurable.of_eval fun t ↦ measurable_shellEntry 0 _ _ _).aemeasurable
  · let ev : ShellField d → I → ℝ := fun j t ↦ j t.1.1 t.1.2.1 t.1.2.2
    have hev : Measurable ev := Measurable.of_eval fun t ↦ ShellField.measurable_eval_entry _ _ _
    have hZ : Measurable fun (ω : Env d) (t : I) ↦ zeroShellEntry t.1 ω :=
      Measurable.of_eval fun t ↦ measurable_shellEntry 0 _ _ _
    have h := (hμ.gaussian.hasGaussianLaw I).isGaussian_map
    change IsGaussian ((M.P.toMeasure.map envEquiv.symm).map fun (ω : Env d) (t : I) ↦ zeroShellEntry t.1 ω)
    rw [Measure.map_map hZ envEquiv.symm.measurable]
    change IsGaussian (μ.toMeasure.map ev) at h
    rw [← hmap, Measure.map_map hev he] at h
    exact h
  · unfold compactLaw
    rw [integral_map_equiv]
    have h := hμ.mean_zero t.1 t.2.1 t.2.2
    rw [← hmap, integral_map he.aemeasurable
      (ShellField.measurable_eval_entry _ _ _).aestronglyMeasurable] at h
    exact h

/-- For sufficiently small positive `cstar`, a rotation-invariant shell law satisfies (AN)
and has a Gaussian component of strength `cstar`. -/
theorem exists_model_AN_gaussian (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ P : Measure (Env d), IsShellModel P γ cstar ∧
        IsRotationInvariant P ∧ HasPropertyAN P ∧ HasGaussianComponent P γ cstar := by
  have hpsi := isShellProfile_radialProfile hd
  obtain ⟨a0, ha0, hS⟩ := shellLaw_gaussianShellLaw d hd _ hpsi
  have hg0 : 0 < gaussianCstar d a0 (radialProfile d) := gaussianCstar_pos hd hpsi ha0.ne'
  set g0 := gaussianCstar d a0 (radialProfile d)
  refine ⟨min g0 (3 / 2), lt_min hg0 (by norm_num), min_le_right _ _, ?_⟩
  intro cstar hc hc' γ hγ hγ'
  have hc'' : cstar ≤ g0 := hc'.trans (min_le_left _ _)
  have hratio : 0 < cstar / g0 := div_pos hc hg0
  set a := a0 * Real.sqrt (cstar / g0)
  have ha : 0 < a := mul_pos ha0 (Real.sqrt_pos.2 hratio)
  have ha' : a ≤ a0 := mul_le_of_le_one_right ha0.le
    (Real.sqrt_le_one.2 ((div_le_one hg0).2 hc''))
  have hca : gaussianCstar d a (radialProfile d) = cstar := by
    rw [gaussianCstar_mul_amplitude, Real.sq_sqrt hratio.le, mul_div_cancel₀ cstar hg0.ne']
  have hP := hS a ha ha' γ hγ hγ'
  rw [hca] at hP
  obtain ⟨M, -, hγM, hPM, hcM⟩ := exists_abkModel_of_shellLaw hP 1 one_pos
  have hM := rev_isShellModel M ⟨hγM, hcM, pointRangeDependence_of_gaussian hpsi a γ M hPM⟩
  have hR := rev_isRotationInvariant M
    (isRotationInvariant_of_gaussian hpsi radialProfile_orthogonal a γ M hPM)
  have hG := centredGaussian_zeroShell hpsi a γ M hPM
  exact ⟨_, hM, hR, (laws_with_propertyAN d hd cstar ⟨hc, hc'.trans (min_le_right _ _)⟩ γ
    ⟨hγ, hγ'⟩ _ hM hR).1 hG, gaussianComponent_of_gaussian hM hR hG⟩
end

end
end QI
end IntermittencyChallenge
end
