module

public import LagrangianIntermittency.PathWings.Tilt.Dissipation
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Paths.Measurable.Indep
public import LagrangianIntermittency.Paths.Measurable.Grad
import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.Common.Elementary
import LagrangianIntermittency.Similarity.Share.Cells

/-! # The moments of the path observables under the joint law (`sections/04:102`, `01-statements.tex:247`)

`𝔼[Z^t] = 3^{-nt} S^L_t` for `Z = 3^{-n}|𝖬_{τ_n}|` (`ljwing_mom_inc`), `3^{-nt} S^{L,*}_t` for
`Z = 3^{-n}𝖬*_{τ_n}` (`ljwing_mom_max`), and `(2τ_nσ̄_m)^{-t} D^L_{2t}` for `Z = A_{τ_n}/(2τ_nσ̄_m)`
(`ljwing_mom_diss`), all as `P ⊗ π`-integrals of the quenched functions; `ljwing_slope_cases` reads these
integrals for the slope laws `σ` and `δ_ξ` as the annealed `S^L_p(m,n)`, `S^L_p(m,n;ξ)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling SpontaneousStochasticity
  MarkovProcess Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 IntermittentField
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- The slope laws of Theorem 3.11: `σ` (the uniform law on the unit sphere) or `δ_{±e_i}`. -/
@[expose] def ljwing_IsSlopeLaw (d : ℕ) (π : Measure (Vec d)) : Prop :=
  π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
    ∃ i : Fin d, π = Measure.dirac (Pi.single i 1) ∨ π = Measure.dirac (-Pi.single i 1)

/-- The uniform sphere law or a Dirac law at a slope satisfying `S`. -/
@[expose] def ljwing_IsSlopeLawOn (S : Vec d → Prop) (π : Measure (Vec d)) : Prop :=
  π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
    ∃ ξ, S ξ ∧ π = Measure.dirac ξ

/-- Coordinate slopes are admissible for the original wings. -/
theorem ljwing_slopeLaw_axis {π : Measure (Vec d)} (hπ : ljwing_IsSlopeLaw d π) :
    ljwing_IsSlopeLawOn (fun ξ ↦ ∃ i : Fin d,
      ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d))) π := by
  rcases hπ with h | ⟨i, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, ⟨i, Or.inl rfl⟩, h⟩
  · exact Or.inr ⟨_, ⟨i, Or.inr rfl⟩, h⟩

/-- Resolve the slope integral for the uniform and fixed slope laws. -/
theorem ljwing_slope_cases_on {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Vec d → Prop} {π : Measure (Vec d)} [IsProbabilityMeasure π]
    (hπ : ljwing_IsSlopeLawOn S π) {f : Ω × Vec d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂(P.prod π) =
      ∫⁻ ξ, ∫⁻ ω, f (ω, WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂P ∂sphereProb d) ∨
    ∃ ξ, S ξ ∧
      ∫⁻ q, f q ∂(P.prod π) = ∫⁻ ω, f (ω, ξ) ∂P := by
  rcases hπ with rfl | ⟨ξ, hξ, rfl⟩
  · left
    have hsp : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)) :=
      (PiLp.continuous_ofLp 2 _).measurable.comp measurable_subtype_coe
    rw [lintegral_prod_symm _ hf.aemeasurable,
      lintegral_map (hf.lintegral_prod_left') hsp]
  · exact Or.inr ⟨ξ, hξ, by rw [lintegral_prod_symm _ hf.aemeasurable, lintegral_dirac]⟩

/-- A `P ⊗ π`-integral for a slope law is the `σ`-average of the `P`-integrals, or the `P`-integral at
a slope `ξ ∈ {±e_i}`. -/
theorem ljwing_slope_cases {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {π : Measure (Vec d)} [IsProbabilityMeasure π] (hπ : ljwing_IsSlopeLaw d π) {f : Ω × Vec d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂(P.prod π) =
      ∫⁻ ξ, ∫⁻ ω, f (ω, WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∂P ∂sphereProb d) ∨
    ∃ i : Fin d, ∃ ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)),
      ∫⁻ q, f q ∂(P.prod π) = ∫⁻ ω, f (ω, ξ) ∂P := by
  rcases ljwing_slope_cases_on P (ljwing_slopeLaw_axis hπ) hf with h | ⟨ξ, ⟨i, hξ⟩, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, ξ, hξ, h⟩

theorem ljwing_startAverage_mul {L : Vec d → PathLaw d} {S : Set (Vec d)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (G : ContinuousPath (Vec d) → ℝ≥0∞) :
    startAverage L S (fun w ↦ c * G w) = c * startAverage L S G := by
  unfold startAverage
  simp_rw [lintegral_const_mul' _ _ hc]
  rw [mul_left_comm]

variable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
  (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d)) [IsProbabilityMeasure π] (m n : ℤ)

/-- `𝔼[Z^t] = 3^{-nt} S^L_t` for `Z = 3^{-n}|𝖬_{τ_n}|`, as a `P ⊗ π`-integral. -/
theorem ljwing_mom_inc {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y, ljwing_obsInc M m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hc hd hγ π m =
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * t)) *
        ∫⁻ q, quenchedLagStructureFn M hd hγ t m n q.2 q.1 ∂(M.P.toMeasure.prod π) := by
  have : NeZero d := ⟨by omega⟩
  rw [ljwing_moment_eq M hM hc hd hγ π m (ljwing_measurable_obsInc M m n) t,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q ↦ ?_
  unfold quenchedLagStructureFn
  rw [← ljwing_startAverage_mul ENNReal.ofReal_ne_top]
  congr 1
  funext w
  unfold ljwing_obsInc
  have h3 : 0 ≤ (3 : ℝ) ^ (-n) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h3 (abs_nonneg _)) ht,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    Real.mul_rpow h3 (abs_nonneg _), Common.three_zpow_neg_rpow]

/-- `𝔼[Z^t] = 3^{-nt} S^{L,*}_t` for `Z = 3^{-n}𝖬*_{τ_n}`, as a `P ⊗ π`-integral. -/
theorem ljwing_mom_max {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y, ljwing_obsMax M m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hc hd hγ π m =
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * t)) *
        ∫⁻ q, quenchedLagMaxStructureFn M hd hγ t m n q.2 q.1 ∂(M.P.toMeasure.prod π) := by
  have : NeZero d := ⟨by omega⟩
  rw [ljwing_moment_eq M hM hc hd hγ π m (ljwing_measurable_obsMax M m n) t,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q ↦ ?_
  unfold quenchedLagMaxStructureFn
  rw [← ljwing_startAverage_mul ENNReal.ofReal_ne_top]
  congr 1
  funext w
  unfold ljwing_obsMax
  have h3 : 0 ≤ (3 : ℝ) ^ (-n) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.ofReal_rpow_of_nonneg h3 ht, Common.three_zpow_neg_rpow]

/-- `𝔼[Z^t] = (2τ_nσ̄_m)^{-t} D^L_{2t}` for `Z = A_{τ_n}/(2τ_nσ̄_m)`, as a `P ⊗ π`-integral; `G` is a
Borel gradient representative. -/
theorem ljwing_mom_diss [NeZero d] {G : (ℤ → ShellField d) → Vec d → Vec d → Vec d}
    (hG : Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ G q.1 q.2.1 q.2.2)
    (hae : ∀ ω ξ, G ω ξ =ᵐ[volume.restrict (cube 0 m)]
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y, ljwing_obsDiss M G m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hc hd hγ π m =
      (ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m) ^ t)⁻¹ *
        ∫⁻ q, quenchedLagDissipationFn M hd hγ (2 * t) m n q.2 q.1 ∂(M.P.toMeasure.prod π) := by
  have hpos : 0 < 2 * diffusiveTime M n * sigmaBar M m := by
    have := Share.sigmaBar_pos M n
    have := Share.sigmaBar_pos M m
    unfold diffusiveTime
    positivity
  have hne : (ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m) ^ t)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hpos) ENNReal.ofReal_ne_top).ne'
  rw [ljwing_moment_eq M hM hc hd hγ π m (ljwing_measurable_obsDiss M hG m n) t,
    ← lintegral_const_mul' _ _ hne]
  refine lintegral_congr fun q ↦ ?_
  unfold quenchedLagDissipationFn
  rw [show 2 * t / 2 = t by ring]
  calc _ = startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2)) fun w ↦
        (ENNReal.ofReal (2 * diffusiveTime M n * sigmaBar M m) ^ t)⁻¹ *
          pathDissipation (cube 0 m) M.nu (G q.1 q.2) (diffusiveTime M n).toNNReal w ^ t := by
        congr 1
        funext w
        unfold ljwing_obsDiss
        rw [ENNReal.div_rpow_of_nonneg _ _ ht, div_eq_mul_inv, mul_comm]
    _ = _ := by
        rw [ljwing_startAverage_mul hne]
        congr 1
        exact (Paths.startAverage_comp_pathDissipation_congr hd hγ ⟨M.nu, M.nu_pos⟩ m q.1
          (cube_isDomain (0 : Vec d) m).1 (cube_sub_two_subset 0 m) M.nu (hae q.1 q.2).symm
          (diffusiveTime M n).toNNReal fun A ↦ A ^ t).symm

/-- A chosen Borel gradient representative (`Paths.exists_gradRepresentative`). -/
@[expose] def ljwing_G [NeZero d] (M : ABKModel d) (m : ℤ) : (ℤ → ShellField d) → Vec d → Vec d → Vec d :=
  Classical.choose (Paths.exists_gradRepresentative M m)

theorem ljwing_G_meas [NeZero d] (M : ABKModel d) (m : ℤ) :
    Measurable fun q : (ℤ → ShellField d) × Vec d × Vec d ↦ ljwing_G M m q.1 q.2.1 q.2.2 :=
  (Classical.choose_spec (Paths.exists_gradRepresentative M m)).1

theorem ljwing_G_ae [NeZero d] (M : ABKModel d) (m : ℤ) (ω ξ) :
    ljwing_G M m ω ξ =ᵐ[volume.restrict (cube 0 m)]
      solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 :=
  (Classical.choose_spec (Paths.exists_gradRepresentative M m)).2.2.2.2 ω ξ

/-- The dissipation observable `A_{τ_n}/(2τ_nσ̄_m)` with the chosen representative. -/
@[expose] def ljwing_obsDissC [NeZero d] (M : ABKModel d) (m n : ℤ) :
    ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞ :=
  ljwing_obsDiss M (ljwing_G M m) m n

theorem ljwing_measurable_obsDissC [NeZero d] (M : ABKModel d) (m n : ℤ) :
    Measurable (ljwing_obsDissC M m n) :=
  ljwing_measurable_obsDiss M (ljwing_G_meas M m) m n

end

end LagrangianIntermittency.PathWings
