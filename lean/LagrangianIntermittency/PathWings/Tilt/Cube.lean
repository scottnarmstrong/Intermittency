module

public import LagrangianIntermittency.PathWings.Tilt.Sim
public import LagrangianIntermittency.PathWings.Tilt.Tilt
public import LagrangianIntermittency.PathWings.Tilt.Wings
import LagrangianIntermittency.Paths.Measurable.Grad
import IntermittentField.Exponents.Conventions.Real

/-! # The tilt bounds `hcube` for the three path observables (`sections/04:105-113`, Lemma 4.4)

`ljwing_Q` is the quenched-then-annealed tail `⨍ 𝖯^x_ω[e ≤ Obs] dx` averaged over `P ⊗ π`; it is the
`Pr N` of the statements (`ljwing_tail_eq` identifies it with the tail under the joint law
`ljwing_law`). `ljwing_hcube` turns `(e.sim.input)` into the hypothesis `hcube` of `ljwing_wings` for
`Pπ = ljwing_IsSlopeLaw`; `ljwing_hcube_inc/max/diss` and `ljwing_wings_inc/max/diss` are the three
observables, with `Z = 3^{-n}|𝖬|`, `3^{-n}𝖬*`, `A_{τ_n}/(2τ_nσ̄_m)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling IntermittentField
  MarkovProcess SpontaneousStochasticity Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- `Pr = ⨍_{P⊗π} ⨍ 𝖯^x_ω[e ≤ Obs] dx`, for a family of observables `Obs M m n` on `((ω, ξ), w)`. -/
@[expose] def ljwing_Q (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞)
    (π : Measure (Vec d)) (M : ABKModel d) (m n : ℤ) (e : ℝ) : ℝ≥0∞ :=
  ∫⁻ q, startAverage (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m q.1) (cube 0 (m - 2))
    (fun w ↦ if ENNReal.ofReal e ≤ Obs M m n (q, w) then 1 else 0) ∂(M.P.toMeasure.prod π)

/-- The tilt bounds of Lemma 4.4 for an admissible family of slope laws. -/
@[expose] def ljwing_HcubeOn (hd : 2 ≤ d) (cstar κ β v t₀ : ℝ)
    (Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞)
    (Pπ : Measure (Vec d) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℝ, ∃ γhat C : ℝ, 0 < γhat ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γhat →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], Pπ π →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m n : ℤ, n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, t₀ ≤ p → 2 * p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H : ℝ := height M.nu γ cstar m n
        let δ : ℝ := C / blockLength κ γ
        0 < H →
        ljwing_Q hd hγ Obs π M m n (Real.exp ((β + v * p) * H)) ≤
          ENNReal.ofReal (Real.exp (-(v / 2 - δ) * p ^ 2 * H + 4 * C * p * p)) ∧
        ∀ s : ℝ, 0 < s → 3 * s ≤ p →
          2 * δ * (p + 3 * s) ^ 2 * H + 2 * (4 * C * p * p) + Real.log 4 ≤ v / 2 * s ^ 2 * H →
          ENNReal.ofReal (Real.exp (-(v / 2 * p ^ 2 + 3 * v * p * s + 4 * v * s ^ 2 +
            δ * (p + 2 * s) ^ 2) * H - 4 * C * p * p - Real.log 2)) ≤
          ljwing_Q hd hγ Obs π M m n (Real.exp ((β + v * p) * H))

/-- The tilt bounds of Lemma 4.4 (the hypothesis `hcube` of `ljwing_wings` with `Pπ = ljwing_IsSlopeLaw`,
`Q = ljwing_Q`, `x p = β + v p`, `p₀ = t₀`). -/
@[expose] def ljwing_Hcube (hd : 2 ≤ d) (cstar κ β v t₀ : ℝ)
    (Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞) :
    Prop :=
  ljwing_HcubeOn hd cstar κ β v t₀ Obs (ljwing_IsSlopeLaw d)

/-- Apply Lemma 4.4 to the moment estimate for the specified slope laws. -/
theorem ljwing_hcube_on (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ)
    {Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞}
    (hO : ∀ M m n, Measurable (Obs M m n)) {β v t₀ : ℝ} (hv : 0 < v) (ht₀ : 0 < t₀)
    {Pπ : Measure (Vec d) → Prop}
    (hsim : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], Pπ π →
      ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
      ∀ m n : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ t : ℝ, t₀ ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H : ℝ := height M.nu γ cstar m n
        let μ : ℝ≥0∞ := ∫⁻ y, Obs M m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hc hd hγ π m
        0 < μ ∧ μ < ⊤ ∧
          |Real.log μ.toReal - (β * t + v / 2 * t ^ 2) * H| ≤
            C' * t ^ 2 * (1 + H / blockLength κ γ)) :
    ljwing_HcubeOn hd cstar κ β v t₀ Obs Pπ := by
  obtain ⟨c₁, hc₁, hc₁1, hs⟩ := hsim
  obtain ⟨γ₀, hγ₀, -, hthr⟩ := exconv_blockLength_threshold hκ 1 (c := 1) one_pos
  refine ⟨c₁, hc₁, hc₁1, fun R ↦ ?_⟩
  obtain ⟨γ', C', hγ', -, hC', h⟩ := hs R
  refine ⟨min γ' γ₀, C', lt_min hγ' hγ₀, hC', fun γ hγ hγγ π _ hπ M hM hrot m n hnm hρ p hp hpc ↦ ?_⟩
  intro H δ hH
  have hh : 1 ≤ (blockLength κ γ : ℝ) := (hthr γ hγ.1 (hγγ.trans (min_le_right _ _))).1
  have hO' : AEMeasurable (fun y : (((ℤ → ShellField d) × Vec d) × Vec d) × ContinuousPath (Vec d) ↦
      Obs M m n (y.1.1, y.2)) (ljwing_law M hM hc hd hγ π m) :=
    ((hO M m n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).aemeasurable
  have hb := ljwing_tail_bounds hO' hv ht₀ (by linarith) (by linarith) hH hp (C := C') (h := blockLength κ γ)
    fun t ht1 ht2 ↦ h γ hγ (hγγ.trans (min_le_left _ _)) π hπ M hM hrot m n hnm hρ t ht1
      (ht2.trans hpc)
  have hQ : ljwing_Q hd hγ Obs π M m n (Real.exp ((β + v * p) * H)) =
      ljwing_law M hM hc hd hγ π m {y | ENNReal.ofReal (Real.exp ((β + v * p) * H)) ≤
        Obs M m n (y.1.1, y.2)} := ljwing_tail_eq M hM hc hd hγ π m (hO M m n) _
  rw [hQ]
  exact hb

/-- `Lemma 4.4` under `(e.sim.input)`: `hcube` of `ljwing_wings` for the slope laws. -/
theorem ljwing_hcube (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ)
    {Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞}
    (hO : ∀ M m n, Measurable (Obs M m n)) {β v t₀ : ℝ} (hv : 0 < v) (ht₀ : 0 < t₀)
    (hsim : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ R : ℝ, ∃ γ' C' : ℝ, 0 < γ' ∧ γ' ≤ 1 / 32 ∧ 1 ≤ C' ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ' →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π →
      ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar, IsRotationInvariant M →
      ∀ m n : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ t : ℝ, t₀ ≤ t → t ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H : ℝ := height M.nu γ cstar m n
        let μ : ℝ≥0∞ := ∫⁻ y, Obs M m n (y.1.1, y.2) ^ t ∂ljwing_law M hM hc hd hγ π m
        0 < μ ∧ μ < ⊤ ∧
          |Real.log μ.toReal - (β * t + v / 2 * t ^ 2) * H| ≤
            C' * t ^ 2 * (1 + H / blockLength κ γ)) :
    ljwing_Hcube hd cstar κ β v t₀ Obs :=
  ljwing_hcube_on hd hc hκ hO hv ht₀ hsim


variable [NeZero d]

/-- `hcube` for the increment `Z = 3^{-n}|𝖬_{τ_n}|`. -/
theorem ljwing_hcube_inc (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ljwing_Hcube hd cstar κ (d / (2 * (d + 2))) (1 / (d + 2)) 2 ljwing_obsInc :=
  ljwing_hcube hd hcstar.1 hκ.1 (fun M m n ↦ ljwing_measurable_obsInc M m n) (by positivity)
    two_pos (ljwing_sim_lag false d hd cstar hcstar κ hκ)

/-- `hcube` for the maximal increment `Z = 3^{-n}𝖬*_{τ_n}`. -/
theorem ljwing_hcube_max (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ljwing_Hcube hd cstar κ (d / (2 * (d + 2))) (1 / (d + 2)) 2 ljwing_obsMax :=
  ljwing_hcube hd hcstar.1 hκ.1 (fun M m n ↦ ljwing_measurable_obsMax M m n) (by positivity)
    two_pos (ljwing_sim_lag true d hd cstar hcstar κ hκ)

/-- `hcube` for the dissipation `Z = A_{τ_n}/(2τ_nσ̄_m)` (`x p = -2b + 4b p`, `b = 1/(d+2)`). -/
theorem ljwing_hcube_diss (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ljwing_Hcube hd cstar κ (-(2 * (1 / (d + 2)))) (4 * (1 / (d + 2))) 1 ljwing_obsDissC :=
  ljwing_hcube hd hcstar.1 hκ.1 (fun M m n ↦ ljwing_measurable_obsDissC M m n) (by positivity)
    one_pos (ljwing_sim_dissC d hd cstar hcstar κ hκ)


omit [NeZero d] in
/-- `ljwing_Q` for the increment is the integrand `ljwing_Zinc` integrated over `P ⊗ π`. -/
theorem ljwing_Q_inc (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    (M : ABKModel d) (m n : ℤ) (e : ℝ) :
    ljwing_Q hd hγ ljwing_obsInc π M m n e =
      ∫⁻ q, ljwing_Zinc hd hγ M m n e q ∂(M.P.toMeasure.prod π) :=
  lintegral_congr fun q ↦ (ljwing_Zinc_eq hd hγ M m n e q).symm

omit [NeZero d] in
theorem ljwing_Q_max (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    (M : ABKModel d) (m n : ℤ) (e : ℝ) :
    ljwing_Q hd hγ ljwing_obsMax π M m n e =
      ∫⁻ q, ljwing_Zmax hd hγ M m n e q ∂(M.P.toMeasure.prod π) :=
  lintegral_congr fun q ↦ (ljwing_Zmax_eq hd hγ M m n e q).symm

theorem ljwing_Q_diss (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (π : Measure (Vec d))
    (M : ABKModel d) (m n : ℤ) (e : ℝ) :
    ljwing_Q hd hγ ljwing_obsDissC π M m n e =
      ∫⁻ q, ljwing_Zdiss hd hγ M m n e q ∂(M.P.toMeasure.prod π) :=
  lintegral_congr fun q ↦ (ljwing_Zdiss_eq hd hγ M m n e (ljwing_G_ae M m) q).symm

/-- The integrands are Borel in `(ω, ξ)`, hence `AEMeasurable` for every `P ⊗ π`. -/
theorem ljwing_measurable_Zinc (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m n : ℤ) (e : ℝ) :
    Measurable (ljwing_Zinc hd hγ M m n e) := by
  rw [funext (ljwing_Zinc_eq hd hγ M m n e)]
  exact ljwing_measurable_Z M hM hc hd hγ m (ljwing_measurable_obsInc M m n) e

theorem ljwing_measurable_Zmax (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m n : ℤ) (e : ℝ) :
    Measurable (ljwing_Zmax hd hγ M m n e) := by
  rw [funext (ljwing_Zmax_eq hd hγ M m n e)]
  exact ljwing_measurable_Z M hM hc hd hγ m (ljwing_measurable_obsMax M m n) e

theorem ljwing_measurable_Zdiss (hd : 2 ≤ d) {γ cstar : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m n : ℤ) (e : ℝ) :
    Measurable (ljwing_Zdiss hd hγ M m n e) := by
  rw [funext (ljwing_Zdiss_eq hd hγ M m n e (ljwing_G_ae M m))]
  exact ljwing_measurable_Z M hM hc hd hγ m (ljwing_measurable_obsDissC M m n) e

end

end LagrangianIntermittency.PathWings
