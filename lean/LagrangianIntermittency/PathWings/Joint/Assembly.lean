module

public import LagrangianIntermittency.PathWings.Tilt.Cube

/-! # Theorem 3.11 for the path observables (`sections/01-statements.tex:255-263`,
`sections/04:98-113`)

`ljwing_paths` is `ljwing_wings`, parts (a) and (b), for an observable with tilt bounds
`ljwing_Hcube` and Borel integrands `Z γ hγ M m n e`, `ljwing_Q = ∫⁻ Z`, with `x p = β + v p` and
rate `(x - β)²/(2v)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling IntermittentField
  MarkovProcess SpontaneousStochasticity Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

variable {d : ℕ}

/-- Assemble the fixed and joint wings for the specified slope laws. -/
theorem ljwing_paths_on (hd : 2 ≤ d) {cstar κ β v p₀ : ℝ}
    {Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞}
    {Pπ : Measure (Vec d) → Prop}
    (hcube : ljwing_HcubeOn hd cstar κ β v p₀ Obs Pπ) (hv : 0 < v) (hp₀ : 0 < p₀) (hκ : 2 / 3 < κ)
    {Z : ∀ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 32 → ABKModel d → ℤ → ℤ → ℝ → (ℤ → ShellField d) × Vec d → ℝ≥0∞}
    (hZ : ∀ γ hγ M, IsShellModel M γ cstar → ∀ m n e, Measurable (Z γ hγ M m n e))
    (hQ : ∀ γ hγ π M m n e, ljwing_Q hd hγ Obs π M m n e =
      ∫⁻ q, Z γ hγ M m n e q ∂(M.P.toMeasure.prod π)) :
    (∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR → ∀ p : ℝ, p₀ ≤ p →
      p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) →
      (∀ N, IsRotationInvariant (M N)) → (∀ N, (M N).P = (M 0).P) →
      ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], Pπ π →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
        let x : ℝ := β + v * p
        let I : ℝ := (x - β) ^ 2 / (2 * v)
        let F : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N ↦
          Z γ hγ (M N) (m N) (n N) (Real.exp (x * H N))
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, F N q ∂((M N).P.toMeasure.prod π)
        (∀ N, AEMeasurable (F N) ((M N).P.toMeasure.prod π)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp
          (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp
          (H N * (-I * (1 - CR / blockLength κ γ) + ε))))) ∧
    ∀ (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], Pπ π →
      ∀ y : ℝ, β + v * p₀ ≤ y →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
        let I : ℝ := (y - β) ^ 2 / (2 * v)
        let F : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N ↦
          Z (γ N) (hγ N) (M N) (m N) (n N) (Real.exp (y * H N))
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, F N q ∂((M N).P.toMeasure.prod π)
        (∀ N, AEMeasurable (F N) ((M N).P.toMeasure.prod π)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) := by
  obtain ⟨⟨cf, hc0, hc1, ha⟩, hb⟩ := ljwing_wings (d := d) (cstar := cstar) (κ := κ) (v := v)
    (α := β) (p₀ := p₀) (y₀ := β + v * p₀) (x := fun p ↦ β + v * p)
    (I := fun y ↦ (y - β) ^ 2 / (2 * v))
    (Q := fun γ hγ π M m n e ↦ ljwing_Q hd hγ Obs π M m n e) (Pπ := Pπ)
    hcube hv hp₀ hκ (fun _ ↦ rfl) (fun p ↦ by field_simp; ring) rfl
  refine ⟨⟨cf, hc0, hc1, fun R ↦ ?_⟩,
    fun R γ hγ hγ0 M hM hrot m n hnm hρ hH π _ hπ y hy ↦ ?_⟩
  · obtain ⟨γR, CR, hγR, hγR1, hCR, ha⟩ := ha R
    refine ⟨γR, CR, hγR, hγR1, hCR,
      fun γ hγ hγγ p hp hpc M hM hrot hP m n hnm hρ hH π _ hπ ↦ ?_⟩
    have h := ha γ hγ hγγ p hp hpc M hM hrot hP m n hnm hρ hH π hπ
    simp only [hQ] at h
    exact ⟨fun N ↦ (hZ _ _ _ (hM N) _ _ _).aemeasurable, h⟩
  · have h := hb R γ hγ hγ0 M hM hrot m n hnm hρ hH π hπ y hy
    simp only [hQ] at h
    exact ⟨fun N ↦ (hZ _ _ _ (hM N) _ _ _).aemeasurable, h⟩

/-- The wings at fixed `γ` (a) and the joint limit along models with `γ → 0` (b), for the events
`Z ≥ e^{(β + vp) H}`, resp. `Z ≥ e^{yH}`. -/
theorem ljwing_paths (hd : 2 ≤ d) {cstar κ β v p₀ : ℝ}
    {Obs : ABKModel d → ℤ → ℤ → ((ℤ → ShellField d) × Vec d) × ContinuousPath (Vec d) → ℝ≥0∞}
    (hcube : ljwing_Hcube hd cstar κ β v p₀ Obs) (hv : 0 < v) (hp₀ : 0 < p₀) (hκ : 2 / 3 < κ)
    {Z : ∀ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 32 → ABKModel d → ℤ → ℤ → ℝ → (ℤ → ShellField d) × Vec d → ℝ≥0∞}
    (hZ : ∀ γ hγ M, IsShellModel M γ cstar → ∀ m n e, Measurable (Z γ hγ M m n e))
    (hQ : ∀ γ hγ π M m n e, ljwing_Q hd hγ Obs π M m n e =
      ∫⁻ q, Z γ hγ M m n e q ∂(M.P.toMeasure.prod π)) :
    (∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR → ∀ p : ℝ, p₀ ≤ p →
      p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) →
      (∀ N, IsRotationInvariant (M N)) → (∀ N, (M N).P = (M 0).P) →
      ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
        let x : ℝ := β + v * p
        let I : ℝ := (x - β) ^ 2 / (2 * v)
        let F : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N ↦
          Z γ hγ (M N) (m N) (n N) (Real.exp (x * H N))
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, F N q ∂((M N).P.toMeasure.prod π)
        (∀ N, AEMeasurable (F N) ((M N).P.toMeasure.prod π)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp
          (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp
          (H N * (-I * (1 - CR / blockLength κ γ) + ε))))) ∧
    ∀ (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], ljwing_IsSlopeLaw d π →
      ∀ y : ℝ, β + v * p₀ ≤ y →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
        let I : ℝ := (y - β) ^ 2 / (2 * v)
        let F : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N ↦
          Z (γ N) (hγ N) (M N) (m N) (n N) (Real.exp (y * H N))
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, F N q ∂((M N).P.toMeasure.prod π)
        (∀ N, AEMeasurable (F N) ((M N).P.toMeasure.prod π)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) :=
  ljwing_paths_on hd hcube hv hp₀ hκ hZ hQ

end LagrangianIntermittency.PathWings
