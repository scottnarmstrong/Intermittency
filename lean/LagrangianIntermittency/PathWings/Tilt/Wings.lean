module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Similarity.WingsGradient.Wings

/-! # Theorem 3.11, Steps 2 and 3, for the path observables (`sections/04:105-113`)

`ljwing_wings` is `WingsGradient.liwa_wings` for tail probabilities `Q` that depend on the slope law
`π` and on the cutoff `γ`, with the tilt constant of `(e.sim.input)`, `K₀ = 4 C p²`. `hcube` is the
conclusion of Lemma 4.4 under `(e.sim.input)` with `δ = C/h`; the conclusions are both forms of
Theorem 3.11, in the shape of the statements. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency.WingsGradient
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

/-- Theorem 3.11(a) and (b) from the tilt bounds `hcube`. `Pπ` is the set of admissible slope laws. -/
theorem ljwing_wings {cstar κ v α y₀ p₀ : ℝ} {x I : ℝ → ℝ}
    {Q : ∀ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 32 → Measure (Vec d) → ABKModel d → ℤ → ℤ → ℝ → ℝ≥0∞}
    {Pπ : Measure (Vec d) → Prop}
    (hcube : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ R : ℝ, ∃ γhat C : ℝ, 0 < γhat ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γhat →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], Pπ π →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ m n : ℤ, n + 2 ≤ m →
      molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, p₀ ≤ p → 2 * p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H : ℝ := height M.nu γ cstar m n
        let δ : ℝ := C / blockLength κ γ
        0 < H →
        Q γ hγ π M m n (Real.exp (x p * H)) ≤
          ENNReal.ofReal (Real.exp (-(v / 2 - δ) * p ^ 2 * H + 4 * C * p * p)) ∧
        ∀ s : ℝ, 0 < s → 3 * s ≤ p →
          2 * δ * (p + 3 * s) ^ 2 * H + 2 * (4 * C * p * p) + Real.log 4 ≤ v / 2 * s ^ 2 * H →
          ENNReal.ofReal (Real.exp (-(v / 2 * p ^ 2 + 3 * v * p * s + 4 * v * s ^ 2 +
            δ * (p + 2 * s) ^ 2) * H - 4 * C * p * p - Real.log 2)) ≤
          Q γ hγ π M m n (Real.exp (x p * H)))
    (hv : 0 < v) (hp₀ : 0 < p₀) (hκ : 2 / 3 < κ) (hx : ∀ p, x p = α + v * p)
    (hI : ∀ p, I (x p) = v / 2 * p ^ 2) (hy₀ : x p₀ = y₀) :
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
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ Q γ hγ π (M N) (m N) (n N) (Real.exp (x p * H N))
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp
          (H N * (-I (x p) * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp
          (H N * (-I (x p) * (1 - CR / blockLength κ γ) + ε))))) ∧
    ∀ (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop →
      ∀ (π : Measure (Vec d)) [IsProbabilityMeasure π], Pπ π → ∀ y : ℝ, y₀ ≤ y →
        let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
        let Pr : ℕ → ℝ≥0∞ := fun N ↦ Q (γ N) (hγ N) π (M N) (m N) (n N) (Real.exp (y * H N))
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          ENNReal.ofReal (Real.exp (H N * (-I y - ε))) ≤ Pr N) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I y + ε)))) := by
  have h := liwa_wings (S := fun γ ↦ 0 < γ ∧ γ ≤ 1 / 32)
    (A := fun π : Measure (Vec d) ↦ IsProbabilityMeasure π ∧ Pπ π)
    (Q := fun γ hγ M m n π e ↦ Q γ hγ π M m n e) (w := fun p ↦ p * p) (cstar := cstar) (κ := κ)
    (x := x) (I := I) (y₀ := y₀) ?_ (fun _ h ↦ h.1) hv hp₀ hκ hx hI hy₀
  · obtain ⟨⟨cf, h0, h1, ha⟩, hb⟩ := h
    refine ⟨⟨cf, h0, h1, fun R ↦ ?_⟩, fun R γ hγ hγ0 M hM hrot m n hnm hρ hH π _ hπ ↦
      hb R γ hγ hγ0 M hM hrot m n hnm hρ hH π ⟨‹_›, hπ⟩⟩
    obtain ⟨γR, CR, hγR, hCR, ha⟩ := ha R
    exact ⟨min γR (1 / 32), CR, lt_min hγR (by norm_num), min_le_right _ _, hCR,
      fun γ hγ hγγ p hp hpc M hM hrot hP m n hnm hρ hH π _ hπ ↦ ha γ hγ
        (hγγ.trans (min_le_left _ _)) p hp hpc M hM hrot hP m n hnm hρ hH π ⟨‹_›, hπ⟩⟩
  · obtain ⟨c, hc, hc1, hcube⟩ := hcube
    refine ⟨c, hc, hc1, fun R ↦ ?_⟩
    obtain ⟨γhat, C, hγ, hC1, hcube⟩ := hcube R
    refine ⟨γhat, C, 4 * C, hγ, hC1, by linarith,
      fun γ hγ hγγ M hM hrot m n hnm hρ p hp hpc π ⟨_, hπ⟩ ↦ ?_⟩
    rw [show 4 * C * (p * p) = 4 * C * p * p by ring]
    exact hcube γ hγ hγγ π hπ M hM hrot m n hnm hρ p hp hpc

end

end LagrangianIntermittency.PathWings
