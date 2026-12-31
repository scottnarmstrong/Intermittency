module

public import SpontaneousStochasticity.Interfaces.Tight
public import SpontaneousStochasticity.Threshold.Smallness
import SpontaneousStochasticity.Tight.DiscountedExit
import SpontaneousStochasticity.Tight.ExitScale
import SpontaneousStochasticity.Threshold.Transfer
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Signed fixed-viscosity exit transforms and threshold failure -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.Section5.Support
open Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Tight Threshold
open scoped ENNReal NNReal

/-- At each positive viscosity the same threshold works for both signs.
On the measurable full event, a threshold below (u_0 3^{m-n}) gives the
one-viscosity bound. The threshold failures have the sharper annealed rate. -/
theorem tight_one_viscosity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (c₁ u₀ : ℝ) (g₀ : {r : ℝ // 0 < r ∧ r ≤ (1 : ℝ) / 32}),
      0 < c₁ ∧ 0 < u₀ ∧
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g₀.1),
        ∃ c₂ : ℝ, 0 < c₂ ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
            ∃ (D : {v : ℝ // 0 < v} → ℤ → Vec d → Set (ShellSequence d))
              (S : {v : ℝ // 0 < v} → ℤ → Vec d → ShellSequence d → ℝ≥0∞),
            ∀ (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d),
              MeasurableSet (D nu m z) ∧ P.toMeasure (D nu m z) = 1 ∧
              Measurable (S nu m z) ∧
              ∀ n : ℤ, (d : ℤ) + 3 ≤ m - n →
                let L : ℝ := (3 : ℝ) ^ (m - n)
                let Q := openCube z ((3 : ℝ) ^ m)
                P.toMeasure {j | ENNReal.ofReal (u₀ * L) < S nu m z j} ≤
                  ENNReal.ofReal (Real.exp (-(c₁ * exitThresholdRate gamma * L))) ∧
                (nu.1 ≤ (3 : ℝ) ^ (gamma * n) →
                  ∀ j ∈ D nu m z, S nu m z j ≤ ENNReal.ofReal (u₀ * L) →
                    ∃ hj : j ∈ OmegaReg d gamma,
                    ∀ (negative : Bool) (x : Vec d), x ∈ openCube z ((3 : ℝ) ^ (m - 1)) →
                      let sample := if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩
                      (∫ w, if ContinuousPath.exitTime Q w = ⊤ then 0 else
                        Real.exp (-tightnessDiscount gamma n * (ContinuousPath.exitTime Q w).toReal)
                        ∂(Viscous.livePathLawFor hd ⟨hg.1, hg.2.trans g₀.2.2⟩ sample nu x).toMeasure) ≤
                          Real.exp (-c₂ * L)) := by
  classical
  obtain ⟨c, _, u₀, delta, g₀, hc, _, hu₀, _, hg₀, htransfer⟩ :=
    viscous_exit_threshold d hd cstar hcstar
  let c₁ := c * u₀
  have hc₁ : 0 < c₁ := mul_pos hc hu₀
  refine ⟨c₁, u₀, ⟨g₀, hg₀⟩, hc₁, hu₀, ?_⟩
  intro gamma hg
  have hg1 : gamma < 1 := (hg.2.trans hg₀.2).trans_lt (by norm_num)
  obtain ⟨b, hb, hscale⟩ := tight_fixed_viscosity_choice hcstar hg.1 hg1 hu₀
  obtain ⟨c₂, hc₂, hsplit⟩ := tight_discounted_exit_rate hb.1 hc₁
  refine ⟨c₂, hc₂, ?_⟩
  intro P hP
  choose Y hYm hYcov hY using htransfer gamma hg P hP
  let S (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (j : ShellSequence d) :=
    exitThreshold delta gamma (Y nu m z j)
  let G (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) := {j : ShellSequence d |
    ∃ hj : j ∈ OmegaReg d gamma,
    ∀ (negative : Bool) (t : ℝ≥0), 0 < t →
      S nu m z j ≤ ENNReal.ofReal (displacementMinScale nu.1 cstar gamma (t : ℝ) m) →
      ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
        let sample := if negative then Gauge.negateOmegaReg ⟨j, hj⟩ else ⟨j, hj⟩
        (Viscous.livePathLawFor hd ⟨hg.1, hg.2.trans hg₀.2⟩ sample nu x).toMeasure
          {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (-c * displacementMinScale nu.1 cstar gamma (t : ℝ) m))}
  have hG (nu m z) : G nu m z ∈ ae P.toMeasure := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hY nu m z
    filter_upwards [h] with j hj
    obtain ⟨hj, _, h⟩ := hj
    refine ⟨hj, fun negative t ht hS x hx => ?_⟩
    exact h negative _ (Viscous.livePathLawFor_isViscousPathFamily ..) t ht hS x hx
  let D (nu m z) := (toMeasurable P.toMeasure (G nu m z)ᶜ)ᶜ
  refine ⟨D, S, ?_⟩
  intro nu m z
  have hD : MeasurableSet (D nu m z) := (measurableSet_toMeasurable ..).compl
  have hD₁ : P.toMeasure (D nu m z) = 1 :=
    (prob_compl_eq_zero_iff hD).mp (by
      rw [show (D nu m z)ᶜ = toMeasurable P.toMeasure (G nu m z)ᶜ by
        simp only [D, compl_compl], measure_toMeasurable]
      exact mem_ae_iff.mp (hG nu m z))
  have hDG : D nu m z ⊆ G nu m z := by
    simpa only [D, compl_compl] using compl_subset_compl.mpr
      (subset_toMeasurable P.toMeasure (G nu m z)ᶜ)
  obtain ⟨hSm, _, htail, _, _, _, _⟩ := hY nu m z
  refine ⟨hD, hD₁, hSm, ?_⟩
  intro n hmn L Q
  have hL : 1 ≤ L := one_le_zpow₀ (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · rw [show c₁ * exitThresholdRate gamma * L = c * exitThresholdRate gamma * (u₀ * L) by
      dsimp only [c₁]
      ring]
    exact htail (u₀ * L) (le_mul_of_one_le_right hu₀.le hL)
  · intro hnucap j hj hjS
    obtain ⟨hjreg, hexit⟩ := hDG hj
    refine ⟨hjreg, ?_⟩
    intro negative x hx sample
    let lam := tightnessDiscount gamma n
    have hlam : 0 < lam := by dsimp [lam, tightnessDiscount]; positivity
    have ht₀ := div_pos (mul_pos hb.1 (zero_lt_one.trans_le hL)) hlam
    let t : ℝ≥0 := ⟨b * L / lam, ht₀.le⟩
    have ht : 0 < t := ht₀
    have hsc : u₀ * L ≤ displacementMinScale nu.1 cstar gamma (t : ℝ) m :=
      hscale m n nu.1 nu.2 hnucap
    have hprob := hexit negative t ht (hjS.trans (ENNReal.ofReal_le_ofReal hsc)) x hx
    have hprob' : (Viscous.livePathLawFor hd ⟨hg.1, hg.2.trans hg₀.2⟩ sample nu x).toMeasure
        {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ≤
          ENNReal.ofReal (Real.exp (-c₁ * L)) := hprob.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        rw [show -c₁ * L = -c * (u₀ * L) by dsimp only [c₁]; ring]
        exact mul_le_mul_of_nonpos_left hsc (neg_nonpos.mpr hc.le))))
    have hopen : IsOpen Q := by
      change IsOpen (openCube z _)
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall z (by positivity)]
      exact Metric.isOpen_ball
    have hbound := tight_discounted_exit_split _ Q hopen hlam.le t _ hprob' (Real.exp_pos _).le
    have htime : -lam * (t : ℝ) = -b * L := by
      change -lam * (b * L / lam) = -b * L
      field_simp
    rw [htime] at hbound
    exact hbound.trans (hsplit L hL)

end SpontaneousStochasticity.Tight
