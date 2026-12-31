module

public import LagrangianIntermittency.InviscidRes.HolderEvent.Subsequence
public import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.Dirmean.LocalPairing
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The Hölder event of SS10:508 (*Lagrangian intermittency*)

For the constants `kC C1 Creg gamma0` of SS `cutoff_regularity` and `α = 1 - Creg √γ`: almost surely,
for every grid cube `y = 3^{m-2} n`, the depths `X_m(y, α; 2^{-i})` stay `≤ N` along a subsequence
`φ` (their tail `P{N ≤ X} ≤ Creg e^{-(1-α)²(N - Creg)/(Creg γ)}` is uniform in `i` and tends to `0`),
and the conclusion of `cutoff_regularity` at `(m, y, 2^{-φ k})` holds at the sample: the case `L = none`,
`sign = true`, `V = Q' = y + □_{m-1}`, with the coefficient `ν I + anchoredStream`. -/

public section

open MeasureTheory Filter Homogenization Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open SpontaneousStochasticity SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.CutoffRegularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato

namespace LagrangianIntermittency

/-- The viscosity `2^{-i}`. -/
@[expose] noncomputable def lreventNu (i : ℕ) : {v : ℝ // 0 < v} := ⟨(2 : ℝ) ^ (-(i : ℤ)), zpow_pos (by norm_num) _⟩

/-- The tail bound of `cutoff_regularity` tends to `0` as `N → ∞`. -/
private theorem lrevent_tail_tendsto {Creg γ α : ℝ} (hC : 0 < Creg) (hγ : 0 < γ) (hα : α < 1) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (Creg * Real.exp
      (-((1 - α) ^ 2 * ((N : ℝ) - Creg)) / (Creg * γ)))) atTop (nhds 0) := by
  have hc : 0 < (1 - α) ^ 2 / (Creg * γ) := by have := sub_pos.2 hα; positivity
  have h1 : Tendsto (fun N : ℕ => -((1 - α) ^ 2 / (Creg * γ)) * (N : ℝ) +
      (1 - α) ^ 2 / (Creg * γ) * Creg) atTop atBot :=
    tendsto_atBot_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul Creg
  rw [mul_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h3
  refine h3.congr fun N => ?_
  simp only [Function.comp_apply]
  congr 3
  field_simp
  ring

/-- SS10:508: with the constants of `cutoff_regularity` and `α = 1 - Creg √γ`, almost surely, for every
grid cube `y = 3^{m-2} n` there are `N` and a strictly increasing `φ` such that for every `k`,
`X_m(y, α; 2^{-φ k}) ≤ N`, the sample lies in the event `E` of `cutoff_regularity`, and its Hölder
and energy conclusions hold at `(m, y, 2^{-φ k})` for `L = none`, `sign = true`, `V = y + □_{m-1}`
(coefficient `ν I + anchoredStream`). -/
theorem lrevent_ae (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧ 0 < gamma0 ∧
      gamma0 ≤ 1 / 32 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P) (_ : gamma ≤ gamma0)
        (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
        ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d gamma, ∀ (m : ℤ) (n : Fin d → ℤ),
          let y : Vec d := fun i => (3 : ℝ) ^ (m - 2) * (n i : ℝ)
          ∃ (N : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ,
            let alpha := 1 - Creg * Real.sqrt gamma
            let nu := lreventNu (φ k)
            let X := literalCutoffDepth hP nu C1 alpha kC m
            let Q := openCube y ((3 : ℝ) ^ m)
            let Q' := openCube y ((3 : ℝ) ^ (m - 1))
            let s := (effectiveDiffusivity P hP m nu : ℝ)
            X y j ≤ N ∧ j ∈ literalCutoffDepthEvent hP nu C1 alpha m y ∧
              ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ⊤ → ∀ u : H1Function Q,
                IsDivFormWeakSolutionOn
                  (fun x => (nu : ℝ) • (1 : Mat d) + anchoredStream hg ⟨j, hj⟩ x) Q u g →
                (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict Q'] u.toFun ∧ ContinuousOn v Q' ∧
                  ∀ x ∈ Q', ∀ z ∈ Q',
                    (3 : ℝ) ^ (alpha * (m : ℝ)) * |v x - v z| ≤
                      Creg * (3 : ℝ) ^ ((1 - alpha) * (X y j : ℝ) / 2) *
                        holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ alpha) ∧
                ∀ x ∈ Q', ∀ n : ℤ, n ≤ m - (X y j : ℤ) →
                  let f := fun w => Real.sqrt (vecNormSq (u.grad w))
                  Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
                    Creg * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                      (Real.sqrt nu * normalizedL2On Q f +
                        (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
                          (holdercutDataSeminorm Q g).toReal) := by
  obtain ⟨kC, C1, Creg, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, hmain⟩ :=
    cutoff_regularity d cstar hcs
  refine ⟨kC, C1, Creg, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, ?_⟩
  intro gamma P hP hgamma hg
  have hC0 : 0 < Creg := zero_lt_one.trans_le hCreg
  have hβ : 0 < Creg * Real.sqrt gamma := mul_pos hC0 (Real.sqrt_pos.2 hg.1)
  have hα0 : 0 < 1 - Creg * Real.sqrt gamma := by
    have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgamma) hC0.le
    linarith
  have key := fun (m : ℤ) (y : Vec d) (i : ℕ) =>
    hmain hP hgamma m y (lreventNu i) (1 - Creg * Real.sqrt gamma) hα0 le_rfl
  have hsub := ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : Fin d → ℤ =>
    lrevent_subseq_ae (μ := P.toMeasure)
      (fun i => literalCutoffDepth hP (lreventNu i) C1 (1 - Creg * Real.sqrt gamma) kC m
        (fun i => (3 : ℝ) ^ (m - 2) * (n i : ℝ)))
      _ (lrevent_tail_tendsto hC0 hg.1 (by linarith)) fun i N => (key m _ i).2.2.2.2.1 N
  have hall := ae_all_iff.2 fun m : ℤ => ae_all_iff.2 fun n : Fin d → ℤ => ae_all_iff.2 fun i : ℕ =>
    (key m (fun i => (3 : ℝ) ^ (m - 2) * (n i : ℝ)) i).2.2.2.2.2
  filter_upwards [hsub, hall] with j hs ha
  obtain ⟨hj, _⟩ := (ha 0 0 0).2
  refine ⟨hj, fun m n => ?_⟩
  obtain ⟨N, φ, hφ, hN⟩ := hs m n
  refine ⟨N, φ, hφ, fun k => ⟨hN k, (ha m n (φ k)).1, ?_⟩⟩
  obtain ⟨_, H⟩ := (ha m n (φ k)).2
  intro g hgd u hu
  have hQ := Dirmean.dirichlet_openCube_mono (fun i => (3 : ℝ) ^ (m - 2) * (n i : ℝ))
    (by omega : m - 1 ≤ m)
  obtain ⟨⟨v, hv1, hv2, -, hv4⟩, hen⟩ := H true none (by simp) g hgd u (by simpa using hu) _
    (Or.inl rfl)
  refine ⟨⟨v, ?_, hv2, hv4⟩, fun x hx n hn => hen x ⟨hx, hQ hx⟩ n hn⟩
  rwa [inter_eq_left.2 hQ] at hv1

end LagrangianIntermittency
