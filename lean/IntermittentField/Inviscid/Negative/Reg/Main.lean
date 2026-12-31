module

public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Frozen.inviscidSolution_eq
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Inviscid.Negative.Reg.Fatou
import IntermittentField.Inviscid.Negative.Reg.Limit

/-!
# Step 3 of the proof of Theorem 3.1(c): `u⁰_0[ξ] ∈ H^r(□_0)` for `r < 1 - γ/2`

`sections/07-inviscid.tex:173-182`. Almost surely, for every `ξ` and every `r < 1 - γ/2`, an `H^r(ℝ^d)`
function (SS's Bessel carrier `HasSobolevNormLE`) agrees on `□_0` with `u⁰_0[ξ]`. This is the `m = 0` instance
of the first clause of `inviscidSolution_sobolev` (`01-statements.tex:186-189`): all `m` follow from
`inviscidSolution_scaling`.

Proof. `K_{a,ν}^{1/2} R_ν` has bounded `liminf` along `ν_k = 1/(k+1)` (Fatou, `ivreg_ae_subsequence`),
and `ivreg_pathwise` turns a bounded subsequence into `H^{1-s}` membership of the limit for the basis
slopes `ξ = e_j`, `s = s_k ↓ γ/2` along a countable family; `r` is reduced to that family by
monotonicity in the order, `ξ` by linearity (`ivlim_exists_of_basis`). The `H^{-s}` bounds are
internal: they do not formalize the `H^{-s}` items of Theorem 3.1(c).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- **`u⁰_0[ξ] ∈ H^r(□_0)` for all `r < 1 - γ/2`** (07:181-182), almost surely, for all `ξ`: the first
clause of `inviscidSolution_sobolev` at `m = 0`. -/
theorem ivneg_mem_Hr (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
        SpontaneousStochasticity.HasSobolevNormLE r f C ∧
        f =ᵐ[volume.restrict (cube 0 0)] inviscidSolution 0 ξ ω := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hF⟩ := ivreg_ae_subsequence d hd cstar hcstar.1
  obtain ⟨γ₂, h₂, hU⟩ := ivlim_ae_existsUnique d hd cstar hcstar.1
  refine ⟨min (min γ₁ γ₂) 1, lt_min (lt_min h₁ h₂) one_pos, fun γ hγ hle M hM hrot ↦ ?_⟩
  have hγ1 : γ ≤ 1 := hle.trans (min_le_right _ _)
  have hγ₁ : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₂ : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  let ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  -- the order `1 - s k` and the exponent `a k`
  let s : ℕ → ℝ := fun k ↦ γ / 2 + (1 - γ / 2) / ((k : ℝ) + 2)
  have hs0 k : γ / 2 < s k := by
    have : 0 < (1 - γ / 2) / ((k : ℝ) + 2) := by apply div_pos <;> [linarith; positivity]
    simp only [s]; linarith
  have hs1 k : s k < 1 := by
    have : (1 - γ / 2) / ((k : ℝ) + 2) ≤ (1 - γ / 2) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    simp only [s]; linarith
  have key (k : ℕ) (j : Fin d) : ∀ᵐ ω ∂M.P.toMeasure, ∃ (f : Vec d → ℝ) (C : ℝ),
      SpontaneousStochasticity.HasSobolevNormLE (1 - s k) f C ∧
      f =ᵐ[volume.restrict (cube 0 0)] inviscidSolution 0 (Pi.single j 1) ω := by
    filter_upwards [hF γ hγ hγ₁ (γ / 2 + s k) (by linarith [hs0 k]) M hM hrot ν,
      hU γ hγ hγ₂ M hM hrot] with ω ⟨φ, c, hφ, hc⟩ hω
    obtain ⟨u, hu, -⟩ := hω 0 (Pi.single j 1)
    rw [inviscidSolution_eq hu]
    exact ivreg_pathwise (by linarith [hs0 k]) (hs1 k) (by linarith [hs0 k]) M ω _ hu (ν ∘ φ)
      ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop) c (fun k ↦ (hc k).1)
      fun k ↦ (hc k).2
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 (key k), hU γ hγ hγ₂ M hM hrot] with ω hω hωU ξ
  have h0 (r : ℝ) : SpontaneousStochasticity.HasSobolevNormLE r (0 : Vec d → ℝ) 0 := by
    refine ⟨0, 0, (Lp.coeFn_zero ℂ 2 _).mono fun x hx ↦ by simp, ?_, by simp⟩
    change TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin d)) ℂ r
      (Lp.toTemperedDistributionCLM ℂ volume 2 0) = Lp.toTemperedDistributionCLM ℂ volume 2 0
    rw [map_zero, map_zero]
  obtain ⟨u, hu, hQ⟩ := ivlim_exists_of_basis (m := 0) (ω := ω)
    (Q := fun u ↦ ∀ r : ℝ, r < 1 - γ / 2 → ∃ (f : Vec d → ℝ) (C : ℝ),
      SpontaneousStochasticity.HasSobolevNormLE r f C ∧ f =ᵐ[volume.restrict (cube 0 0)] u)
    (fun r _ ↦ ⟨0, 0, h0 r, Filter.EventuallyEq.refl _ _⟩)
    (fun c c' u v hu hv r hr ↦ by
      obtain ⟨f₁, C₁, h₁, e₁⟩ := hu r hr
      obtain ⟨f₂, C₂, h₂, e₂⟩ := hv r hr
      exact ⟨_, _, ivreg_hasSobolevNormLE_lin c c' h₁ h₂, by
        filter_upwards [e₁, e₂] with x a b
        simp only [a, b]⟩)
    (fun j ↦ by
      obtain ⟨u, hu, -⟩ := hωU 0 (Pi.single j 1)
      refine ⟨u, hu, fun r hr ↦ ?_⟩
      have hδ : 0 < 1 - γ / 2 - r := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt ((1 - γ / 2) / (1 - γ / 2 - r))
      have hrk : r ≤ 1 - s k := by
        have : (1 - γ / 2) / ((k : ℝ) + 2) ≤ 1 - γ / 2 - r := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hδ] at hk
          nlinarith
        simp only [s]; linarith
      obtain ⟨f, C, hf, hae⟩ := hω k j
      obtain ⟨C', hC'⟩ := ivreg_hasSobolevNormLE_mono hrk hf
      exact ⟨f, C', hC', by rwa [inviscidSolution_eq hu] at hae⟩) ξ
  rw [inviscidSolution_eq hu]
  exact hQ

end IntermittentField
