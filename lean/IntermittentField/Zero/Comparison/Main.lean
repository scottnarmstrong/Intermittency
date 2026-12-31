module

public import IntermittentField.Zero.Comparison.Limit
public import IntermittentField.Zero.Comparison.Height
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Inviscid.Limit.Dict

/-! # The comparison sequence of viscosities (09:4)

For fixed laws, finitely many cells of `□_m` and `ε > 0` there is a viscosity `ν > 0` with
`ϱ_{n♭+2}(ν) ≤ ε`, `0 ≤ H⁰_m(l) − H^ν_m(l) ≤ ε/2` for `n♭ ≤ l ≤ m − 2` and `E δ(ν)^q ≤ ε`; and,
for a sequence of laws, a sequence `ν_N` with `ϱ ≤ 1/N`, heights within `1/(2N)` and
`‖δ(ν_N)‖_{L^q} ≤ 1/N` for `q ≤ N`. Changing the viscosity does not change the hypotheses
`IsShellModel`, `IsRotationInvariant`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace IntermittentField

variable {d : ℕ}

/-- The comparison model at viscosity `ν` is a shell model iff the original is (the shell model
assumptions do not involve the viscosity). -/
theorem zcomp_isShellModel (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (γ cstar : ℝ) :
    IsShellModel { M with nu := ν, nu_pos := hν } γ cstar ↔ IsShellModel M γ cstar := Iff.rfl

/-- The comparison model has the same law, hence is rotation invariant iff the original is. -/
theorem zcomp_isRotationInvariant (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) :
    IsRotationInvariant { M with nu := ν, nu_pos := hν } ↔ IsRotationInvariant M := Iff.rfl

/-- **The comparison viscosity** (09:4). For `γ ≤ γ_A`, a shell model `M`, an energy measure `μ` of
`M` at the outer scale `m`, finitely many cells of `□_m`, scales `n♭`, `q ≥ 1` and `ε > 0` there is
`ν > 0` with `ϱ_{n♭+2}(ν) ≤ ε`, `0 ≤ H⁰_m(l) − H^ν_m(l) ≤ ε / 2` for `n♭ ≤ l ≤ m − 2`, and
`E δ(ν)^q ≤ ε`. -/
theorem zcomp_exists_viscosity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
      ∀ S : Finset (ℤ × (Fin d → ℤ)), (∀ s ∈ S, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 m) →
      ∀ (nb : ℤ) (q : ℝ), 1 ≤ q → ∀ ε : ℝ, 0 < ε →
        ∃ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar (nb + 2) ≤ ε ∧
          (∀ l : ℤ, nb ≤ l → l ≤ m - 2 →
            0 ≤ height 0 γ cstar m l - height ν.1 γ cstar m l ∧
              height 0 γ cstar m l - height ν.1 γ cstar m l ≤ ε / 2) ∧
          ∫⁻ ω, ENNReal.ofReal (zcomp_delta M m μ S ν ω ^ q) ∂M.P.toMeasure ≤
            ENNReal.ofReal ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, hγ₀, H⟩ := zcomp_tendsto_delta d hd cstar hcstar
  refine ⟨min γ₀ (1 / 4), lt_min hγ₀ (by norm_num), fun γ hγ hle M hM hrot m μ hμ S hS nb q hq ε hε ↦ ?_⟩
  have hγ4 : γ ≤ 1 / 4 := hle.trans (min_le_right _ _)
  have hlim := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot m μ hμ S hS q hq
  have hϱ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ molecularRatio ν.1 γ cstar (nb + 2))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h0 : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
    have hc : Continuous fun x : ℝ ↦ molecularRatio x γ cstar (nb + 2) := by
      unfold molecularRatio; fun_prop
    have h := (hc.tendsto 0).comp h0
    rwa [show molecularRatio 0 γ cstar (nb + 2) = 0 by simp [molecularRatio]] at h
  have := ivlim_neBot
  obtain ⟨ν, h1, h2⟩ := ((hϱ.eventually (Iic_mem_nhds hε)).and
    (hlim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε)))).exists
  refine ⟨ν, h1, fun l hl hlm ↦ ?_, h2⟩
  have := zcomp_height_close hcstar ⟨hγ, hγ4⟩ ν.2.le hl hlm
  exact ⟨this.1, this.2.trans (by linarith [h1])⟩

/-- A moment bound gives a norm bound: `E f^p ≤ c^p` implies `‖f‖_{L^p} ≤ c` for `f ≥ 0`, `p > 0`. -/
private theorem eLpNorm_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hm : AEMeasurable f P) (hf : ∀ ω, 0 ≤ f ω) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P ≤ ENNReal.ofReal (c ^ p)) :
    eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal c := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have : ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P = ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [Real.enorm_eq_ofReal (hf ω), ENNReal.ofReal_rpow_of_nonneg (hf ω) hp.le]
  rw [this]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg hc hp.le, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

/-- **The comparison sequence** (09:4). For `γ_N ≤ γ_A` and laws `M_N` with energy measures `μ_N` at
the outer scales `m_N` and cells `S_N` of `□_{m_N}`, there are viscosities `ν_N > 0` such that, for
`N ≥ 1` with `γ_N ≤ γ_A`: `ϱ_{n♭_N+2}(ν_N) ≤ 1/N`, `0 ≤ H⁰_{m_N}(l) − H^{ν_N}_{m_N}(l) ≤ 1/(2N)` for
`n♭_N ≤ l ≤ m_N − 2`, and `‖δ(ν_N)‖_{L^q(ℙ)} ≤ 1/N` for `1 ≤ q ≤ N`. -/
theorem zcomp_sequence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧
      ∀ (γ : ℕ → ℝ) (M : ℕ → ABKModel d) (m nb : ℕ → ℤ)
        (μ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (S : ℕ → Finset (ℤ × (Fin d → ℤ))), (∀ N, 0 < γ N) →
        (∀ N, γ N ≤ γA → IsShellModel (M N) (γ N) cstar ∧ IsRotationInvariant (M N) ∧
          IsEnergyMeasure (M N) (m N) (μ N) ∧
          ∀ s ∈ S N, cube (latticePt s.1 s.2) s.1 ⊆ cube 0 (m N)) →
        ∃ ν : ℕ → {v : ℝ // 0 < v}, ∀ N : ℕ, 1 ≤ N → γ N ≤ γA →
          molecularRatio (ν N).1 (γ N) cstar (nb N + 2) ≤ 1 / N ∧
          (∀ l : ℤ, nb N ≤ l → l ≤ m N - 2 →
            0 ≤ height 0 (γ N) cstar (m N) l - height (ν N).1 (γ N) cstar (m N) l ∧
              height 0 (γ N) cstar (m N) l - height (ν N).1 (γ N) cstar (m N) l ≤ 1 / (2 * N)) ∧
          ∀ q : ℝ, 1 ≤ q → q ≤ N →
            eLpNorm (zcomp_delta (M N) (m N) (μ N) (S N) (ν N)) (ENNReal.ofReal q)
              (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := zcomp_exists_viscosity d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := zcomp_aemeasurable_delta_all d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ M m nb μ S hγ hM ↦ ?_⟩
  have key : ∀ N : ℕ, ∃ ν : {v : ℝ // 0 < v}, 1 ≤ N → γ N ≤ min γ₁ γ₂ →
      molecularRatio ν.1 (γ N) cstar (nb N + 2) ≤ 1 / N ∧
      (∀ l : ℤ, nb N ≤ l → l ≤ m N - 2 →
        0 ≤ height 0 (γ N) cstar (m N) l - height ν.1 (γ N) cstar (m N) l ∧
          height 0 (γ N) cstar (m N) l - height ν.1 (γ N) cstar (m N) l ≤ 1 / (2 * N)) ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ N →
        eLpNorm (zcomp_delta (M N) (m N) (μ N) (S N) ν) (ENNReal.ofReal q)
          (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := by
    intro N
    by_cases hN : 1 ≤ N ∧ γ N ≤ min γ₁ γ₂
    · obtain ⟨hN1, hle⟩ := hN
      obtain ⟨hshell, hrot, hmeas, hS⟩ := hM N hle
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hε : 0 < (1 / (N : ℝ)) ^ (N : ℝ) := by positivity
      obtain ⟨ν, h1, h2, h3⟩ := H₁ (γ N) (hγ N) (hle.trans (min_le_left _ _)) (M N) hshell hrot
        (m N) (μ N) hmeas (S N) hS (nb N) N hNr _ hε
      have hpow : (1 / (N : ℝ)) ^ (N : ℝ) ≤ 1 / N := by
        rw [Real.rpow_natCast]
        exact pow_le_of_le_one (by positivity)
          (by rw [div_le_one (by linarith)]; exact hNr) (by omega)
      have hnorm : eLpNorm (zcomp_delta (M N) (m N) (μ N) (S N) ν) (ENNReal.ofReal N)
          (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) :=
        eLpNorm_le_of_lintegral_le (H₂ (γ N) (hγ N) (hle.trans (min_le_right _ _)) (M N) hshell hrot
          (m N) (μ N) hmeas (S N) hS ν) (zcomp_delta_nonneg _ _ _ _ _) (by linarith) (by positivity) h3
      refine ⟨ν, fun _ _ ↦ ⟨h1.trans hpow, fun l hl hlm ↦ ?_, fun q hq hqN ↦ ?_⟩⟩
      · obtain ⟨a, b⟩ := h2 l hl hlm
        exact ⟨a, b.trans (by rw [show 1 / (2 * (N : ℝ)) = (1 / N) / 2 by field_simp]; linarith)⟩
      · exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqN)).trans hnorm
    · exact ⟨⟨1, one_pos⟩, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hN⟩
  choose ν hν using key
  exact ⟨ν, hν⟩

end IntermittentField
