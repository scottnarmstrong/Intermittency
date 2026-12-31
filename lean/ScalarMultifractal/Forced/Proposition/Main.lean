module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Exponents.Conventions.Real
import QuenchedIntermittency.Frozen.inviscidExponents_wellDefined
import ScalarMultifractal.Forced.Dimensions.Main
import ScalarMultifractal.Forced.Joint.Objects
import ScalarMultifractal.Forced.Spectrum.Main

/-!
# The dissipation measure of the forced scalar (Proposition 13.6)

Source: `sections/14-forced.tex:177-187`. `forcedScalar_measure` is the proposition with its three parts;
`forcedScalar_dimensions` is part (c) with the constants of Theorem 3.1. The dissipation measure `μ_θ` is any family of
almost surely finite measures with `∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in probability as `ν ↓ 0` for every `χ ∈ C_c^∞`; here
`(θ^ν, ∇θ^ν) = g ν` are the viscous resolvents of `f` for the reversed shells. By `forcedScalar_objects` such a family
exists and is almost surely unique.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

/-- **Proposition 13.6(c)** (`sections/14-forced.tex:185`). `C` is the constant of Theorem 3.1 (`dim_lower`), `μ_q` are the
dissipation exponents and `m = μ'_+(1)`. For `ε ∈ (0, 1/4)`, `γ ≤ γ₁(ε)` and `f ≠ 0`, almost surely `μ_θ` is singular and the
four Hausdorff and packing dimensions of `μ_θ`, and of `μ_θ|_O` for all open `O` with `μ_θ(O) > 0` at once, lie in
`[d - 2γ/(d+2) - 2Cγh^{-1/2}, d - (2γ/(d+2))(1 - ε)]`. -/
theorem forcedScalar_dimensions (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    let dimsIn : (ρ : Measure (Vec d)) → [IsFiniteMeasure ρ] → ρ ≠ 0 → ℝ → ℝ → Prop :=
      fun ρ _ hρ a b ↦ ∀ D ∈ ({lowerDimH ρ hρ, upperDimH ρ hρ, lowerDimP ρ hρ, upperDimP ρ hρ} :
        Set EReal), (a : EReal) ≤ D ∧ D ≤ b
    ∃ γB crg C : ℝ, 0 < γB ∧ γB ≤ 1 / 32 ∧ 0 < crg ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ γ1 : ℝ, 0 < γ1 ∧ γ1 ≤ γB ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ1 →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      let lo : ℝ := d - 2 * γ / (d + 2) - 2 * C * γ * h ^ (-(1 / 2 : ℝ))
      let hi : ℝ := d - 2 * γ / (d + 2) * (1 - ε)
      4 ≤ pstar ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ (μe : ℝ → ℝ) (m : ℝ),
        (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧ lo ≤ d - m ∧
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, f ≠ 0 → ∀ (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, IsFiniteMeasure (μθ ω)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      ∀ᵐ ω ∂M.P.toMeasure, μθ ω ⟂ₘ volume ∧ ∃ _ : IsFiniteMeasure (μθ ω),
        (∃ hne : μθ ω ≠ 0, dimsIn (μθ ω) hne lo hi) ∧
        ∀ O : Set (Vec d), IsOpen O → 0 < μθ ω O → ∃ hO : (μθ ω).restrict O ≠ 0, dimsIn ((μθ ω).restrict O) hO lo hi := by
  intro dimsIn
  obtain ⟨γB, crg, C, hγB, hγB', hcrg, hC, H⟩ := forcedScalar_dimensions_of_localDim d hd cstar hcstar κ hκ
  obtain ⟨cflat, hcflat, S⟩ := forcedScalar_lowerLocalDim d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, S⟩ := S (min cflat crg) ⟨lt_min hcflat hcrg, min_le_left _ _⟩
  obtain ⟨γ₃, hγ₃, -, T⟩ := forcedScalar_objects d hd cstar hcstar.1
  refine ⟨γB, crg, C, hγB, hγB', hcrg, hC, fun ε hε hε4 ↦ ?_⟩
  obtain ⟨γ1, hγ1, hγ1B, H⟩ := H ε hε hε4
  refine ⟨min γ1 (min γ₂ γ₃), lt_min hγ1 (lt_min hγ₂ hγ₃), (min_le_left _ _).trans hγ1B, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂, hle₃⟩ : γ ≤ γ1 ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ := by simpa only [le_min_iff] using hle
  intro h pstar lo hi
  obtain ⟨h4, H⟩ := H γ hγ hle₁
  refine ⟨h4, fun M hM hrot ↦ ?_⟩
  obtain ⟨μe, m, hμe, hm, hlo, H⟩ := H M hM hrot
  refine ⟨μe, m, hμe, hm, hlo, fun lam hlam f hfc hf0 hf hne μθ g hfin hg hlim ↦ ?_⟩
  have hX : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := pos_of_mul_pos_right (four_pos.trans_le h4) hcrg.le
  obtain ⟨⟨θ, _, _, _, hθ, -⟩, -⟩ := T γ hγ hle₃ M hM lam hlam f hfc hf0 hf
  obtain ⟨hfr, m', hm', hloc⟩ := (S γ hγ hle₂ M hM hrot).2 μe
    (fun q hq ↦ (hμe q ⟨hq.1, hq.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le) zero_le_two)⟩).1) lam hlam f hfc hf0 hf θ μθ g
    (by filter_upwards [hθ, hfin] with ω ⟨_, h1, h2, _⟩ h3 using ⟨h1, h3, h2⟩) hg hlim
  obtain rfl := tendsto_nhds_unique hm' hm
  exact H lam hlam f hfc hf0 hf hne μθ g hfin hg hlim (hfr.mono fun ω h n z ↦ h _ n) hloc

/-- **Proposition 13.6** (`sections/14-forced.tex:177-187`), the dissipation measure of the forced scalar. The constants
`c`, `γ₀`, `C` and the function `γ₁(ε)` depend only on `d`, `c_*`, `κ`. For `γ ≤ γ₀` put `P = c (γh)^{-1/2} ≥ 4`. For every law,
`μ_q`, `q ∈ [1, P/2]`, is the unique dissipation exponent, `μ_q = ξ_{2q} - γq` with the unique inviscid exponent `ξ_{2q}`, and
`m = μ'_+(1) = lim_{q↓1} μ_q/(q-1)` is at most `2γ/(d+2) + 2Cγh^{-1/2}`. For every `λ > 0`, `f ∈ C₀ ∩ L²` and every
dissipation measure `μ_θ` (module docstring):
* (a) for every cube `U = x + □_{m'}` (every `x ∈ ℝ^d`; printed for `x ∈ 3^{m'-2} ℤ^d`), almost surely on `{μ_θ(U) > 0}`, for
  all real `q ∈ [1, P/2]`, `N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{m'-N}(U)} (μ_θ(Q)/|Q|)^q → μ_q`;
* (b) almost surely `dim_loc(μ_θ, x) ≥ d - μ'_+(1)` for `μ_θ`-almost every `x`;
* (c) if `ε ∈ (0, 1/4)`, `γ ≤ γ₁(ε)` and `f ≠ 0`, almost surely `μ_θ` is singular and the four Hausdorff and packing
  dimensions of `μ_θ`, and of `μ_θ|_O` for all open `O` with `μ_θ(O) > 0` at once, lie in
  `[d - 2γ/(d+2) - 2Cγh^{-1/2}, d - (2γ/(d+2))(1 - ε)]`. -/
theorem forcedScalar_measure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    let dimsIn : (ρ : Measure (Vec d)) → [IsFiniteMeasure ρ] → ρ ≠ 0 → ℝ → ℝ → Prop :=
      fun ρ _ hρ a b ↦ ∀ D ∈ ({lowerDimH ρ hρ, upperDimH ρ hρ, lowerDimP ρ hρ, upperDimP ρ hρ} :
        Set EReal), (a : EReal) ≤ D ∧ D ≤ b
    ∃ (c γ0 C : ℝ) (γ1 : ℝ → ℝ), 0 < c ∧ 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ 0 < C ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), 0 < γ1 ε ∧ γ1 ε ≤ γ0) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let P : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ P ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ (μe : ℝ → ℝ) (m : ℝ),
        (∀ q ∈ Set.Icc 1 (P / 2), IsDissipationExponent M q (μe q) ∧
          (∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
          (∃! ξ : ℝ, IsInviscidExponent M (2 * q) ξ) ∧
          ∀ ξ : ℝ, IsInviscidExponent M (2 * q) ξ → μe q = ξ - γ * q) ∧
        Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
        m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ∧
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, IsFiniteMeasure (μθ ω)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      (∀ (x : Vec d) (m' : ℤ), ∀ᵐ ω ∂M.P.toMeasure, 0 < μθ ω (cube x m') → ∀ q ∈ Set.Icc 1 (P / 2),
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.logb 3 (cellAvg (cellIndex d (m' - N) m') fun z ↦
          ((μθ ω).real (cube (x + latticePt (m' - N) z) (m' - N)) /
            (volume (cube (x + latticePt (m' - N) z) (m' - N))).toReal) ^ q)) atTop (𝓝 (μe q))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂μθ ω, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (μθ ω) x) ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), γ ≤ γ1 ε → f ≠ 0 →
        let lo : ℝ := d - 2 * γ / (d + 2) - 2 * C * γ * h ^ (-(1 / 2 : ℝ))
        let hi : ℝ := d - 2 * γ / (d + 2) * (1 - ε)
        ∀ᵐ ω ∂M.P.toMeasure, μθ ω ⟂ₘ volume ∧ ∃ _ : IsFiniteMeasure (μθ ω),
          (∃ hne : μθ ω ≠ 0, dimsIn (μθ ω) hne lo hi) ∧
          ∀ O : Set (Vec d), IsOpen O → 0 < μθ ω O →
            ∃ hO : (μθ ω).restrict O ≠ 0, dimsIn ((μθ ω).restrict O) hO lo hi := by
  intro dimsIn
  obtain ⟨_, crg, C, -, -, hcrg, hC, H⟩ := forcedScalar_dimensions d hd cstar hcstar κ hκ
  obtain ⟨cflat, hcflat, S⟩ := forcedScalar_spectrum_and_localDim d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, _, hγ₂, hc₂, -, E⟩ := inviscidExponents_wellDefined d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, -, T⟩ := forcedScalar_objects d hd cstar hcstar.1
  have hc : 0 < min cflat (min crg c₂) := lt_min hcflat (lt_min hcrg hc₂)
  obtain ⟨γ₄, hγ₄, hγ₄', S⟩ := S _ ⟨hc, min_le_left _ _⟩
  set c : ℝ := min cflat (min crg c₂)
  obtain ⟨γ₅, hγ₅, -, B⟩ := exconv_blockLength_threshold hκ.1 1 (c := (4 / c) ^ (-2 : ℝ)) (by positivity)
  choose! γ1 hγ1 _ H using H
  -- the exponents and the bound for `m` do not depend on `ε`: take them from (c) with `ε = 1/8`
  have h8 : (0 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < 1 / 4 := by norm_num
  set γ0 : ℝ := min (γ1 (1 / 8)) (min γ₂ (min γ₃ (min γ₄ γ₅))) with hγ0
  have h0 : 0 < γ0 := lt_min (hγ1 _ h8.1 h8.2) (lt_min hγ₂ (lt_min hγ₃ (lt_min hγ₄ hγ₅)))
  refine ⟨c, γ0, C, fun ε ↦ min γ0 (γ1 ε), hc, h0,
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_left _ _).trans hγ₄'))), hC,
    fun ε hε ↦ ⟨lt_min h0 (hγ1 ε hε.1 hε.2), min_le_left _ _⟩, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ : γ ≤ γ1 (1 / 8) ∧ γ ≤ γ₂ ∧ γ ≤ γ₃ ∧ γ ≤ γ₄ ∧ γ ≤ γ₅ := by
    simpa only [hγ0, le_min_iff] using hle
  intro h P
  obtain ⟨h4, H8⟩ := H _ h8.1 h8.2 γ hγ hle₁
  have hX : 0 < (γ * h) ^ (-(1 / 2 : ℝ)) := pos_of_mul_pos_right (four_pos.trans_le h4) hcrg.le
  have hP {b : ℝ} (hb : c ≤ b) {q : ℝ} (hq : q ∈ Set.Icc 1 (P / 2)) :
      q ≤ b * (γ * h) ^ (-(1 / 2 : ℝ)) / 2 :=
    hq.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hX.le) zero_le_two)
  have hP₁ {q : ℝ} := hP ((min_le_right _ _).trans (min_le_left _ _)) (q := q)
  have hP₂ {q : ℝ} := hP ((min_le_right _ _).trans (min_le_right _ _)) (q := q)
  obtain ⟨-, E⟩ := E γ hγ.1 hle₂
  refine ⟨?_, fun M hM hrot ↦ ?_⟩
  · obtain ⟨hh, hγh⟩ := B γ hγ.1 hle₅
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hγ.1 (one_pos.trans_le hh)) hγh (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by positivity), show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one, div_le_iff₀ hc] at h1
    exact h1.trans_eq (mul_comm _ _)
  obtain ⟨μe, m, hμe, hm, hlo, -⟩ := H8 M hM hrot
  obtain ⟨E₁, -, E₂, -⟩ := E M hM hrot
  obtain ⟨-, S⟩ := S γ hγ hle₄ M hM hrot
  refine ⟨μe, m, fun q hq ↦ ⟨(hμe q ⟨hq.1, hP₁ hq⟩).1, (hμe q ⟨hq.1, hP₁ hq⟩).2,
    E₁ _ (by linarith only [hq.1]) (by linarith only [hP₂ hq]),
    fun ξ hξ ↦ E₂ q hq.1 (hP₂ hq) _ ξ (hμe q ⟨hq.1, hP₁ hq⟩).1 hξ⟩, hm, by linarith only [hlo], ?_⟩
  intro lam hlam f hfc hf0 hf μθ g hfin hg hlim
  obtain ⟨⟨θ, _, _, _, hθ, -⟩, -⟩ := T γ hγ hle₃ M hM lam hlam f hfc hf0 hf
  obtain ⟨ha, -, m', hm', hb⟩ := S μe (fun q hq ↦ (hμe q ⟨hq.1, hP₁ hq⟩).1) lam hlam f hfc hf0 hf θ μθ g
    (by filter_upwards [hθ, hfin] with ω ⟨_, h1, h2, _⟩ h3 using ⟨h1, h3, h2⟩) hg hlim
  obtain rfl := tendsto_nhds_unique hm' hm
  refine ⟨fun x n ↦ (ha x n).mono fun ω h ↦ h.2, hb, fun ε hε hγε hne ↦ ?_⟩
  obtain ⟨-, H⟩ := H ε hε.1 hε.2 γ hγ (hγε.trans (min_le_right _ _))
  obtain ⟨-, -, -, -, -, H⟩ := H M hM hrot
  exact H lam hlam f hfc hf0 hf hne μθ g hfin hg hlim

end ScalarMultifractal.Forced
