module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Inviscid.Bridge.Diffusivity
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import QuenchedIntermittency.Zero.Limits.Lower
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Forced.Dimensions.Blocks
import ScalarMultifractal.Forced.Dimensions.Dims
import ScalarMultifractal.Forced.Dimensions.Fatou
import ScalarMultifractal.Forced.Measure.Converge
import ScalarMultifractal.Forced.Measure.Exists
import ScalarMultifractal.Forced.Measure.Positive
import ScalarMultifractal.Forced.Recursion.Moment
import ScalarMultifractal.Frozen.dim_lower

/-! # Proposition 13.6(c): singularity and the four dimensions of the dissipation measure

Source: *The multifractal structure*, `sections/14-forced.tex:185, 255-257`. The fractional moment
bounds the upper local dimension of `μ_θ`. The bound for the lower local dimension, Proposition
13.6(b), and its consequence that the faces of the cells are null are hypotheses of
`forcedScalar_dimensions_of_localDim`. -/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **The upper local dimension of the dissipation measure**: for `ε ∈ (0, 1/4)` and `γ ≤ γ₁(ε)`, if
the faces of the cells are null, almost surely `Dim_loc(μ_θ, x) ≤ d - (2γ/(d+2))(1 - ε)` for
`μ_θ`-almost every `x`. -/
theorem ae_upperLocalDim_dissipationMeasure_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ lam : ℝ, 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∀ (μθ : (ℤ → ShellField d) → Measure (Vec d))
      (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
        Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    (∀ᵐ ω ∂M.P.toMeasure, IsFiniteMeasure (μθ ω)) →
    (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
    (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
    (∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (z : Fin d → ℤ), μθ ω (frontier (cube (latticePt n z) n)) = 0) →
    ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂μθ ω,
      upperLocalDim (μθ ω) x ≤ ((d - 2 * γ / (d + 2) * (1 - ε) : ℝ) : EReal) := by
  set q : ℝ := 1 - ε / 50 with hq
  have hq0 : 0 < q := by linarith only [hq, hε.1, hε.2]
  have hq1 : q < 1 := by linarith only [hq, hε.1]
  obtain ⟨Λ, b, γ₁, -, hγ₁, -, H₁⟩ := forced_fractional_moment d hd cstar hcstar κ hκ hε hq.ge hq1
  obtain ⟨γ₂, hγ₂, hγ₂', H₂⟩ := exists_seq_ae_tendsto_dissipation d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    (min_le_right _ _).trans ((min_le_left _ _).trans hγ₂'), ?_⟩
  intro γ hγ hle M hM hrot lam hlam f hfc hf0 hf μθ g hfin hg hlim hfr
  simp only [le_min_iff] at hle
  obtain ⟨νs, -, hν, H₂⟩ := H₂ γ hγ hle.2.1 M.P (ivbridge_shellLaw M hM hcstar.1) lam hlam
    f hfc hf0 hf
  have hseq := H₂ g μθ hg hfin hlim
  have hh : (0 : ℝ) < blockLength κ γ := one_pos.trans_le (H₃ γ hγ.1 hle.2.2).1
  -- the load is bounded
  let F : ZeroAtInftyContinuousMap (Vec d) ℝ := ⟨⟨f, hfc⟩, hf0⟩
  have hF : ∀ᵐ x, |MemLp.toLp f (hf.restrict (Set.univ : Set (Vec d))) x| ≤ ‖F.toBCF‖ := by
    filter_upwards
      [(ae_restrict_iff' MeasurableSet.univ).1 (MemLp.coeFn_toLp (hf.restrict Set.univ))] with x hx
    rw [hx (Set.mem_univ x)]
    exact F.toBCF.norm_coe_le_norm x
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ hle.1 lam _ hlam (norm_nonneg _) _ hF
  set T : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊ + b + 2
  have hγ' : 0 < 2 * γ / ((d : ℝ) + 2) := by have := hγ.1; positivity
  have htile (z : Fin d → ℤ) := ae_upperLocalDim_le_of_blocks (P := M.P.toMeasure) (μ := μθ)
    (fun B hB ↦ aemeasurable_dissipationMeasure hd hγ hlam hg hfin hlim hB) hfr hq0 hq1 z (T := T)
    (by lia) hC.le
    (β := 2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q)) (s := d - 2 * γ / (d + 2) * (1 - ε))
    (mul_nonneg (mul_nonneg hγ'.le (by linarith only [hε.2])) (by linarith only [hq1]))
    (by
      rw [sub_sub_cancel]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith only [hε.1]) hγ')
        (sub_pos.2 hq1))
    fun K hK ↦ by
      refine lintegral_cellDensityAvg_le_of_tendsto (ν := fun j ↦ (νs j).1)
        (G := fun j ω ↦ (g (νs j) ω).2)
        (fun j ↦ (νs j).2) (fun χ hχ hχc j ↦ aemeasurable_dissipation hd hγ hlam hg hχ hχc (νs j))
          hfin hseq hq0 z _ ?_
      have hν' : Tendsto νs atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
        tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hν, .of_forall fun j ↦ (νs j).2⟩)
      filter_upwards
        [hν'.eventually ((Zero.qizero_tendsto_molecularRatio γ cstar (2 - (2 + K * T))).eventually
        (gt_mem_nhds (one_div_pos.2 hh)))] with j hj
      have h := H₁ M hM hrot z K hK (νs j) hj.le (g (νs j))
        (.inr (hg.mono fun ω ⟨hω, h⟩ ↦ ⟨hω, h _⟩))
      push_cast at h ⊢
      exact h
  filter_upwards [ae_all_iff.2 htile, hfr] with ω h1 h2
  filter_upwards [ae_all_iff.2 h1, Cells.ae_exists_mem_cube h2] with x hx hxc
  obtain ⟨z, hz⟩ := hxc (-2)
  exact hx z hz

/-- **Proposition 13.6(c) from 13.6(b)** (`sections/14-forced.tex:185`). `C` is the constant of
Theorem 3.1 (`dim_lower`): `m = μ'_+(1)` is the right derivative at one of the dissipation exponents
and `m ≤ 2γ/(d+2) + 2Cγh^{-1/2}`. For `ε ∈ (0, 1/4)` and `γ ≤ γ₁(ε)`, and `f ≠ 0`, let `μ_θ` be the
dissipation measure of the forced scalar. If `dim_loc(μ_θ, ·) ≥ d - m` almost everywhere (13.6(b))
and the faces of the cells are null, then almost surely `μ_θ` is singular and the four Hausdorff and
packing dimensions of `μ_θ`, and of `μ_θ|_O` for all open `O` with `μ_θ(O) > 0` at once, lie in
`[d - 2γ/(d+2) - 2Cγh^{-1/2}, d - (2γ/(d+2))(1 - ε)]`. -/
theorem forcedScalar_dimensions_of_localDim (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, IsFiniteMeasure (μθ ω)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (z : Fin d → ℤ), μθ ω (frontier (cube (latticePt n z) n)) =
        0) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂μθ ω, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (μθ ω) x) →
      ∀ᵐ ω ∂M.P.toMeasure, μθ ω ⟂ₘ volume ∧ ∃ _ : IsFiniteMeasure (μθ ω),
        (∃ hne : μθ ω ≠ 0, dimsIn (μθ ω) hne lo hi) ∧
        ∀ O : Set (Vec d), IsOpen O → 0 < μθ ω O → ∃ hO : (μθ ω).restrict O ≠ 0,
          dimsIn ((μθ ω).restrict O) hO lo hi := by
  have : NeZero d := ⟨by omega⟩
  intro dimsIn
  obtain ⟨γ₁, crg, C, hγ₁, hcrg, hC, H₁⟩ := dim_lower d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hγ₂', H₂⟩ := ae_integral_dissipationMeasure_pos d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  have hC' : 0 < 1 / (1 + 2 * C) := by positivity
  refine ⟨min (min γ₁ γ₂) (min γ₃ (1 / (1 + 2 * C))), crg, C,
    lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hC'),
    (min_le_left _ _).trans ((min_le_right _ _).trans hγ₂'), hcrg, hC, fun ε hε hε4 ↦ ?_⟩
  obtain ⟨γ₄, hγ₄, -, H₄⟩ := ae_upperLocalDim_dissipationMeasure_le d hd cstar hcstar κ hκ ⟨hε, hε4⟩
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ (1 / (1 + 2 * C)))) γ₄,
    lt_min (lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hC')) hγ₄, min_le_left _ _, ?_⟩
  intro γ hγ hle h pstar lo hi
  obtain ⟨⟨⟨hle₁, hle₂⟩, hle₃, hle₅⟩, hle₄⟩ : ((γ ≤ γ₁ ∧ γ ≤ γ₂) ∧ γ ≤ γ₃ ∧ γ ≤ 1 / (1 + 2 * C)) ∧
    γ ≤ γ₄ := by
    simpa only [le_min_iff] using hle
  obtain ⟨h4, H₁⟩ := H₁ γ hγ.1 hle₁
  refine ⟨h4, fun M hM hrot ↦ ?_⟩
  obtain ⟨μe, hμe, -, -, -, -, m, hm, -, -, hmle, -⟩ := H₁ M hM hrot
  have hlo : lo ≤ d - m := by
    simp only [lo]
    linarith only [hmle]
  refine ⟨μe, m, hμe, hm, hlo, ?_⟩
  intro lam hlam f hfc hf0 hf hne μθ g hfin hg hlim hfr hlow
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hγd : 0 < 2 * γ / ((d : ℝ) + 2) := by have := hγ.1; positivity
  have hγd1 : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hγ.1, hd2]
  have hm1 : m ≤ 1 := by
    have e : 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ≤ 2 * C * γ :=
      mul_le_of_le_one_right (by have := hγ.1; positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (H₃ γ hγ.1 hle₃).1 (by norm_num))
    rw [le_div_iff₀ (by positivity)] at hle₅
    exact hmle.trans (by linarith only [e, hγd1, hle₅])
  have hhi : 0 ≤ hi := by
    have := mul_le_of_le_one_right hγd.le (by linarith only [hε] : 1 - ε ≤ 1)
    simp only [hi]
    linarith only [this, hγd1, hγ.2, hd2]
  have hhid : hi < d := sub_lt_self _ (mul_pos hγd (by linarith only [hε4]))
  obtain ⟨χ, hχ, hχc, hχ0, x₀, hx₀, hnc⟩ := exists_test_not_const (by omega) hfc hf0 hne
  filter_upwards [hfin, hlow, H₄ γ hγ hle₄ M hM hrot lam hlam f hfc hf0 hf μθ g hfin hg hlim hfr,
    H₂ γ hγ hle₂ M.P (ivbridge_shellLaw M hM hcstar.1) lam hlam f hfc hf0 hf g μθ hg hfin hlim]
      with ω h1 h2 h3 h5
  have hμ : μθ ω ≠ 0 := fun h0 ↦ by
    have := h5 χ hχ hχc hχ0 x₀ hx₀ hnc
    rw [h0, integral_zero_measure] at this
    exact this.false
  have hlo' : (lo : EReal) ≤ ((d - m : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hlo
  obtain ⟨hs, hD, hO⟩ := dimensions_restrict_of_ae hμ (by linarith only [hm1, hd2]) hhi hhid h2 h3
  refine ⟨hs, h1, ⟨hμ, fun D h ↦ ⟨hlo'.trans (hD D h).1, (hD D h).2⟩⟩, fun O hOo hOp ↦ ?_⟩
  obtain ⟨hO0, hD⟩ := hO O hOo hOp
  exact ⟨hO0, fun D h ↦ ⟨hlo'.trans (hD D h).1, (hD D h).2⟩⟩

end ScalarMultifractal.Forced
