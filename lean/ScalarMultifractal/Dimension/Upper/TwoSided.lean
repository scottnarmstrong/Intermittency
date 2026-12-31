module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Existence.UnitVec
import IntermittentField.Frozen.exists_isEnergyMeasure
import MatrixChaos.Frozen.local_and_global_dimensions
import MatrixChaos.Spectra.ExactDimension.Restriction
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Dimension.Lower.Exponent
import ScalarMultifractal.Dimension.Lower.LocalDim
import ScalarMultifractal.Dimension.Upper.DimUpper
import ScalarMultifractal.Dimension.Upper.Rate
import ScalarMultifractal.Frozen.dim_lower
import ScalarMultifractal.Frozen.pressure_fixed_intensity

/-! # Corollary 3.4 of *The multifractal structure*: two-sided bounds for the dimension of the dissipation

Source: `sections/05-dimension.tex:313-323`. The conclusion of Corollary 3.4 is derived from Theorems 3.1 and 3.6(a) and
from two parts of Theorem 3.3: the rate of the means on the cube `A_*`, and the bound for the upper local dimension
of `τ`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Dimension.Upper

variable {d : ℕ}

/-- **The four dimensions of a measure** lie between a lower bound for the lower local dimension and an upper bound for
the upper one. -/
theorem dimensions_mem_of_ae {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {ρ : Measure X}
    [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlow : ∀ᵐ x ∂ρ, (a : EReal) ≤ lowerLocalDim ρ x) (hup : ∀ᵐ x ∂ρ, upperLocalDim ρ x ≤ b) :
    ∀ D ∈ ({lowerDimH ρ hρ, upperDimH ρ hρ, lowerDimP ρ hρ, upperDimP ρ hρ} : Set EReal), (a : EReal) ≤ D ∧ D ≤ b := by
  have hH := (local_and_global_dimensions hρ ha).1 hlow
  obtain ⟨E, hE, hE0, hEp⟩ := (local_and_global_dimensions hρ hb).2 hup
  have hpos {G : Set X} (h : ρ Gᶜ = 0) : 0 < ρ G := by
    refine pos_iff_ne_zero.2 fun h0 ↦ hρ (Measure.measure_univ_eq_zero.1 ?_)
    rw [← Set.union_compl_self G]
    exact measure_union_null h0 h
  have hEh := (hausdorffDim_le_packingDim E).trans hEp
  rintro D (rfl | rfl | rfl | rfl)
  · exact ⟨le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun h ↦ hH G hG h, (iInf₂_le_of_le E hE (iInf_le _ (hpos hE0))).trans hEh⟩
  · exact ⟨le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun h ↦ hH G hG (hpos h), (iInf₂_le_of_le E hE (iInf_le _ hE0)).trans hEh⟩
  · exact ⟨le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun h ↦ (hH G hG h).trans (hausdorffDim_le_packingDim G),
      (iInf₂_le_of_le E hE (iInf_le _ (hpos hE0))).trans hEp⟩
  · exact ⟨le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun h ↦ (hH G hG (hpos h)).trans (hausdorffDim_le_packingDim G),
      (iInf₂_le_of_le E hE (iInf_le _ hE0)).trans hEp⟩

/-- A positive limit of `log₃ 𝒮⁰_p(N)/N`, computed with real numbers, is the exponent `ξ_p`, and it is unique. -/
private theorem isInviscidExponent_of_tendsto (hd : 2 ≤ d) {M : ABKModel d} {p x : ℝ} (hx : 0 < x)
    (h : ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → Tendsto (fun k : ℕ ↦
      Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop (𝓝 x)) :
    IsInviscidExponent M p x ∧ ∀ y : ℝ, IsInviscidExponent M p y → y = x := by
  have H : IsInviscidExponent M p x := fun e' he' ↦ by
    refine Common.qicommon_tendsto_logRate ?_ (h e' he')
    filter_upwards [(h e' he').eventually (lt_mem_nhds hx)] with k hk
    refine ⟨pos_iff_ne_zero.2 fun h0 ↦ ?_, lt_top_iff_ne_top.2 fun h0 ↦ ?_⟩ <;> simp [h0] at hk
  obtain ⟨e, he⟩ := exexist_unit_vec d hd
  exact ⟨H, fun y hy ↦ EReal.coe_injective (tendsto_nhds_unique (hy e he) (H e he))⟩

/-- **Theorem 3.1(a),(b) with the exponents of the structure functions**: the exponents `μ_q` and `ξ_p = μ_{p/2} + pγ/2`,
the right derivative `m` of `μ` at one, and the bound `d - m` for the lower local dimension of `τ`. -/
private theorem exists_exponents_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∃ (μe : ℝ → ℝ) (m : ℝ),
        (∀ p ∈ Set.Icc 2 pstar, IsInviscidExponent M p (μe (p / 2) + p * γ / 2) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = μe (p / 2) + p * γ / 2) ∧
        (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        μe 1 = 0 ∧ Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
        (∀ q : ℝ, 1 < q → q ≤ pstar / 2 → m * (q - 1) ≤ μe q) ∧
        m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ∧ m ≤ 1 ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef, traceMeasure (μ ω) hA ≠ 0 ∧
            ∀ᵐ x ∂traceMeasure (μ ω) hA, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (traceMeasure (μ ω) hA) x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, crg, C, h₁, hcrg, hC, H₁⟩ := Lower.exists_dissipationExponents d hd cstar hcstar κ hκ
  obtain ⟨γ₂, crg', C', h₂, hcrg', hC', H₂⟩ := dim_lower d hd cstar hcstar κ hκ
  obtain ⟨γ₃, h₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min (min γ₁ γ₂) (min γ₃ (1 / (1 + 2 * C))), crg, C, by positivity, hcrg, hC, fun γ hγ hle ↦ ?_⟩
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ : (γ ≤ γ₁ ∧ γ ≤ γ₂) ∧ γ ≤ γ₃ ∧ γ ≤ 1 / (1 + 2 * C) := by
    simpa only [le_min_iff] using hle
  intro h pstar
  obtain ⟨h4, H₁⟩ := H₁ γ hγ hle₁
  obtain ⟨h4', H₂⟩ := H₂ γ hγ hle₂
  have h4p : 4 ≤ pstar := h4
  refine ⟨h4, fun M hM hrot ↦ ?_⟩
  obtain ⟨μe, hμe, -, hmono, h1, -, ⟨m, hm, hglb, -, hmle⟩, hS⟩ := H₁ M hM hrot
  obtain ⟨μe', hμe', -, -, -, -, m', hm', -, -, -, hdim⟩ := H₂ M hM hrot
  -- the two families of exponents agree near one
  have hmm : m' = m := by
    refine tendsto_nhds_unique hm' (hm.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with q hq
    rw [(hμe' q ⟨hq.1.le, by linarith [hq.2]⟩).2 _ (hμe q ⟨hq.1.le, by linarith [hq.2]⟩).1]
  subst hmm
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm1 : m' ≤ 1 := by
    have e1 : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e2 : 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ≤ 2 * C * γ :=
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (H₃ γ hγ hle₃).1 (by norm_num))
    rw [le_div_iff₀ (by positivity)] at hle₄
    linarith
  refine ⟨μe, m', fun p hp ↦ ?_, hμe, h1, hm, fun q hq hq' ↦ ?_, hmle, hm1, fun μ hμ ↦ ?_⟩
  · have hq : p / 2 ∈ Set.Icc 1 (pstar / 2) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have h0 : 0 ≤ μe (p / 2) := h1 ▸ hmono ⟨le_rfl, by linarith⟩ hq hq.1
    have hp0 : 0 < p := by linarith [hp.1]
    refine isInviscidExponent_of_tendsto hd (by positivity) fun e' he' ↦ ?_
    have := hS (p / 2) hq e' he'
    rw [show γ * (p / 2) = p * γ / 2 by ring] at this
    simpa only [mul_div_cancel₀ p (two_ne_zero (α := ℝ))] using this
  · exact (le_div_iff₀ (sub_pos.2 hq)).1 (hglb.1 ⟨q, ⟨hq, hq'⟩, rfl⟩)
  · filter_upwards [hdim μ hμ] with ω ⟨hA, hloc, _, ⟨hτ, _⟩, _⟩
    exact ⟨hA, hτ, hloc.1⟩

/-- **Corollary 3.4(c)**: the structure functions at the orders `p' ∈ [2q, 2)`, from the rate of the means on `A_*`. -/
private theorem exists_upperLogRate_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ p' : ℝ, 3 / 2 ≤ p' → p' < 2 → ∀ (hp : 0 < p' / 2) (C β : ℝ),
        (∀ k : ℕ, ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) (p' / 2) hp 0 (-2)
          (-(2 + k)) (by omega) ∂M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(β * ((2 : ℝ) + k))))) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k : ℕ ↦ inviscidStructureFn M e' p' ((k : ℤ) + 2) (by omega)) ≤
          ((p' * γ / 2 - β : ℝ) : EReal) := by
  obtain ⟨γ0, _, hγ0, -, H⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (3 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨γ0, hγ0, fun γ hγ hle M hM hrot μ hμ p' hp1 hp2 hp C β hC e' he' ↦ ?_⟩
  obtain ⟨ξ, hξ, -, -, -, -, -, hen⟩ := H γ hγ hle M hM hrot
  have hI : p' ∈ Set.Icc (3 / 2 : ℝ) 3 := ⟨hp1, by linarith⟩
  have h1 := ((hen μ hμ).1 p' hI).2.2.2.1
  have h2 : ξ p' - γ * (p' / 2) ≤ -β := by
    have h3 := limsup_log_mul_inv_le_of_forall_le (C := C) (s := -β) (n := 2) fun k ↦ (hC k).trans_eq (by rw [neg_mul])
    refine EReal.coe_le_coe_iff.1 (le_trans (le_of_eq ?_) h3)
    rw [← h1.limsup_eq]
    refine congrArg (limsup · atTop) (funext fun k ↦ ?_)
    rw [add_comm (k : ℝ) 2]
    refine congrArg (ENNReal.log · * _) ?_
    simp only [add_comm (k : ℤ) 2]
  rw [upperLogRate, ((hξ p' hI).1 e' he').limsup_eq]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **Corollary 3.4 of *The multifractal structure*** from Theorem 3.1, Theorem 3.6(a) and two parts of Theorem 3.3:
the rate of the means on the cube `A_*`, and the bound for the upper local dimension of `τ`. -/
theorem dim_twoSided_of_dim_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hupper : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      (∀ q' : ℝ, ∀ hq' : 0 < q', 1 - ε / (10 * (2 * d + 1)) ≤ q' → q' < 1 → ∃ C1 : ℝ,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ k : ℕ,
          ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q' hq' 0 (-2) (-(2 + k)) (by omega)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (C1 * (3 : ℝ) ^ (-(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q') * ((2 : ℝ) + k))))) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef, ∀ᵐ x ∂traceMeasure (μ ω) hA,
          upperLocalDim (traceMeasure (μ ω) hA) x ≤ ((d - 2 * γ / (d + 2) * (1 - ε) : ℝ) : EReal)) :
    haveI : NeZero d := ⟨by omega⟩
    let dimsIn : (ν : Measure (Vec d)) → [IsFiniteMeasure ν] → ν ≠ 0 → ℝ → ℝ → Prop :=
      fun ν _ hν a b ↦ ∀ D ∈ ({lowerDimH ν hν, upperDimH ν hν, lowerDimP ν hν, upperDimP ν hν} :
        Set EReal), (a : EReal) ≤ D ∧ D ≤ b
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ γ1 : ℝ, 0 < γ1 ∧ γ1 ≤ γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
        let h : ℝ := blockLength κ γ
        let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
        let q : ℝ := 1 - ε / (10 * (2 * d + 1))
        let α1 : ℝ := 2 * γ / (d + 2) * (1 - 2 * ε / 5)
        let lo : ℝ := d - 2 * γ / (d + 2) - 2 * C * γ * h ^ (-(1 / 2 : ℝ))
        let hi : ℝ := d - 2 * γ / (d + 2) * (1 - ε)
        4 ≤ pstar ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∃ ξe μe : ℝ → ℝ,
          (∀ p ∈ Set.Icc 2 pstar, IsInviscidExponent M p (ξe p) ∧
            ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
          (∀ q ∈ Set.Icc 1 (pstar / 2), IsDissipationExponent M q (μe q) ∧
            ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
          ∃ m : ℝ, Tendsto (fun q ↦ μe q / (q - 1)) (𝓝[>] 1) (𝓝 m) ∧
          (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
            ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              (∀ᵐ x ∂traceMeasure (μ ω) hA, lo ≤ (d : ℝ) - m ∧
                (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (traceMeasure (μ ω) hA) x ∧
                lowerLocalDim (traceMeasure (μ ω) hA) x ≤
                  upperLocalDim (traceMeasure (μ ω) hA) x ∧
                upperLocalDim (traceMeasure (μ ω) hA) x ≤ hi) ∧
              (∀ᵐ x ∂centralTraceMeasure (μ ω) hA, lo ≤ (d : ℝ) - m ∧
                (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (centralTraceMeasure (μ ω) hA) x ∧
                lowerLocalDim (centralTraceMeasure (μ ω) hA) x ≤
                  upperLocalDim (centralTraceMeasure (μ ω) hA) x ∧
                upperLocalDim (centralTraceMeasure (μ ω) hA) x ≤ hi) ∧
              (∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ (μ ω),
                lo ≤ (d : ℝ) - m ∧
                (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x ∧
                lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤
                  upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x ∧
                upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤ hi) ∧
              (∃ hτ : traceMeasure (μ ω) hA ≠ 0, dimsIn (traceMeasure (μ ω) hA) hτ lo hi) ∧
              (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
                0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
                dimsIn (centralTraceMeasure (μ ω) hA) hne lo hi) ∧
              ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ (μ ω) ≠ 0),
                dimsIn (slopeEnergyMeasure ξ (μ ω)) hne lo hi) ∧
          2 * γ / (d + 2) * (1 - ε) ≤ m ∧
          m ≤ 2 * γ / (d + 2) + 2 * C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          Tendsto (fun p ↦ (ξe p - ξe 2) / (p - 2)) (𝓝[>] 2) (𝓝 (γ / 2 + m / 2)) ∧
          (∀ q : ℝ, 1 < q → q ≤ pstar / 2 → 0 < μe q) ∧
          (∀ p : ℝ, 2 < p → p ≤ pstar → p * γ / 2 < ξe p) ∧
          ∀ p' : ℝ, 2 * q ≤ p' → p' < 2 → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
            upperLogRate (fun k : ℕ ↦ inviscidStructureFn M e' p' ((k : ℤ) + 2) (by omega)) ≤
              ((p' * γ / 2 - α1 * (1 - p' / 2) : ℝ) : EReal) ∧
            p' * γ / 2 - α1 * (1 - p' / 2) < p' * γ / 2) ∧
      ∀ η : ℝ, 0 < η → ∃ γ2 : ℝ, 0 < γ2 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ2 →
        let lo' : ℝ := d - 2 * γ / (d + 2) - η * γ
        let hi' : ℝ := d - 2 * γ / (d + 2) + η * γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∃ hτ : traceMeasure (μ ω) hA ≠ 0, dimsIn (traceMeasure (μ ω) hA) hτ lo' hi') ∧
          (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
            0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
            dimsIn (centralTraceMeasure (μ ω) hA) hne lo' hi') ∧
          ∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1) (hne : slopeEnergyMeasure ξ (μ ω) ≠ 0),
            dimsIn (slopeEnergyMeasure ξ (μ ω)) hne lo' hi' := by
  have : NeZero d := ⟨by omega⟩
  intro dimsIn
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨γa, crg, C, hγa, hcrg, hC, Ha⟩ := exists_exponents_lower d hd cstar hcstar κ hκ
  obtain ⟨γb, hγb, Hb⟩ := exists_isEnergyMeasure d hd cstar hcstar
  obtain ⟨γc, hγc, Hc⟩ := exists_upperLogRate_le d hd cstar hcstar κ hκ
  refine ⟨γa, crg, C, hγa, hcrg, hC, ?_⟩
  refine and_iff_left_of_imp (fun main ↦ fun η hη ↦ ?_) |>.2 fun ε hε hε4 ↦ ?_
  · -- the asymptotic form
    obtain ⟨γ1, hγ1, -, H⟩ := main (min (1 / 8) η) (by positivity) ((min_le_left _ _).trans_lt (by norm_num))
    obtain ⟨γ2, hγ2, -, H2⟩ := exconv_blockLength_threshold hκ.1 ((η / (2 * C)) ^ (-2 : ℝ)) (c := 1) one_pos
    refine ⟨min γ1 γ2, by positivity, fun γ hγ hle ↦ ?_⟩
    intro lo' hi' M hM hrot μ hμ
    obtain ⟨-, H⟩ := H γ hγ (hle.trans (min_le_left _ _))
    obtain ⟨-, -, -, -, m, -, hdim, -⟩ := H M hM hrot
    have hη2 : 0 < η / (2 * C) := by positivity
    have hh := (H2 γ hγ (hle.trans (min_le_right _ _))).1
    have hh' : (blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η / (2 * C) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hη2.le]
      norm_num
    have hlo : lo' ≤ d - 2 * γ / (d + 2) - 2 * C * γ * (blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have : 2 * C * γ * (blockLength κ γ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * C * γ * (η / (2 * C)) := by gcongr
      have e : 2 * C * γ * (η / (2 * C)) = η * γ := by field_simp
      simp only [lo']
      linarith
    have hhi : (d : ℝ) - 2 * γ / (d + 2) * (1 - min (1 / 8) η) ≤ hi' := by
      have h1 : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : 2 * γ / ((d : ℝ) + 2) * min (1 / 8) η ≤ γ * η := by
        gcongr
        exact min_le_right _ _
      simp only [hi']
      linarith
    have hmon {ν : Measure (Vec d)} [IsFiniteMeasure ν] {hν : ν ≠ 0} (h : dimsIn ν hν _ _) : dimsIn ν hν lo' hi' :=
      fun D hD ↦ ⟨(EReal.coe_le_coe_iff.2 hlo).trans (h D hD).1, (h D hD).2.trans (EReal.coe_le_coe_iff.2 hhi)⟩
    filter_upwards [hdim μ hμ] with ω ⟨hA, _, _, _, ⟨hτ, h1⟩, h2, h3⟩
    exact ⟨hA, ⟨hτ, hmon h1⟩, fun hne h0 ↦ hmon (h2 hne h0), fun ξ hξ hne ↦ hmon (h3 ξ hξ hne)⟩
  · obtain ⟨γu, hγu, Hu⟩ := hupper ε hε hε4
    refine ⟨min γa (min γb (min γc (min γu 1))), by positivity, min_le_left _ _, fun γ hγ hle ↦ ?_⟩
    obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ : γ ≤ γa ∧ γ ≤ γb ∧ γ ≤ γc ∧ γ ≤ γu ∧ γ ≤ 1 := by
      simpa only [le_min_iff] using hle
    intro h pstar q α1 lo hi
    obtain ⟨h4, Ha⟩ := Ha γ hγ hle₁
    have h4p : 4 ≤ pstar := h4
    refine ⟨h4, fun M hM hrot ↦ ?_⟩
    obtain ⟨μe, m, hξ, hμe, h1, hm, hchord, hmle, hm1, hlow⟩ := Ha M hM hrot
    obtain ⟨Hrate, Hup⟩ := Hu γ hγ hle₄
    have hg : 0 < 2 * γ / ((d : ℝ) + 2) := by positivity
    have hg1 : 2 * γ / ((d : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hhi0 : 0 ≤ hi := by
      have : 2 * γ / ((d : ℝ) + 2) * (1 - ε) ≤ 1 * 1 := by gcongr <;> linarith
      simp only [hi]
      linarith
    have hhid : hi < d := sub_lt_self _ (mul_pos hg (by linarith))
    have hm0 : 0 ≤ (d : ℝ) - m := by linarith
    have hlo : lo ≤ d - m := by
      simp only [lo]
      linarith
    -- the lower bound for `m`, at a point typical for both theorems
    have hmε : 2 * γ / (d + 2) * (1 - ε) ≤ m := by
      obtain ⟨μ, hμ⟩ := (Hb γ hγ hle₂ M hM hrot).1 0
      obtain ⟨ω, ⟨hA, hτ, hω⟩, hA', hω'⟩ := ((hlow μ hμ).and (Hup M hM hrot μ hμ)).exists
      have := ae_neBot.2 hτ
      obtain ⟨x, hx, hx'⟩ := (hω.and hω').exists
      have := EReal.coe_le_coe_iff.1 (hx.trans (le_trans liminf_le_limsup hx'))
      linarith
    have hmpos : 0 < m := (mul_pos hg (by linarith)).trans_le hmε
    have hμpos (q : ℝ) (hq : 1 < q) (hq' : q ≤ pstar / 2) : 0 < μe q :=
      (mul_pos hmpos (sub_pos.2 hq)).trans_le (hchord q hq hq')
    refine ⟨fun p ↦ μe (p / 2) + p * γ / 2, μe, hξ, hμe, m, hm, fun μ hμ ↦ ?_, hmε, hmle, ?_, hμpos,
      fun p hp hp' ↦ ?_, fun p' hp1 hp2 e' he' ↦ ⟨?_, ?_⟩⟩
    · filter_upwards [hlow μ hμ, Hup M hM hrot μ hμ] with ω ⟨hA, hτ, hω⟩ ⟨_, hω'⟩
      obtain ⟨⟨L1, L2, L3⟩, -⟩ := Lower.dimensions_of_ae_le hA hτ hm0 hω
      obtain ⟨U1, U2, U3, -⟩ := upper_dimensions_of_ae_le hA hτ hhi0 hhid hω'
      have hchain {ν : Measure (Vec d)} (h1 : ∀ᵐ x ∂ν, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim ν x)
          (h2 : ∀ᵐ x ∂ν, upperLocalDim ν x ≤ hi) : ∀ᵐ x ∂ν, lo ≤ (d : ℝ) - m ∧
            (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim ν x ∧ lowerLocalDim ν x ≤ upperLocalDim ν x ∧
            upperLocalDim ν x ≤ hi := by
        filter_upwards [h1, h2] with x h1 h2 using ⟨hlo, h1, liminf_le_limsup, h2⟩
      have hdims {ν : Measure (Vec d)} [IsFiniteMeasure ν] (hν : ν ≠ 0)
          (h1 : ∀ᵐ x ∂ν, (((d : ℝ) - m : ℝ) : EReal) ≤ lowerLocalDim ν x)
          (h2 : ∀ᵐ x ∂ν, upperLocalDim ν x ≤ hi) : dimsIn ν hν lo hi := fun D hD ↦
        have := dimensions_mem_of_ae hν hm0 hhi0 h1 h2 D hD
        ⟨(EReal.coe_le_coe_iff.2 hlo).trans this.1, this.2⟩
      exact ⟨hA, hchain L1 U1, hchain L2 U2, fun ξ hξ ↦ hchain (L3 ξ hξ) (U3 ξ hξ), ⟨hτ, hdims hτ L1 U1⟩,
        fun hne _ ↦ hdims hne L2 U2, fun ξ hξ hne ↦ hdims hne (L3 ξ hξ) (U3 ξ hξ)⟩
    · have hT : Tendsto (fun p : ℝ ↦ p / 2) (𝓝[>] 2) (𝓝[>] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun p : ℝ ↦ p / 2) (𝓝 2) (𝓝 (2 / 2)) := (continuous_id.div_const 2).tendsto 2
          rw [div_self two_ne_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact Set.mem_Ioi.2 (by linarith [Set.mem_Ioi.1 hp])
      refine (((hm.comp hT).div_const 2).const_add (γ / 2)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : p - 2 ≠ 0 := (sub_pos.2 (Set.mem_Ioi.1 hp)).ne'
      have hp'' : p / 2 - 1 ≠ 0 := by
        have := Set.mem_Ioi.1 hp
        linarith [sub_pos.2 this]
      simp only [Function.comp_apply, div_self (two_ne_zero (α := ℝ)), h1]
      field_simp
      ring
    · linarith [hμpos (p / 2) (by linarith) (by linarith)]
    · obtain ⟨μ, hμ⟩ := (Hb γ hγ hle₂ M hM hrot).1 0
      have hq : 3 / 4 ≤ q := by
        have : ε / (10 * (2 * (d : ℝ) + 1)) ≤ ε := div_le_self hε.le (by linarith)
        simp only [q]
        linarith
      have hp0 : 0 < p' / 2 := by linarith
      obtain ⟨C1, HC⟩ := Hrate (p' / 2) hp0 (by linarith : q ≤ p' / 2) (by linarith)
      exact Hc γ hγ hle₃ M hM hrot μ hμ p' (by linarith) hp2 hp0 C1 _ (HC M hM hrot μ hμ) e' he'
    · exact sub_lt_self _ (mul_pos (mul_pos hg (by linarith)) (by linarith))

end ScalarMultifractal.Dimension.Upper
