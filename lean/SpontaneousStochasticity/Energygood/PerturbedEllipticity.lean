module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Energygood.LambdaTransfer
import SpontaneousStochasticity.Energygood.SignedDerivative
import SpontaneousStochasticity.Energygood.BaseEllipticity
import SpontaneousStochasticity.Energygood.Local
import SpontaneousStochasticity.Energygood.CutoffAgreement
import SpontaneousStochasticity.Energygood.Coefficient
import SpontaneousStochasticity.Composite.BlockGauges
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity

/-! # Inverse ellipticity of the actual omitted field -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section3.Provider.ErrorComparison Algsuperdiff.Section5.Support
open Interfaces Interfaces.Energygood
open scoped Matrix.Norms.Elementwise

private theorem block_perturbed_lambda_numeric {C L S η g l t r : ℝ}
    (hC : 0 < C) (hL : 0 ≤ L) (hS : 0 < S) (hη : η ≤ 1) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (hlt : t ≤ l) (hlL : S * l ≤ L) (hgη : S⁻¹ * g ≤ η)
    (hr : r ≤ 6 * (1 + C * g * l) ^ (8 / 15 : ℝ) * t) :
    S * r ≤ 6 * (1 + C * L) ^ (8 / 15 : ℝ) * L := by
  have hu : g * l = (S⁻¹ * g) * (S * l) := by field_simp [hS.ne']
  have hb : g * l ≤ L := by
    rw [hu]
    exact (mul_le_mul_of_nonneg_right (hgη.trans hη) (mul_nonneg hS.le hl)).trans
      (by rw [one_mul]; exact hlL)
  have hc : 1 + C * g * l ≤ 1 + C * L := by
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hb hC.le) 1
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + C * g * l) hc
    (by norm_num : (0 : ℝ) ≤ 8 / 15)
  have hs : S * t ≤ L := (mul_le_mul_of_nonneg_left hlt hS.le).trans hlL
  calc
    _ ≤ S * (6 * (1 + C * g * l) ^ (8 / 15 : ℝ) * t) :=
      mul_le_mul_of_nonneg_left hr hS.le
    _ = 6 * (1 + C * g * l) ^ (8 / 15 : ℝ) * (S * t) := by ring
    _ ≤ 6 * (1 + C * g * l) ^ (8 / 15 : ℝ) * L :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hL

private theorem block_local_perturbation_eq {d : ℕ} {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 k : ℤ)
    (hg : 0 < gamma) (hh0 : 0 ≤ h0) (hh : h0 ≤ h) (hk : k ≤ m + 3)
    (ω : OmegaReg d gamma) (adjoint : Bool) {x : Vec d} (hx : x ∈ openCubeSet (originCube d k)) :
    let G := shellIncrement ω.1 (m + h0) (m + h)
    let f := if adjoint then G.negate else G
    Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) +
        Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω.1 x) =
      Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + (blockLocalSkew m ω.1).1 x) + f x := by
  intro G f
  have hsub := openCubeSet_subset_of_mem_descendantsAtScale hk
    (originCube_mem_descendantsAtScale (d := d) hk)
  have hx' := hsub hx
  rw [Composite.composite_openCubeSet_eq, energygood_origin_basePoint] at hx'
  rw [block_omitted_split hg P hP ν m h h0 hh0 hh ω adjoint x,
    blockLocalSkew_eq_retained hg m ω.2 hx']
  let S := effectiveDiffusivity P hP m ν
  let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω.1
  have hval : S.1 • B x = G x := by
    dsimp only [B]
    rw [Blocks.normalizedUpperBlock_eq_shellField, ShellField.scale_apply, smul_smul,
      mul_inv_cancel₀ S.2.ne', one_smul]
  congr 1
  cases adjoint
  · exact hval
  · change S.1 • (B x).transpose = G.negate x
    rw [← Matrix.transpose_smul, hval, ShellField.negate_apply]
    exact G.skew x

/-- At the index of the coarse Poincaré estimate the inverse ellipticity
of the omitted field and its adjoint is bounded on the common good event. -/
theorem block_perturbed_inverse_ellipticity (d : ℕ) [NeZero d] :
    ∃ η0 C : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ 0 < C ∧
    ∀ (gamma cstar : ℝ), 0 < gamma → gamma ≤ 1 / 32 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
    Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 →
    ∀ η : ℝ, 0 < η → η ≤ η0 →
    let h := Blocks.blockWidth c1 gamma
    let σ : ℝ := effectiveDiffusivity P hP m ν
    ∀ᵐ ω ∂P.toMeasure,
      ω ∈ blockGoodEvent P hP ν m h h0
        (Compare.comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension) η →
      ∀ k : ℤ, m ≤ k → k ≤ m + 3 → ∀ adjoint : Bool,
        let K := Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω
        let b := Blocksetup.blockCenteredCoeffFamily ν 0 K (Blocks.retainedShellSum_skew _ _ _ ω) adjoint
        σ * (lambdaSq (originCube d k) (1 / 4) (.finite 2) b)⁻¹ ≤ C := by
  by_cases hd : 2 ≤ d
  swap
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intro gamma cstar _ _ P hP ν
    exact (hd (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension).elim
  obtain ⟨η0, L, hη0, hη01, hL, hbase⟩ := blockGoodIStmt_cond d
  obtain ⟨J, hJ, htransfer⟩ := exists_block_lambda_transfer hd
  refine ⟨η0, 6 * (1 + J * L) ^ (8 / 15 : ℝ) * L, hη0, hη01, by positivity, ?_⟩
  intro gamma cstar hg hg32 P hP ν m c1 h0 hact η hη hsmall h σ
  have hh0 : 0 ≤ h0 := by have H := hact.2.2.2.2.1; omega
  have hh : h0 ≤ h := by have H := hact.2.2.2.2.2; omega
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hreg, hbase gamma cstar hg hg32 P hP ν m c1 h0 hact η hη hsmall]
    with ω hω hbase
  intro hgood k hmk hk adjoint K b
  let Q := originCube d k
  let κ := blockLocalSkew m ω
  let a := Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
  let S := effectiveDiffusivity P hP m ν
  let G := shellIncrement ω (m + h0) (m + h)
  let f := if adjoint then G.negate else G
  let A := fun x => Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ.1 x)
  have ha : (a.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] A :=
    Filter.Eventually.of_forall fun x =>
      (block_centeredCoeffFamily_origin_toCoeffField ν κ.1 κ.2 adjoint Q x).trans
        (block_orient_viscosity_add adjoint ν (κ.1 x)).symm
  have hb : (b.coeffOn Q).toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] (fun x => A x + f x) := by
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet Q)] with x hx
    rw [block_centeredCoeffFamily_origin_toCoeffField, ← block_orient_viscosity_add]
    exact block_local_perturbation_eq P hP ν m h h0 k hg hh0 hh hk ⟨ω, hω⟩ adjoint hx
  have hE := (hbase hgood k hmk hk).2 adjoint
  change σ⁻¹ * LambdaSq Q (1 / 32) (.finite 2) a +
    σ * (lambdaSq Q (1 / 32) (.finite 2) a)⁻¹ ≤ L at hE
  have hlL := (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr S.2.le)
    (LambdaSq_nonneg Q a (by norm_num) (by norm_num)))).trans hE
  have hl := lambdaSq_pos Q a (s := 1 / 32) (q := .finite 2) (by norm_num) (by norm_num)
  have hlt : (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹ ≤ (lambdaSq Q (1 / 32) (.finite 2) a)⁻¹ :=
    inv_anti₀ hl (lambdaSq_mono Q a (by norm_num) (by norm_num) (by norm_num))
  have hgη : σ⁻¹ * (cubeUnitCube Q f).gradientW1Infinity ≤ η := by
    refine (block_signed_perturbation_bound S G adjoint hk).trans ?_
    have hderiv := hgood.2.1
    rwa [Blocks.upperBlockDerivativeSize, Blocks.normalizedUpperBlock_eq_shellField] at hderiv
  have hg0 : 0 ≤ (cubeUnitCube Q f).gradientW1Infinity :=
    ENNReal.toReal_nonneg.trans (le_max_left _ _)
  exact block_perturbed_lambda_numeric hJ hL.le S.2 (hsmall.trans hη01) hg0
    (inv_nonneg.mpr hl.le) hlt hlL hgη (htransfer k a b A f ha hb)

end SpontaneousStochasticity.Energygood
