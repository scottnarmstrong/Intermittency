module

public import SpontaneousStochasticity.Interfaces.Energygood
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Energy.StationaryAverage
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Credit.Discharge.BlockInterfaces1
import SpontaneousStochasticity.Energy.ActualAverage
import SpontaneousStochasticity.Energy.BadBudget
import SpontaneousStochasticity.Energy.CrudeMoments
import SpontaneousStochasticity.Energy.CubeComparison
import SpontaneousStochasticity.Energy.GoodCells
import SpontaneousStochasticity.Energy.GoodFlux
import SpontaneousStochasticity.Energy.GoodLower
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.Energy.MollifiedResidual
import SpontaneousStochasticity.Energy.MomentArithmetic
import SpontaneousStochasticity.Energy.MomentAssembly
import SpontaneousStochasticity.Energy.OmittedCrude
import SpontaneousStochasticity.Energy.SignedCoefficient
import SpontaneousStochasticity.Energy.SpatialMoments
import SpontaneousStochasticity.Energy.TopMoments
import SpontaneousStochasticity.Energy.UpperDerivative
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Blocks.ValueMoments

/-! # The two ensemble inequalities for the omitted block -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 MeasureTheory FractionalNecas
open Algsuperdiff.Section4.Support Radial Grad CoarseObservables
open Interfaces.Energy Interfaces.Energygood Interfaces.Compare
open scoped ENNReal

/-- For the fixed radial kernel of sections/05-contraction.tex:104,
the two order-64 inequalities use the same affine mollified stationary
average, with one good event for both orientations. -/
theorem block_named_moment_inequalities
    (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζr : ∀ {x y}, euclideanNorm x = euclideanNorm y → ζ x = ζ y)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : (∫ x, ζ x) = 1) :
    ∃ η₀ C₁ C₂ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ cstar : ℝ, 0 < cstar →
      ∃ γ₀ K₁ K₂ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K₁ ∧ 0 < K₂ ∧
        ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
        IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let h := Blocks.blockWidth c1 γ
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let κ := fun ω x => Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
        let good := blockGoodEvent P hP ν m h h0 (comparisonRadius hd) η
        let E := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
          (P.toMeasure goodᶜ).toReal ^ (1 / 256 : ℝ)
        ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
        ∀ F : Bool → ShellGradientL2 P,
        (∀ adjoint, IsShellStationaryGradient P
          (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e (F adjoint)) →
        ∀ adjoint : Bool,
        let D := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ m))
          (blockGradientRealization e (F adjoint) ω)
        let k := fun x : EuclideanSpace ℝ (Fin d) => radialMollifier ζ m (-x.ofLp)
        let G := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e) +
          blockStationaryAverage hP k (F adjoint)
        MemLp D 64 P.toMeasure ∧ MemLp (⇑G) 64 P.toMeasure ∧
            (eLpNorm G 64 P.toMeasure).toReal ≤
              C₁ * (1 + η * (eLpNorm D 64 P.toMeasure).toReal) + K₁ * E ∧
            (eLpNorm D 64 P.toMeasure).toReal ≤
              C₂ * ((eLpNorm G 64 P.toMeasure).toReal + η * (eLpNorm D 64 P.toMeasure).toReal) + K₂ * E := by
  obtain ⟨ψ, hψ⟩ := exists_block_clipping_bump
  obtain ⟨η₀, T, L, hη₀, hη₀₁, hT, hL, Hcells⟩ := block_good_cells_cond
    Energygood.blockEventStmt_holds Energygood.blockLocalStmt_holds
    Energygood.blockGoodIStmt_holds Energygood.blockOscStmt_holds d
  obtain ⟨Cr, hCr, Hr⟩ := block_good_flux d hd ζ hζ hζc hζn hζr hζs hζmass
  obtain ⟨C₂, hC₂, Hlo⟩ := block_good_lower_spatial d hd ζ hζ hζc hζn hζr hζs hζmass T L hT hL.le
  obtain ⟨Cc, hCc, Hcrude⟩ := block_omitted_crude d ζ hζ hζc hζs
  obtain ⟨Cz, hCz, Hinv⟩ := block_mollified_residual_inverse d hd
  let Bc := Cr * (1 + L)
  let C₁ := Cz * (1 + Bc)
  have hBc : 0 < Bc := mul_pos hCr (by linarith only [hL])
  refine ⟨η₀, C₁, C₂, hη₀, hη₀₁, mul_pos hCz (by linarith only [hBc]), hC₂, ?_⟩
  intro cstar hcstar
  obtain ⟨gA, KA, hgA, hgA32, hKA, HA⟩ := block_crude_amplitude_moments d hd cstar hcstar
  obtain ⟨gT, KT, hgT, _, hKT, HT⟩ := block_top_energy d cstar hcstar
  obtain ⟨gI, hgI, _, HI⟩ := Hinv cstar hcstar ψ hψ
  let K := max KA KT
  let Cbad := Cc * K ^ 3
  have hK : 0 < K := hKA.trans_le (le_max_left _ _)
  have hCb : 0 < Cbad := mul_pos hCc (pow_pos hK _)
  refine ⟨min gA (min gT gI), 2 * Cz * Cbad, KT, lt_min hgA (lt_min hgT hgI),
    (min_le_left _ _).trans hgA32, by positivity, hKT, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact η hη htol h σ κ good E e he F hF adjoint D k G
  let μ := P.toMeasure
  let n := m + h
  let W := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hE : 0 ≤ E := mul_nonneg hW (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hνσ : 0 ≤ ν.1 / σ := div_nonneg ν.2.le hσ.le
  have hγ32 : γ ≤ 1 / 32 := hsmall.trans ((min_le_left _ _).trans hgA32)
  have hh : 4 ≤ h := hact.2.2.2.1
  have hh₀ : 1 ≤ h0 := hact.2.2.2.2.1
  have hh₄ : 4 * h0 ≤ h := hact.2.2.2.2.2
  have hcb : IsComparisonBlock γ c1 h0 := ⟨hγ, hγ32, hact.2.1, hact.2.2.1, hh, hh₀, hh₄⟩
  have hclass : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ n) :=
    Composite.composite_band_isStationarySkewField hP m (m + h0) n
      (by omega) (by dsimp only [n]; omega) false
  let κs := fun ω x => comparisonOrient adjoint (κ ω x)
  obtain ⟨hκs, hsign⟩ := block_skew_orient hclass ν.1 adjoint
  have haEq : (fun ω x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x)) =
      (fun ω x => ν.1 • (1 : Mat d) + κs ω x) :=
    funext fun ω => funext (hsign ω)
  have hFs : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κs ω 0) e (F adjoint) := by
    have H := hF adjoint
    rw [show (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) =
      (fun ω => ν.1 • (1 : Mat d) + κs ω 0) from funext (fun ω => hsign ω 0)] at H
    exact H
  have hmem : κ ∈ blockSkewChoices d m h h0 := Set.mem_insert _ _
  have ⟨hTopF, hTopFt⟩ := HT γ hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    P hP ν m c1 h0 hact κ hmem e he 0 (F false) (F true) (hF false) (hF true)
  let g := blockGradientRealization e (F adjoint)
  let Dt := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (g ω)
  let Ds := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))) (g ω)
  have hT256 : MemLp Dt 256 μ ∧ eLpNorm Dt 256 μ ≤ ENNReal.ofReal KT := by
    cases adjoint
    · exact hTopF
    · exact hTopFt
  have hT64 : MemLp Dt 64 μ := hT256.1.mono_exponent (by norm_num)
  have hD64 : MemLp D 64 μ := by
    have H := block_energy_apriori_moment (P := P) (γ := γ) (cstar := cstar) hP
      ν.1 σ e 0 (F adjoint) (r := (m : ℝ)) (s := (n : ℝ)) (by
        exact_mod_cast (show m ≤ n by dsimp only [n]; omega))
    simp only [Real.rpow_intCast] at H
    exact memLp_iff.mpr (H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT64.eLpNorm_lt_top))
  have hDs := block_energy_integer_moment (P := P) (γ := γ) (cstar := cstar) hP
    ν.1 σ hνσ e (F adjoint) 0 m (m + 3) (by omega)
  have hDs64 : MemLp Ds 64 μ := memLp_iff.mpr (hDs.trans_lt hD64.eLpNorm_lt_top)
  let Φ := shellSkewFlux ν.1 κs (fun ω => HilbertVec.ofVec e + F adjoint ω)
  let hΦ := block_true_flux_memLp_two hP hκs ν.1 σ ν.2 hσ e (F adjoint) n hT64
  let J := blockStationaryAverage hP k (hΦ.toLp Φ)
  let A := fun ω x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x)
  let B := Blocks.normalizedUpperBlock P hP ν m h h0
  let Bt := clippedComparisonSkew hd ψ B
  let R := fun ω => σ⁻¹ • J ω -
    (G ω + matToHilbertOperator d (comparisonOrient adjoint (B ω 0)) (G ω))
  let S := fun ω => matToHilbertOperator d
    (comparisonOrient adjoint (B ω 0) - comparisonOrient adjoint (Bt ω 0)) (G ω)
  obtain ⟨hk, hGo, hJo, hGs⟩ := block_mollified_actual_average hP hκs ν.1 σ ν.2 hσ e (F adjoint) m n hT64
    hζ.continuous hζc hζn hζr hζs hζmass
  have hJ' : ∀ᵐ ω ∂μ, J ω =
      ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (matVecMul (A ω y) (g ω y)) := by
    change (∀ᵐ ω ∂μ, J ω =
      ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec
        (matVecMul ((fun ω x => ν.1 • (1 : Mat d) + κs ω x) ω y) (g ω y))) at hJo
    change ∀ᵐ ω ∂μ, J ω =
      ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec
        (matVecMul ((fun ω x => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω x)) ω y) (g ω y))
    rw [haEq]
    exact hJo
  obtain ⟨hgood, hpot, hgoodpot⟩ := Hcells hγ hγ32 P hP ν m c1 h0 hact η hη htol e he F hF
  let a : ShellSequence d → TriadicCoeffFamily d := fun ω => if adjoint then
    Tiling.tilingTransposeFamily (Composite.composite_neutralBlockFamily ν m h h0 ω)
    else Composite.composite_neutralBlockFamily ν m h h0 ω
  let X := fun ω => 1 + matrixFrobeniusNorm (comparisonOrient adjoint (B ω 0))
  let Y := fun ω => Real.sqrt (relativeCoarseEllipticity (originCube d n) (a ω) (1 / 32)
    (effectiveDiffusivity P hP m ν))
  obtain ⟨hX, hXn, hY, hYn⟩ := HA hγ (hsmall.trans (min_le_left _ _)) P hP ν m c1 h0 hact adjoint
  have hcrude : ∀ᵐ ω ∂μ, ‖G ω‖ + ‖R ω‖ + ‖S ω‖ ≤ (Cc * W) * (X ω * Y ω * Dt ω) := by
    as_aux_lemma =>
      filter_upwards [hpot, hGo, hJ'] with ω hp hgω hjω
      obtain ⟨u, hu⟩ := hp adjoint
      obtain ⟨w, _, hw, hwEq⟩ := hu n (by dsimp only [n]; omega) le_rfl
      have hc := Hcrude P hP ν m h h0 (by omega) hd ψ hψ adjoint ω w hwEq
      change w.grad = g ω at hw
      rw [hw] at hc
      change G ω = _ at hgω
      simp only [R, S, hgω, hjω]
      exact hc.trans_eq (by dsimp only [W, X, Y, Dt]; ring)
  have hmB : Measurable (fun ω => B ω 0) := by
    exact ((Blocks.measurable_finite_increment_eval (m + h0) n (0 : Vec d)).const_smul σ⁻¹)
  have hmBt : Measurable (fun ω => Bt ω 0) := by
    obtain ⟨φ, L', heq, _, hφ⟩ := Compare.comparison_bump_lipschitz hψ
    have hBt : Bt = Compare.clippedUpperBlock P hP ν m h h0 hd φ :=
      Compare.clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd heq
    rw [hBt]
    exact (Compare.clippedUpperBlock_measurable_upper hP ν m h h0 hd hφ.continuous 0).mono
      (Algsuperdiff.Section3.Cutoff.shellIndexSigma_le_borel _) le_rfl
  have hor (V : ShellSequence d → Mat d) (hV : Measurable V) :
      Measurable (fun ω => comparisonOrient adjoint (V ω)) := by
    cases adjoint
    · exact hV
    · apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact measurable_pi_iff.mp (measurable_pi_iff.mp hV j) i
  have happly : Continuous (fun z : (HilbertVec d →L[ℝ] HilbertVec d) × HilbertVec d => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hRG : AEStronglyMeasurable R μ :=
    ((Lp.aestronglyMeasurable J).const_smul σ⁻¹).sub
      ((Lp.aestronglyMeasurable G).add
        (happly.comp_aestronglyMeasurable₂
          (measurable_matToHilbertOperator (hor _ hmB)).aestronglyMeasurable
          (Lp.aestronglyMeasurable G)))
  have hSG : AEStronglyMeasurable S μ :=
    happly.comp_aestronglyMeasurable₂
      (measurable_matToHilbertOperator ((hor _ hmB).sub (hor _ hmBt))).aestronglyMeasurable
      (Lp.aestronglyMeasurable G)
  have hbR : ∀ᵐ ω ∂μ, ω ∈ goodᶜ → ‖R ω‖ ≤ (Cc * W) * (X ω * Y ω * Dt ω) := by
    filter_upwards [hcrude] with ω hw _
    exact ((le_add_of_nonneg_left (norm_nonneg (G ω))).trans
      (le_add_of_nonneg_right (norm_nonneg (S ω)))).trans hw
  have hbS : ∀ᵐ ω ∂μ, ω ∈ goodᶜ → ‖S ω‖ ≤ (Cc * W) * (X ω * Y ω * Dt ω) := by
    filter_upwards [hcrude] with ω hw _
    exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg (G ω)) (norm_nonneg (R ω)))).trans hw
  have hXK := hXn.trans (ENNReal.ofReal_le_ofReal (le_max_left KA KT))
  have hYK := hYn.trans (ENNReal.ofReal_le_ofReal (le_max_left KA KT))
  have hTK := hT256.2.trans (ENNReal.ofReal_le_ofReal (le_max_right KA KT))
  have hRb := (block_bad_upper_cost hgood.compl hRG hX hY hT256.1 hCc.le hK.le hW hXK hYK hTK hbR).2
  have hSb := (block_bad_upper_cost hgood.compl hSG hX hY hT256.1 hCc.le hK.le hW hXK hYK hTK hbS).2
  have hSg : ∀ᵐ ω ∂μ, ω ∈ good → ‖S ω‖ ≤ (0 : ℝ) := by
    exact ae_of_all _ fun ω hω => by
      have hh := block_clipping_eq_on_good hP ν m h h0 hd hψ hω adjoint
      change comparisonOrient adjoint (Bt ω 0) = comparisonOrient adjoint (B ω 0) at hh
      change ‖matToHilbertOperator d
        (comparisonOrient adjoint (B ω 0) - comparisonOrient adjoint (Bt ω 0)) (G ω)‖ ≤ 0
      rw [hh, sub_self, map_zero, zero_apply, norm_zero]
  have hRg : ∀ᵐ ω ∂μ, ω ∈ good → ‖R ω‖ ≤ (Bc * η) * Ds ω := by
    as_aux_lemma =>
      filter_upwards [hgoodpot, hGo, hJ'] with ω hpot' hgω hjω hω
      obtain ⟨hreg, hpot'⟩ := hpot' hω
      obtain ⟨u, hu⟩ := hpot' adjoint
      obtain ⟨_, _, _, w, _, hw, _, hosc, _⟩ := hu m le_rfl (by omega)
      obtain ⟨he₁, hdef₁, _, v, _, hv, hsol, _, hload⟩ := hu (m + 1) (by omega) (by omega)
      obtain ⟨_, _, _, wstar, _, hws, _, _, _⟩ := hu (m + 3) (by omega) le_rfl
      have hosc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hosc
      rw [ENNReal.toReal_ofReal (mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-m))
        (normalizedL2On_nonneg _ _)), ENNReal.toReal_ofReal (by
        exact mul_nonneg hL.le (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)))] at hosc'
      rw [← hws] at hosc' hload
      have hr := Hr P hP ⟨hγ, hγ32⟩ ν m h h0 (by omega) (by omega) ⟨ω, hreg⟩ adjoint
        w v wstar (hw.trans hws.symm) (hv.trans hws.symm)
        hη ((htol.trans hη₀₁)) hL.le he₁ hdef₁ hω.2.1 hosc' hsol hload
      rw [hws] at hr
      change G ω = ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (g ω y) at hgω
      change ‖σ⁻¹ • J ω - (G ω + matToHilbertOperator d (comparisonOrient adjoint (B ω 0)) (G ω))‖ ≤ _
      rw [hgω, hjω]
      exact hr.trans_eq (by dsimp only [Bc, Ds, g]; ring)
  let H := (Bc * η) • Ds
  have hH : MemLp H 64 μ := hDs64.const_smul _
  have ⟨hR64, hRn⟩ := block_moment_good_bad hgood hRG hH hRg ENNReal.ofReal_lt_top hRb
  have ⟨hS64, hSn⟩ := block_moment_good_bad hgood hSG
    (MemLp.zero : MemLp (0 : ShellSequence d → ℝ) 64 μ) hSg ENNReal.ofReal_lt_top hSb
  rw [eLpNorm_zero, zero_add] at hSn
  have hRn' : eLpNorm R 64 μ ≤ ENNReal.ofReal (Bc * η) * eLpNorm D 64 μ + ENNReal.ofReal (Cbad * E) := by
    change _ ≤ eLpNorm H 64 μ + ENNReal.ofReal (Cbad * E) at hRn
    dsimp only [H] at hRn
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hBc.le hη.le)] at hRn
    exact hRn.trans (by gcongr)
  have hγinv : γ ≤ gI := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hInvG : MemLp (⇑G) 64 μ ∧ eLpNorm G 64 μ ≤ ENNReal.ofReal Cz *
      (1 + eLpNorm R 64 μ + eLpNorm S 64 μ) := by
    exact HI (γ := γ) (c1 := c1) hγ hγinv P hP ν m h0 hcb adjoint e he
      (κ := κs) hκs (F adjoint) hFs hT64 (k := k) hk hR64 hS64
  obtain ⟨hG64, hGn⟩ := hInvG
  refine ⟨hD64, hG64, ?_, ?_⟩
  · exact block_upper_moment_arithmetic hD64.eLpNorm_ne_top
      hR64.eLpNorm_ne_top hS64.eLpNorm_ne_top hCz.le hBc.le hCb.le hη.le hE hGn hRn' hSn
  let r := (3 : ℝ) ^ (m + 2)
  let V := openCube (0 : Vec d) r
  let ρ := necasCubeMeasure (0 : Vec d) r
  let M := fun ω => normalizedL2On V (fun x => ‖shellRealization (⇑G) ω x‖)
  have hr : 0 < r := by dsimp only [r]; positivity
  obtain ⟨hM64, hMn⟩ := block_stationary_spatial_l2_moment hP (Lp.stronglyMeasurable G).measurable hG64 0 hr
  have hvol : volume V < ∞ := by
    change volume (openCube (0 : Vec d) r) < ∞
    rw [Classical.volume_openCube_side 0 hr]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure ρ := by
    dsimp only [ρ]
    rw [necas_cube_measure_eq_restrict 0 hr]
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  have hGsp := ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable G).measurable (Lp.memLp G) ρ
  have hLo : ∀ᵐ ω ∂μ, ω ∈ good → D ω ≤ C₂ * (M ω + η * Ds ω) := by
    as_aux_lemma =>
      filter_upwards [hgoodpot, hGs, hGsp] with ω hpot' hGe hG₂ hω
      obtain ⟨hreg, hpot'⟩ := hpot' hω
      obtain ⟨u, hu⟩ := hpot' adjoint
      obtain ⟨_, _, hEll, v, hv, hvg, hsol₂, _, hload₂⟩ := hu (m + 2) (by omega) (by omega)
      obtain ⟨he₃, hdef₃, _, w, hw, hwg, hsol₃, _, hload₃⟩ := hu (m + 3) (by omega) le_rfl
      have hGe' : shellRealization (⇑G) ω =ᵐ[ρ]
          fun x => ∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec (w.grad y) := by
        dsimp only [ρ]
        rw [necas_cube_measure_eq_restrict 0 hr, hwg]
        exact hGe.filter_mono ((Measure.ae_smul_measure_le _).trans (ae_mono Measure.restrict_le_self))
      obtain ⟨hB, _, _⟩ := block_upper_derivative_readout P hP ν m h h0 ω adjoint hω.2.1
      rw [← hwg] at hload₂ hload₃
      have hlow := Hlo P hP ⟨hγ, hγ32⟩ ν m h h0 ⟨ω, hreg⟩ adjoint v w
        (hv.trans hw.symm) (hvg.trans hwg.symm) hη (htol.trans hη₀₁) he₃ hdef₃ hEll hB
        hsol₂ hsol₃ hload₂ hload₃ (hG₂.ae_eq hGe')
      have hM : normalizedL2On V (fun x => ‖∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec (w.grad y)‖) = M ω := by
        have hN := block_normalizedL2On_eq_eLpNorm 0 hr (hG₂.ae_eq hGe')
        have hO := block_normalizedL2On_eq_eLpNorm 0 hr hG₂
        rw [eLpNorm_congr_ae hGe'.symm, ← hO] at hN
        have he := congrArg ENNReal.toReal hN
        simpa only [ENNReal.toReal_ofReal (normalizedL2On_nonneg _ _)] using he
      rw [hM, hwg] at hlow
      exact hlow
  have hDpos : ∀ᵐ ω ∂μ, 0 ≤ D ω :=
    ae_of_all _ fun _ => mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hVolCmp : ∀ᵐ ω ∂μ, ω ∈ goodᶜ → ‖D ω‖ ≤ (3 : ℝ) ^ ((h : ℝ) * (d : ℝ) / 2) * Dt ω := by
    as_aux_lemma =>
      filter_upwards [hpot, hDpos] with ω hp hDω _
      obtain ⟨_, hu⟩ := hp adjoint
      obtain ⟨w, _, hw, _⟩ := hu n (by dsimp only [n]; omega) le_rfl
      change w.grad = g ω at hw
      have hg : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2
          (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ n))) :=
        (HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2
      have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
      rw [Real.norm_of_nonneg hDω]
      have hB := block_energy_le_of_scale_le (0 : Vec d) ν.1 σ (g ω)
        (r := (m : ℝ)) (s := (n : ℝ)) (by exact_mod_cast (show m ≤ n by dsimp only [n]; omega))
      simp only [Real.rpow_intCast] at hB
      rw [show (n : ℝ) - m = (h : ℝ) by dsimp only [n]; push_cast; ring] at hB
      rw [hw] at hi
      exact hB hi
  have hT128 := hT256.1.mono_exponent (show (128 : ℝ≥0∞) ≤ 256 by norm_num)
  have hT128n := (eLpNorm_le_eLpNorm_of_exponent_le (f := Dt) (μ := μ)
    (show (128 : ℝ≥0∞) ≤ 256 by norm_num)).trans hT256.2
  have hDb := (block_bad_lower_cost hgood.compl hD64.aestronglyMeasurable hT128
    (Real.rpow_nonneg (by norm_num) _) hVolCmp).trans (block_bad_lower_relax goodᶜ d (by omega) hT128n)
  have hlow := block_lower_moment_good_bad hgood hD64 hM64 hDs64 hC₂.le hη.le hDpos hLo
    ENNReal.ofReal_lt_top hDb
  exact block_lower_moment_arithmetic hD64.eLpNorm_ne_top hG64.eLpNorm_ne_top hDs hMn
    hC₂.le hη.le hKT.le hE hlow

/-- The order-64 upper inequality for the mollified stationary gradient
(sections/06-rate.tex:240). -/
theorem block_upper_inequality
    (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζr : ∀ {x y}, euclideanNorm x = euclideanNorm y → ζ x = ζ y)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : (∫ x, ζ x) = 1) :
    ∃ η₀ C₁ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < C₁ ∧
      ∀ cstar : ℝ, 0 < cstar →
      ∃ γ₀ K₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K₁ ∧
        ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
        IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let h := Blocks.blockWidth c1 γ
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let κ := fun ω x => Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
        let good := blockGoodEvent P hP ν m h h0 (comparisonRadius hd) η
        let E := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
          (P.toMeasure goodᶜ).toReal ^ (1 / 256 : ℝ)
        ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
        ∀ F : Bool → ShellGradientL2 P,
        (∀ adjoint, IsShellStationaryGradient P
          (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e (F adjoint)) →
        ∀ adjoint : Bool,
        let D := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ m))
          (blockGradientRealization e (F adjoint) ω)
        let k := fun x : EuclideanSpace ℝ (Fin d) => radialMollifier ζ m (-x.ofLp)
        let G := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e) +
          blockStationaryAverage hP k (F adjoint)
        MemLp D 64 P.toMeasure ∧ MemLp (⇑G) 64 P.toMeasure ∧
          (eLpNorm G 64 P.toMeasure).toReal ≤
            C₁ * (1 + η * (eLpNorm D 64 P.toMeasure).toReal) + K₁ * E := by
  obtain ⟨η₀, C₁, C₂, hη₀, hη₀₁, hC₁, hC₂, H⟩ :=
    block_named_moment_inequalities d hd ζ hζ hζc hζn hζr hζs hζmass
  refine ⟨η₀, C₁, hη₀, hη₀₁, hC₁, ?_⟩
  intro cstar hcstar
  obtain ⟨γ₀, K₁, K₂, hγ₀, hγ₀₁, hK₁, hK₂, H'⟩ := H cstar hcstar
  refine ⟨γ₀, K₁, hγ₀, hγ₀₁, hK₁, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact η hη htol h σ κ good E e he F hF adjoint D k G
  obtain ⟨hD, hG, hbounds⟩ := H' hγ hsmall P hP ν m c1 h0 hact η hη htol e he F hF adjoint
  exact ⟨hD, hG, hbounds.1⟩

/-- The order-64 lower inequality for the mollified stationary gradient
(sections/06-rate.tex:257). -/
theorem block_lower_inequality
    (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζr : ∀ {x y}, euclideanNorm x = euclideanNorm y → ζ x = ζ y)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : (∫ x, ζ x) = 1) :
    ∃ η₀ C₂ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < C₂ ∧
      ∀ cstar : ℝ, 0 < cstar →
      ∃ γ₀ K₂ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < K₂ ∧
        ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
        IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
        ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let h := Blocks.blockWidth c1 γ
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let κ := fun ω x => Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
        let good := blockGoodEvent P hP ν m h h0 (comparisonRadius hd) η
        let E := (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
          (P.toMeasure goodᶜ).toReal ^ (1 / 256 : ℝ)
        ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
        ∀ F : Bool → ShellGradientL2 P,
        (∀ adjoint, IsShellStationaryGradient P
          (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e (F adjoint)) →
        ∀ adjoint : Bool,
        let D := fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ m))
          (blockGradientRealization e (F adjoint) ω)
        let k := fun x : EuclideanSpace ℝ (Fin d) => radialMollifier ζ m (-x.ofLp)
        let G := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e) +
          blockStationaryAverage hP k (F adjoint)
        MemLp D 64 P.toMeasure ∧ MemLp (⇑G) 64 P.toMeasure ∧
          (eLpNorm D 64 P.toMeasure).toReal ≤
            C₂ * ((eLpNorm G 64 P.toMeasure).toReal + η * (eLpNorm D 64 P.toMeasure).toReal) + K₂ * E := by
  obtain ⟨η₀, C₁, C₂, hη₀, hη₀₁, hC₁, hC₂, H⟩ :=
    block_named_moment_inequalities d hd ζ hζ hζc hζn hζr hζs hζmass
  refine ⟨η₀, C₂, hη₀, hη₀₁, hC₂, ?_⟩
  intro cstar hcstar
  obtain ⟨γ₀, K₁, K₂, hγ₀, hγ₀₁, hK₁, hK₂, H'⟩ := H cstar hcstar
  refine ⟨γ₀, K₂, hγ₀, hγ₀₁, hK₂, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact η hη htol h σ κ good E e he F hF adjoint D k G
  obtain ⟨hD, hG, hbounds⟩ := H' hγ hsmall P hP ν m c1 h0 hact η hη htol e he F hF adjoint
  exact ⟨hD, hG, hbounds.2⟩

end SpontaneousStochasticity.Energy
