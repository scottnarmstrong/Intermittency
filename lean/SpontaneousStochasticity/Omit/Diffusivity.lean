module

public import SpontaneousStochasticity.Interfaces.Omit
import SpontaneousStochasticity.Omit.BlockResidual
import SpontaneousStochasticity.Omit.ClippingTail
import SpontaneousStochasticity.Omit.DiffusivityBox
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.ClassAdmission
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Fixed.Membership
import Algsuperdiff.Section3.Cutoff.ShellIndependence

/-! # The omitted field and clipped field have close diffusivities -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Omit Interfaces.Blocksetup Interfaces.Energy
open Blocks Grad Diffstat CoarseObservables EuclideanProjection
open scoped ENNReal

private theorem omission_regime_ceiling (Creg : ℝ) (hCreg : 1 ≤ Creg) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ ∀ {g}, 0 < g → g ≤ r → IsContractionRegime g Creg := by
  let r := min (1 / 1024 : ℝ) ((1 / (8 * Creg)) ^ (2 : ℕ))
  have hC : 0 < Creg := zero_lt_one.trans_le hCreg
  refine ⟨r, lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num), ?_⟩
  intro g hg hgr
  have hsmall := hgr.trans (min_le_left _ _)
  have hsqrt := (Real.sqrt_le_sqrt (hgr.trans (min_le_right _ _))).trans_eq
    (Real.sqrt_sq (by positivity : 0 ≤ 1 / (8 * Creg)))
  have hb : Creg * Real.sqrt g ≤ 1 / 8 := by
    calc
      _ ≤ Creg * (1 / (8 * Creg)) := mul_le_mul_of_nonneg_left hsqrt hC.le
      _ = _ := by field_simp
  exact ⟨hg, hCreg, by linarith only [hb, hsmall], by linarith only [hsmall]⟩

/-- The first conclusion of the omission lemma, sections/05-contraction.tex:179–180.
Uses `e.contraction.energy`, `l.block.holder` (ellipticity),
and `e.cg.poincare`. -/
theorem omissionDiffusivityStmt_cond : omissionDiffusivityStmt := by
  unfold omissionDiffusivityStmt omissionBlockEstimate
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH Chom hCreg hconstants hChom K ψ hψ
  have hCreg₁ : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hCreg
    exact h
  have hK : 1 ≤ K := hCreg₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨r, hr, _, hreg⟩ := omission_regime_ceiling Creg hCreg₁
  obtain ⟨C, hC, hres⟩ := exists_omission_block_residual
    d cstar hd hcstar Creg K1 cH Chom hCreg hconstants hChom
  obtain ⟨A₁, c, _α, _C, gf, _Cp, _nd, _, _, hgf, hgf₃₂, hfixed⟩ :=
    Fixed.fixedCutoffIStmt_holds d cstar hcstar
  let Cinv := 2 * ((4 / 3) * ‖euclideanGradientProjection64 hd‖) + 1
  let C5 := max 1 (2 * C * Cinv)
  refine ⟨C5, le_max_left _ _, ?_⟩
  intro c1 eps hc1 hc1K heps heps₂
  have hc1le := hc1K.trans (inv_le_one_of_one_le₀ hK)
  obtain ⟨gres, hgres, _, hres⟩ := hres eps ⟨heps, heps₂⟩
  obtain ⟨gclip, hgclip, _, hclip⟩ := exists_omission_clipping_tail d cstar hcstar hd eps heps
  let g := min r (min gf (min gres gclip))
  have hg : 0 < g := lt_min hr (lt_min hgf (lt_min hgres hgclip))
  have hg32 : g ≤ 1 / 32 := (min_le_right r _).trans ((min_le_left gf _).trans hgf₃₂)
  have hrg := hreg hg (min_le_left r _)
  refine ⟨g, hg, hg32, hrg.2.2.1, hrg.2.2.2, ?_⟩
  intro γ hγ hsmall P hP ν m hactive h h₀ hh hh₀ hquarter κt hκtEq
  have hgparts : γ ≤ r ∧ γ ≤ gf ∧ γ ≤ gres ∧ γ ≤ gclip := by
    simpa only [g, le_min_iff] using hsmall
  have h4 : 4 * h₀ ≤ h := by
    exact_mod_cast (show 4 * (h₀ : ℝ) ≤ (h : ℝ) by linarith)
  have hlt : h₀ < h := by omega
  have hblock : IsActiveEnergyBlock γ cstar ν K⁻¹ m c1 h₀ :=
    ⟨⟨hγ, hcstar, hactive⟩, hc1, hc1K, hh, hh₀, h4⟩
  let κ : ShellSequence d → Vec d → Mat d :=
    fun ω x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
  let ρ := Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)
  have hκ : IsStationarySkewField P κ ρ :=
    Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
  let φ : ℝ → ℝ := fun t => ψ (max t 0)
  obtain ⟨hφeq, hφ⟩ := Compare.comparison_bump_extension hψ
  have hφcont : Continuous φ := hφ.continuous
  have hφrng : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    by
      intro t ht
      rw [show φ t = ψ t from hφeq ht]
      exact hψ.2.1 t ht
  have hφzero : ∀ t ≥ 1, φ t = 0 :=
    fun t ht => (hφeq (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  have hφone : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), φ t = 1 :=
    fun t ht => (hφeq ht.1).trans (hψ.2.2.1 t ht)
  let σ : ℝ := effectiveDiffusivity P hP m ν
  have hclipEq := Compare.clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h₀ hd hφeq
  have hκt : ∀ ω x, κt ω x = σ • Compare.clippedUpperBlock P hP ν m h h₀ hd φ ω x := by
    intro ω x
    exact (hκtEq ω x).trans (congrArg (fun B => σ • B ω x) hclipEq)
  have hkEq : κt = fun ω x => σ • Compare.clippedUpperBlock P hP ν m h h₀ hd φ ω x :=
    funext fun ω => funext (hκt ω)
  have hktr : IsStationarySkewField P κt ρ := by
    rw [hkEq]
    exact Compare.clippedUpperBlock_isStationarySkewField hP ν m h h₀ hlt hd hφcont hφrng hφzero σ
  refine ⟨ρ, ρ, hκ, hktr, ?_⟩
  let e : Vec d := Pi.single ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
  have he : vecNormSq e = 1 := by simp [vecNormSq, e, vecDot_single_left]
  have heH : ‖HilbertVec.ofVec e‖ = 1 := by
    have hs : ‖HilbertVec.ofVec e‖ ^ 2 = 1 :=
      (HilbertVec.norm_sq_eq_vecDot _).trans he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs)
  let F := stationaryCorrection hP hκ ν e
  have hF := stationaryCorrection_spec hP hκ ν e
  let n₁ := m + omissionFirstWidth Chom eps
  obtain ⟨J, hJ, hJorth, hR, hRnorm, hG, hGnorm⟩ := hres γ hgparts.2.2.1
    (hreg hγ hgparts.1) P hP ν m c1 hblock hκ e heH
  let I := {k : ℤ | k ≤ m ∨ m + h₀ < k ∧ k ≤ m + h}
  let G : {x : MeasurableSpace (ShellSequence d) // x ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma I, shellIndexSigma_le_borel I⟩
  have hfield : Interfaces.Fixed.isFixedCutoffField γ m (m + h) κ G := by
    refine ⟨false, Or.inr ⟨c1, hc1, hc1le, hh, rfl, h₀, hh₀, h4,
      Or.inl ⟨rfl, ?_⟩⟩⟩
    simp [κ]
  have hJmean : (∫ ω, J ω ∂P.toMeasure) =
      shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) • HilbertVec.ofVec e := by
    have hmean := ((hfixed γ hγ hgparts.2.1 P hP ν m (m + h) κ G hfield).2 hκ e he F hF).2.2.1
    refine (integral_congr_ae (hJ.trans (ae_of_all _ fun ω => ?_))).trans hmean
    exact (congrArg HilbertVec.ofVec (shellSkewFlux_toVec ν κ (fun ω => HilbertVec.ofVec e + F ω) ω))
  obtain ⟨hY, hYnorm⟩ := hclip γ hγ hgparts.2.2.2 P hP ν m c1 hc1 hc1le h₀ hh₀ hh
    hquarter φ hφcont hφrng hφone
  let δ := eps * Real.sqrt γ
  have hδ : 0 ≤ δ := mul_nonneg heps.le (Real.sqrt_nonneg _)
  have hb : eLpNorm (omissionBoxResidual hP ν m h h₀ n₁ e F J) 8 P.toMeasure +
      eLpNorm (fun ω => matrixFrobeniusNorm
        (Compare.clippedUpperBlock P hP ν m h h₀ hd φ ω 0 - normalizedUpperBlock P hP ν m h h₀ ω 0))
        16 P.toMeasure *
        eLpNorm (fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n₁ F ω) 16 P.toMeasure ≤
          ENNReal.ofReal (2 * C * δ) := by
    refine (add_le_add hRnorm (mul_le_mul' hYnorm hGnorm)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [δ]
    ring
  have h := omission_diffusivity_from_box hP ν m h h₀ n₁ e heH F J hF.1 hJorth
    _ hJmean hd hφcont hφrng hφzero hktr hκt hR hY hG (2 * C * δ) (by positivity) hb
  change _ ≤ C5 * eps * Real.sqrt γ * σ
  refine h.trans ?_
  calc
    _ = (2 * C * Cinv) * δ * σ := by dsimp only [Cinv]; ring
    _ ≤ C5 * δ * σ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
        (effectiveDiffusivity P hP m ν).2.le
    _ = _ := by dsimp only [δ]; ring

end SpontaneousStochasticity.Omit
