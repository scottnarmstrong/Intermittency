module

public import SpontaneousStochasticity.Reinsert.Close.FirstOrder
public import SpontaneousStochasticity.Reinsert.Close.TiledEnergy
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Energy.StationaryMoment
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Geometry.TriadicPartition

/-! # Tiling the order-eight first-correction energy -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The order-eight normalized correction energy on an enlarged cube
is controlled by the signed energy estimate on its base-scale tiles.
The probability law and the normalizing diffusivity are unchanged. -/
theorem exists_reinsertion_first_energy_cover (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℕ), j ≤ 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint s : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let Q := openCube z ((3 : ℝ) ^ (m + (j : ℤ)))
    let g (ω : OmegaReg d γ) x := (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec
    let D (ω : OmegaReg d γ) := Energy.blockNormalizedEnergy ν.1 σ Q (g ω)
    MemLp D 8 μ ∧ eLpNorm D 8 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C, γ₀, hC, hγ₀, h32, H⟩ :=
    exists_reinsertion_first_order_bound d cstar hd hcstar Creg hreg K1 cH henergy
  let c : ℕ := (3 ^ d) ^ 3
  refine ⟨(c : ℝ) * C, γ₀, by positivity, hγ₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e z he j hj F hF adjoint s μ T Q g D
  let f (ω : ShellSequence d) := F (some s) ω - F none ω
  let G := F (some s) - F none
  let η := volume.restrict Q
  have hQ : volume Q < ∞ := by
    change volume (openCube z ((3 : ℝ) ^ (m + (j : ℤ)))) < ∞
    rw [Classical.volume_openCube_side z (by positivity)]
    exact ENNReal.ofReal_lt_top
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr hQ.ne
  have hfm : Measurable f := (Lp.stronglyMeasurable (F (some s))).measurable.sub
    (Lp.stronglyMeasurable (F none)).measurable
  have hf : MemLp f 2 P.toMeasure := (Lp.memLp (F (some s))).sub (Lp.memLp (F none))
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  have hi : ∀ᵐ ω ∂μ, IntegrableOn (fun x => ‖HilbertVec.ofVec (g ω x)‖ ^ 2) Q := by
    filter_upwards [hpres.quasiMeasurePreserving.ae (ae_memLp_two_shellRealization hP hfm hf η)] with ω hω
    have H := (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).1 hω
    change Integrable (fun x => ‖HilbertVec.ofVec (g ω x)‖ ^ 2) η
    apply H.congr
    refine Filter.Eventually.of_forall fun x => ?_
    have he : shellRealization f (T ω).1 x = HilbertVec.ofVec (g ω x) := by
      change _ = (HilbertVec.ofVecL d) (_ - _)
      rw [map_sub]
      exact (congrArg₂ (· - ·)
        (HilbertVec.ofVec_toVec (shellRealization (F (some s)) (T ω).1 x))
        (HilbertVec.ofVec_toVec (shellRealization (F none) (T ω).1 x))).symm
    change ‖shellRealization f (T ω).1 x‖ ^ 2 = ‖HilbertVec.ofVec (g ω x)‖ ^ 2
    rw [he]
  have hD : AEMeasurable D μ := by
    have H := ((Energy.block_normalized_energy_aestronglyMeasurable hP ν.1 σ Q hQ 0 G).aemeasurable)
      |>.comp_quasiMeasurePreserving hpres.quasiMeasurePreserving
    refine H.congr ?_
    filter_upwards [hpres.quasiMeasurePreserving.ae
      (ae_ae_shellRealization_congr hP (Lp.coeFn_sub (F (some s)) (F none)))] with ω hω
    have he : Energy.blockGradientRealization 0 G (T ω).1 =ᵐ[η] g ω := by
      filter_upwards [hω.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
      change 0 + (shellRealization G (T ω).1 x).toVec = _
      rw [zero_add]
      have hxf : shellRealization G (T ω).1 x = shellRealization f (T ω).1 x := hx
      rw [hxf]
      exact (HilbertVec.continuousLinearEquivVec d).map_sub _ _
    change Energy.blockNormalizedEnergy ν.1 σ Q (Energy.blockGradientRealization 0 G (T ω).1) = _
    unfold D Energy.blockNormalizedEnergy normalizedL2On volumeAverage
    rw [integral_congr_ae (he.mono fun _ hh => congrArg (fun x => ‖HilbertVec.ofVec x‖ ^ 2) hh)]
  let b := Real.sqrt (γ * (h₀ : ℝ))
  have hevery (x : Vec d) :
      let E (ω : OmegaReg d γ) := Energy.blockNormalizedEnergy ν.1 σ (openCube x ((3 : ℝ) ^ m)) (g ω)
      MemLp E 8 μ ∧ eLpNorm E 8 μ ≤ ENNReal.ofReal (C * b) := by
    intro E
    obtain ⟨_, _, _, HU⟩ := H γ hg hγ hr P hP ν m c1 h₀ hb e x he F hF adjoint
    exact ⟨(HU s).1, (le_add_of_nonneg_right zero_le).trans (HU s).2.2⟩
  obtain ⟨hDm, hDn⟩ := reinsertion_tiled_energy_moment m j z ν.1 σ
    (div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le) g (ENNReal.ofReal (C * b)) hi hD hevery
  refine ⟨hDm, hDn.trans ?_⟩
  rw [descendantsAtDepth_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hc : (((3 ^ d) ^ j : ℕ) : ℝ) ≤ c := by
    dsimp only [c]
    exact_mod_cast pow_le_pow_right₀ (Nat.one_le_pow _ _ (by decide : 0 < 3)) hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end SpontaneousStochasticity.Reinsert
