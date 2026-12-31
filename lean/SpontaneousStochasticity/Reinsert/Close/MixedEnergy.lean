module

public import SpontaneousStochasticity.Reinsert.Close.FirstEnergyCover
public import SpontaneousStochasticity.Reinsert.Close.FirstHolderCover
import SpontaneousStochasticity.Reinsert.Close.PhysicalEnergy
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The energy of the even and odd corrections on the enlarged cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge FractionalNecas Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_energy_smul_unit {d : ℕ} (Q : Set (Vec d))
    (ν σ t : ℝ) (ht : ‖t‖ = 1) (g : Vec d → Vec d) :
    Energy.blockNormalizedEnergy ν σ Q (t • g) = Energy.blockNormalizedEnergy ν σ Q g := by
  have he : (fun x => ‖HilbertVec.ofVec ((t • g) x)‖) = fun x => ‖HilbertVec.ofVec (g x)‖ := by
    funext x
    change ‖(HilbertVec.ofVecL d) (t • g x)‖ = ‖(HilbertVec.ofVecL d) (g x)‖
    rw [map_smul, norm_smul, ht, one_mul]
  simp only [Energy.blockNormalizedEnergy, he]

private theorem reinsertion_half_difference_energy {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (z : Vec d) (r ν σ : ℝ) (hr : 0 < r) (hνσ : 0 ≤ ν / σ) :
    let U := openCube z r
    ∀ (u v : Ω → H1Function U) (g k : Ω → Vec d → Vec d),
    Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x))) →
    Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (k ω x))) →
    (∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volumeMeasureOn U] g ω ∧ (v ω).grad =ᵐ[volumeMeasureOn U] k ω) →
    let D (G : Ω → Vec d → Vec d) (ω : Ω) := Energy.blockNormalizedEnergy ν σ U (G ω)
    MemLp (D g) 8 μ → MemLp (D k) 8 μ →
    let A (ω : Ω) := ENNReal.ofReal (Energy.blockNormalizedEnergy ν σ U
      ((1 / 2 : ℝ) • (u ω - v ω)).grad)
    MemLp A 8 μ ∧ eLpNorm A 8 μ ≤ eLpNorm (D g) 8 μ + eLpNorm (D k) 8 μ := by
  intro U u v g k hg hk hab D hDg hDk A
  obtain ⟨hp, hn⟩ :=
    reinsertion_physical_correction_energy_moment 8 (by norm_num) z hr ν σ hνσ u v g k hg hk hab hDg hDk
  let η := necasCubeMeasure z r
  let c := (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ)
  let f (ω : Ω) (x : Vec d) := HilbertVec.ofVec ((u ω - v ω).grad x)
  let C (ω : Ω) := c * eLpNorm (f ω) 2 η
  have he (ω : Ω) : A ω = ENNReal.ofReal (1 / 2) * C ω := by
    change ENNReal.ofReal (Energy.blockNormalizedEnergy ν σ U ((1 / 2 : ℝ) • (u ω - v ω)).grad) = _
    rw [← reinsertion_physical_energy_eq z hr ν σ hνσ]
    have hF : (fun x => HilbertVec.ofVec (((1 / 2 : ℝ) • (u ω - v ω)).grad x)) = (1 / 2 : ℝ) • f ω := by
      funext x
      change (HilbertVec.ofVecL d) ((1 / 2 : ℝ) • (u ω - v ω).grad x) = _
      exact (HilbertVec.ofVecL d).map_smul (1 / 2 : ℝ) _
    rw [hF, eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    unfold C c η
    ac_rfl
  have hm : AEMeasurable A μ := by
    rw [show A = (fun ω => ENNReal.ofReal (1 / 2) * C ω) from funext he]
    exact aemeasurable_const.mul hp.aemeasurable
  have hle : eLpNorm A 8 μ ≤ eLpNorm C 8 μ := by
    refine eLpNorm_mono_enorm (g := C) hm.aestronglyMeasurable fun ω => ?_
    simp only [enorm_eq_self, he]
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1))
  exact ⟨memLp_iff.mpr (hle.trans_lt hp.eLpNorm_lt_top), hle.trans hn⟩

/-- On every translated comparison cube the half-sum and half-difference
of the signed gradients have the first-order order-eight energy bound. -/
theorem exists_reinsertion_mixed_energy (d : ℕ) (cstar : ℝ)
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
    ∀ (j : ℕ), 1 ≤ j → j ≤ 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let Q := openCube z ((3 : ℝ) ^ (m + (j : ℤ)))
    let g (s : Bool) (ω : OmegaReg d γ) x := (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec
    ∀ odd : Bool,
      let t := if odd then (1 : ℝ) else -1
      ∃ w : OmegaReg d γ → H1Function Q,
        (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volumeMeasureOn Q] (1 / 2 : ℝ) • (g false ω - t • g true ω)) ∧
        let A (ω : OmegaReg d γ) := ENNReal.ofReal (Energy.blockNormalizedEnergy ν.1 σ Q (w ω).grad)
        MemLp A 8 μ ∧ eLpNorm A 8 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C₁, g₁, hC₁, hg₁, h32, H⟩ :=
    exists_reinsertion_first_energy_cover d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨_, g₂, _, hg₂, _, HL⟩ :=
    exists_reinsertion_first_holder_cover d cstar hd hcstar Creg hreg K1 cH henergy
  refine ⟨2 * C₁, min g₁ g₂, by positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e z he j hj hj' F hF adjoint μ T Q g odd t
  let r := (3 : ℝ) ^ (m + (j : ℤ))
  have C₁' (s : Bool) := H γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he j hj' F hF adjoint s
  have C₂' (s : Bool) := HL γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb e z he
    (m + (j : ℤ)) (by omega) (by omega) F hF adjoint s
  obtain ⟨u, _, hu, _, _⟩ := C₂' false
  obtain ⟨v, _, hv, _, _⟩ := C₂' true
  let k (ω : OmegaReg d γ) := t • g true ω
  let v' (ω : OmegaReg d γ) := t • v ω
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  have hgm (s : Bool) : Measurable (Function.uncurry (g s)) :=
    (reinsertion_correction_gradient_joint (F (some s)) (F none)).comp
      ((hpres.measurable.comp measurable_fst).prodMk measurable_snd)
  have hkm : Measurable (Function.uncurry k) := (hgm true).const_smul t
  have heq : ∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volumeMeasureOn Q] g false ω ∧
      (v' ω).grad =ᵐ[volumeMeasureOn Q] k ω := by
    filter_upwards [hu, hv] with ω hh hh'
    refine ⟨hh.2, ?_⟩
    change (t • v ω).grad =ᵐ[volumeMeasureOn Q] t • g true ω
    rw [H1Function.smul_grad]
    exact hh'.2.fun_comp (t • ·)
  have ht : ‖t‖ = 1 := by cases odd <;> simp [t]
  have hD (ω : OmegaReg d γ) : Energy.blockNormalizedEnergy ν.1 σ Q (k ω) =
      Energy.blockNormalizedEnergy ν.1 σ Q (g true ω) :=
    reinsertion_energy_smul_unit Q ν.1 σ t ht (g true ω)
  have hDp : MemLp (fun ω => Energy.blockNormalizedEnergy ν.1 σ Q (k ω)) 8 μ := by
    simp_rw [hD]
    exact (C₁' true).1
  obtain ⟨hMp, hMn⟩ := reinsertion_half_difference_energy z r ν.1 σ (by positivity)
    (div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le) u v' (g false) k
    ((HilbertVec.ofVecL d).continuous.measurable.comp (hgm false))
    ((HilbertVec.ofVecL d).continuous.measurable.comp hkm) heq (C₁' false).1 hDp
  refine ⟨fun ω => (1 / 2 : ℝ) • (u ω - v' ω), ?_, hMp, hMn.trans ?_⟩
  · filter_upwards [heq] with ω hω
    rw [H1Function.smul_grad, H1Function.sub_grad]
    exact (hω.1.sub hω.2).fun_comp ((1 / 2 : ℝ) • ·)
  · change eLpNorm (fun ω => Energy.blockNormalizedEnergy ν.1 σ Q (g false ω)) 8 μ +
      eLpNorm (fun ω => Energy.blockNormalizedEnergy ν.1 σ Q (k ω)) 8 μ ≤ _
    rw [show (fun ω => Energy.blockNormalizedEnergy ν.1 σ Q (k ω)) =
      (fun ω => Energy.blockNormalizedEnergy ν.1 σ Q (g true ω)) from funext hD]
    refine (add_le_add (C₁' false).2 (C₁' true).2).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end SpontaneousStochasticity.Reinsert
