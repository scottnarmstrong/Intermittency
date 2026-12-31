module

public import SpontaneousStochasticity.Reinsert.Close.CenteredLoadVersion
public import SpontaneousStochasticity.Reinsert.RadialLoadTransport
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The fractional load observed on the physical radial comparison cube -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory FractionalNecas Interfaces.Blocksetup
open scoped ENNReal

private theorem reinsertion_load_seminorm_eqOn {d : ℕ} (m j : ℤ)
    (z : Vec d) (σ β : ℝ) {F G : Vec d → Vec d}
    (h : Set.EqOn G F (openCube z ((3 : ℝ) ^ j))) :
    reinsertionScaledLoadSeminorm m j z σ β G = reinsertionScaledLoadSeminorm m j z σ β F := by
  have hh : Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ j)) (1 - β)
      (HilbertVec.ofVec ∘ G) =
      Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ j)) (1 - β)
        (HilbertVec.ofVec ∘ F) := by
    unfold Pairing.pairingHolderSeminormOn
    exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => by
      simp only [Function.comp_apply, h hx, h hy]
  simp only [reinsertionScaledLoadSeminorm, hh, reinsertion_frac_load_eqOn z j h]

private theorem reinsertion_physical_kernel_eqOn {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (s : FractionalOrder) {F G : Vec d → Vec d} (h : Set.EqOn G F (openCube z r)) :
    let U := openCube z r
    let η := (necasCubeMeasure z r).prod (volume.restrict U)
    cubeEuclideanWspKernel s FiniteLpExponent.two G =ᵐ[η]
      cubeEuclideanWspKernel s FiniteLpExponent.two F := by
  intro U η
  have hU := (Resolvent.killed_openCube_domain z r).isOpen
  have h₀ : G =ᵐ[volume.restrict U] F :=
    (ae_restrict_mem hU.measurableSet).mono fun _ hx => h hx
  have h₁ : G =ᵐ[necasCubeMeasure z r] F := by
    rw [necas_cube_measure_eq_restrict z hr]
    exact Measure.ae_smul_measure h₀ _
  let : SFinite (necasCubeMeasure z r) := by
    rw [necas_cube_measure_eq_restrict z hr]
    infer_instance
  have hfst : G ∘ Prod.fst =ᵐ[η] F ∘ Prod.fst :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp h₁
  have hsnd : G ∘ Prod.snd =ᵐ[η] F ∘ Prod.snd :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp h₀
  filter_upwards [hfst, hsnd] with xy hx hy
  change G xy.1 = F xy.1 at hx
  change G xy.2 = F xy.2 at hy
  simp only [cubeEuclideanWspKernel_apply, hx, hy]

/-- The physical fractional part retains the same probability moment
when a load is identified on the observation cube with its measurable
version. Spatial fractional membership holds on this same event. -/
theorem reinsertion_physical_fractional_load_moment {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} (hp : p ≠ 0)
    (m j : ℤ) (z : Vec d) (σ β : ℝ) (hσ : 0 < σ)
    (F G : Ω → Vec d → Vec d) (hG : Measurable (Function.uncurry G)) :
    let r := (3 : ℝ) ^ j
    let U := openCube z r
    let η := (necasCubeMeasure z r).prod (volume.restrict U)
    let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    let K := fun (H : Ω → Vec d → Vec d) ω => cubeEuclideanWspKernel s FiniteLpExponent.two (H ω)
    let L := fun H ω => (ENNReal.ofReal σ)⁻¹ *
      ENNReal.ofReal (Real.rpow 3 (3 / 8 * (j : ℝ))) * eLpNorm (K H ω) 2 η
    let N := reinsertionScaledLoadSeminorm m j z σ β
    (∀ᵐ ω ∂μ, Set.EqOn (G ω) (F ω) U) → MemLp (N ∘ F) p μ →
      (MemLp (L F) p μ ∧ eLpNorm (L F) p μ ≤ eLpNorm (N ∘ F) p μ) ∧
      ∀ᵐ ω ∂μ, MemLp (K F ω) 2 η := by
  intro r U η s K L N he hN
  have hr : 0 < r := by dsimp only [r]; positivity
  have hNe : N ∘ G =ᵐ[μ] N ∘ F := he.mono fun ω h => reinsertion_load_seminorm_eqOn m j z σ β h
  have hNG := hN.ae_eq hNe.symm
  obtain ⟨hLG, hLb⟩ := reinsertion_radial_load_moment m j z σ β hσ G hG hNG
  have hKe : ∀ᵐ ω ∂μ, K G ω =ᵐ[η] K F ω :=
    he.mono fun ω h => reinsertion_physical_kernel_eqOn z hr s h
  have hLe : L G =ᵐ[μ] L F := hKe.mono fun ω h => by
    dsimp only [L]
    rw [eLpNorm_congr_ae h]
  have hLF : MemLp (L F) p μ := hLG.ae_eq hLe
  refine ⟨⟨hLF, ?_⟩, ?_⟩
  · rw [← eLpNorm_congr_ae hLe, ← eLpNorm_congr_ae hNe]
    exact hLb
  · have H : ∀ᵐ ω ∂μ, L F ω < ∞ := by
      by_cases hp' : p = ∞
      · subst p
        simpa only [enorm_eq_self] using (ae_le_eLpNormEssSup (f := L F) (μ := μ)).mono
          (fun ω h => h.trans_lt (by rwa [← eLpNorm_exponent_top hLF.aestronglyMeasurable]))
      · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
        have ht := hLF.eLpNorm_ne_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' hLF.aestronglyMeasurable] at ht
        simp only [enorm_eq_self] at ht
        have hI : (∫⁻ ω, (L F ω) ^ p.toReal ∂μ) ≠ ∞ := by
          intro h
          rw [h, ENNReal.top_rpow_of_pos (by positivity)] at ht
          exact ht rfl
        filter_upwards [ae_lt_top' (hLF.aemeasurable.pow_const p.toReal) hI] with ω hw
        by_contra! htop
        rw [top_unique htop, ENNReal.top_rpow_of_pos hp0] at hw
        exact (lt_irrefl ∞) hw
    filter_upwards [H] with ω hw
    apply memLp_iff.mpr
    by_contra! htop
    dsimp only [L] at hw
    rw [top_unique htop, ENNReal.mul_top] at hw
    · exact (lt_irrefl ∞) hw
    · exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'

end SpontaneousStochasticity.Reinsert
