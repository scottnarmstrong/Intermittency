module

public import SpontaneousStochasticity.Omit.LoadedPatchBound
public import SpontaneousStochasticity.Omit.PatchEnergyMoment
import SpontaneousStochasticity.Omit.PatchSum
import SpontaneousStochasticity.Dirmean.PatchAverage
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The expected large-window pairing of the local remainders -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Pairing PairingScaling
open Interfaces.Compare Interfaces.Energy Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem omission_patch_integral_congr {d : ℕ} {U : Set (Vec d)}
    {g h g' h' : Vec d → Vec d} (hg : g =ᵐ[volume.restrict U] g') (hh : h =ᵐ[volume.restrict U] h')
    (φ : Vec d → ℝ) :
    volumeAverage U (fun x => φ x * vecDot (g x) (h x)) =
      volumeAverage U (fun x => φ x * vecDot (g' x) (h' x)) := by
  refine congrArg (fun t : ℝ => (volume U).toReal⁻¹ * t) (integral_congr_ae ?_)
  filter_upwards [hg, hh] with x hx h'x
  exact congrArg (φ x * ·) (congrArg₂ vecDot hx h'x)

private theorem omission_patch_integrable {d : ℕ} {I W : Set (Vec d)}
    (hWI : W ⊆ I) (u v : H1Function I) {g h : Vec d → Vec d}
    (hu : u.grad =ᵐ[volume.restrict I] g) (hv : v.grad =ᵐ[volume.restrict I] h)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    IntegrableOn (fun x => φ x * vecDot (g x) (h x)) W := by
  have H := ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hWI)
  obtain ⟨B, hB⟩ := hcφ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hBb (x : Vec d) : ‖φ x‖ ≤ max 0 B := by
    by_cases hx : x ∈ tsupport φ
    · exact (hB x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_left _ _
  refine (H.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ hBb)).congr ?_
  have hμ := Measure.restrict_mono hWI (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  filter_upwards [hu.filter_mono (ae_mono hμ), hv.filter_mono (ae_mono hμ)] with x hx hx'
  exact congrArg (φ x * ·) (congrArg₂ vecDot hx hx')

/-- The expected test-weighted remainder on the expansion window is
bounded by the order-two outer energy and the order-two normalized load.
This applies to both signed orders and uses bounded overlap on the
patches of scale (m+2). -/
theorem exists_omission_local_remainder (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar)
    (Creg : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m k : ℤ),
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let β := Creg * Real.sqrt γ
        let I := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 1))
        let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
        let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
        let V := fun l => openCube (z l) ((3 : ℝ) ^ (m + 2))
        let Q := fun l => openCube (z l) ((3 : ℝ) ^ m)
        let N := ((3 : ℝ) ^ k) ^ d
        let A := fun ω x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
        ∀ (adjoint : Bool) (χ : Vec d → ℝ) (T : Finset (Fin d → ℤ))
          (φ : (Fin d → ℤ) → Vec d → ℝ) (Bφ B D₀ M₀ : ℝ),
          0 ≤ Bφ → 0 ≤ B → 0 ≤ D₀ → 0 ≤ M₀ →
          tsupport χ ⊆ U → (∀ x, χ x = ∑ l ∈ T, φ l x) →
          (T.card : ℝ) ≤ (7 : ℝ) ^ d * N →
          (∀ l ∈ T, ContDiff ℝ 1 (φ l) ∧ HasCompactSupport (φ l) ∧ tsupport (φ l) ⊆ Q l ∧
            pairingTestSize m (φ l) ≤ ENNReal.ofReal Bφ ∧ V l ⊆ I) →
        ∀ (g h : ShellSequence d → Vec d → Vec d),
          Measurable (Function.uncurry g) → Measurable (Function.uncurry h) →
        ∀ (M : ShellSequence d → ℝ) (Y : (Fin d → ℤ) → ShellSequence d → ℝ),
          MemLp M 2 P.toMeasure → eLpNorm M 2 P.toMeasure ≤ ENNReal.ofReal M₀ →
          (∀ l ∈ T, AEStronglyMeasurable (Y l) P.toMeasure ∧
            eLpNorm (Y l) 8 P.toMeasure ≤ ENNReal.ofReal B) →
          eLpNorm (fun ω => blockNormalizedEnergy ν σ I (g ω)) 2 P.toMeasure ≤ ENNReal.ofReal D₀ →
          (∀ᵐ ω ∂P.toMeasure, ∃ (u v : H1Function I) (F G : Vec d → Vec d),
            u.grad =ᵐ[volume.restrict I] g ω ∧ v.grad =ᵐ[volume.restrict I] h ω ∧
            IsDivFormWeakSolutionOn (fun x => comparisonOrient adjoint (A ω x)) I u F ∧
            IsDivFormWeakSolutionOn (fun x => comparisonOrient (!adjoint) (A ω x)) I v G ∧
            (∀ l ∈ T, ContinuousOn F (closure (V l)) ∧ ContinuousOn G (closure (V l)) ∧
              pairingHolderSeminormOn (closure (V l)) (1 - β) (HilbertVec.ofVec ∘ F) < ⊤ ∧
              pairingHolderSeminormOn (closure (V l)) (1 - β) (HilbertVec.ofVec ∘ G) < ⊤ ∧
              ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                pairingHolderSeminormOn (V l) (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal |M ω| ∧
              ENNReal.ofReal (blockNormalizedEnergy ν σ (V l) (h ω)) +
                ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
                  pairingHolderSeminormOn (V l) (1 - β) (HilbertVec.ofVec ∘ G) ≤ ENNReal.ofReal |Y l ω|)) →
          let f := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (g ω x) (h ω x))
          Integrable f P.toMeasure ∧ ENNReal.ofReal |∫ ω, f ω ∂P.toMeasure| ≤
            ENNReal.ofReal (C * Bφ * σ * B * (D₀ + M₀)) * localPairingFourthMoment hP Creg m ν := by
  obtain ⟨γ₀, c, hγ₀, hγ₀32, hc, Hloc⟩ := exists_omission_loaded_patch_bound d cstar hcstar Creg hreg
  let cD := Real.sqrt ((7 : ℝ) ^ d * (29 : ℝ) ^ d)
  let cM := (7 : ℝ) ^ d
  let C := c * (cD + cM)
  refine ⟨γ₀, C, hγ₀, hγ₀32, by dsimp [C, cD, cM]; positivity, ?_⟩
  intro γ hγ hsmall P hP ν m k σ β I U z V Q N A adjoint χ T φ Bφ B D₀ M₀ hBφ hB hD₀ hM₀
    hχ hsum hcard hφ g h hg hh M Y hM hMn hY hD hrep f
  let D := fun l ω => blockNormalizedEnergy ν σ (V l) (g ω)
  let E := fun l => D l + fun ω => |M ω|
  let fᵢ := fun l ω => ν.1 * volumeAverage (Q l) (fun x => φ l x * vecDot (g ω x) (h ω x))
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hVI (l : Fin d → ℤ) (hl : l ∈ T) := (hφ l hl).2.2.2.2
  have hQI (l : Fin d → ℤ) (hl : l ∈ T) :=
    (Dirmean.dirichlet_openCube_mono (z l) (show m ≤ m + 2 by omega)).trans (hVI l hl)
  have hrep' : ∀ᵐ ω ∂P.toMeasure, ∃ u : H1Function I, u.grad =ᵐ[volume.restrict I] g ω :=
    hrep.mono fun ω ⟨u, _, _, _, hu, _, _, _, _⟩ => ⟨u, hu⟩
  obtain ⟨hDm, hDn⟩ := omission_patch_energy_moment T m k ν σ ν.2.le hσ hD₀ hg hVI hcard hrep' hD
  have hMabs : MemLp (fun ω => |M ω|) 2 P.toMeasure := hM.abs
  have hMabsn : eLpNorm (fun ω => |M ω|) 2 P.toMeasure ≤ ENNReal.ofReal M₀ :=
    calc
      _ = eLpNorm M 2 P.toMeasure := by
        simpa only [Real.norm_eq_abs] using eLpNorm_norm M hM.aestronglyMeasurable
      _ ≤ _ := hMn
  have hpatch (l : Fin d → ℤ) (hl : l ∈ T) :
      Integrable (fᵢ l) P.toMeasure ∧
        ENNReal.ofReal |∫ ω, fᵢ l ω ∂P.toMeasure| ≤
          ENNReal.ofReal (c * Bφ * σ * B) * localPairingFourthMoment hP Creg m ν *
            eLpNorm (E l) 2 P.toMeasure := by
    obtain ⟨hφs, hφc, hφt, hφn, hlI⟩ := hφ l hl
    let : IsFiniteMeasure (volume.restrict (Q l)) := isFiniteMeasure_restrict.mpr
      ((Classical.volume_openCube_side _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)
    have hfm : AEStronglyMeasurable (fᵢ l) P.toMeasure :=
      (omission_patch_pairing_measurable (Q l) ν.1 hg hh hφs.continuous.measurable).aestronglyMeasurable
    have hEl := (hDm l hl).add hMabs
    refine Hloc γ hγ hsmall P hP ν m (z l) adjoint (φ l) Bφ B hBφ hB hφs hφc hφt hφn
      (fᵢ l) (E l) (Y l) hfm hEl (hY l hl).1 (hY l hl).2 ?_
    · filter_upwards [hrep] with ω ⟨u, v, F, G, hu, hv, hAu, hAv, H⟩
      obtain ⟨hF, hG, hFn, hGn, hFM, hGY⟩ := H l hl
      have hVo := (Resolvent.killed_openCube_domain (z l) ((3 : ℝ) ^ (m + 2))).isOpen
      let uₗ := u.restrict hVo hlI
      let vₗ := v.restrict hVo hlI
      refine ⟨uₗ, vₗ, F, G, isDivFormWeakSolutionOn_restrict hVo hlI hAu,
        isDivFormWeakSolutionOn_restrict hVo hlI hAv, hF, hG, hFn, hGn, ?_, ?_, ?_⟩
      · have he := omission_patch_energy_congr (V l) ν σ
          (hu.filter_mono (ae_mono (Measure.restrict_mono hlI le_rfl)))
        change ENNReal.ofReal (blockNormalizedEnergy ν σ (V l) u.grad) + _ ≤ _
        rw [he]
        have hD₀ : 0 ≤ D l ω := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
        change _ ≤ ENNReal.ofReal (abs (D l ω + abs (M ω)))
        rw [abs_of_nonneg (add_nonneg hD₀ (abs_nonneg _)), ENNReal.ofReal_add hD₀ (abs_nonneg _)]
        exact add_le_add le_rfl hFM
      · have he := omission_patch_energy_congr (V l) ν σ
          (hv.filter_mono (ae_mono (Measure.restrict_mono hlI le_rfl)))
        change ENNReal.ofReal (blockNormalizedEnergy ν σ (V l) v.grad) + _ ≤ _
        rw [he]
        exact hGY
      · apply congrArg (ν.1 * ·)
        exact (omission_patch_integral_congr (hu.filter_mono (ae_mono (Measure.restrict_mono (hQI l hl) le_rfl)))
          (hv.filter_mono (ae_mono (Measure.restrict_mono (hQI l hl) le_rfl))) (φ l)).symm
  have hf : ∀ᵐ ω ∂P.toMeasure, f ω = N⁻¹ * ∑ l ∈ T, fᵢ l ω := by
    filter_upwards [hrep] with ω ⟨u, v, _, _, hu, hv, _, _, _⟩
    have H := Dirmean.dirichlet_patch_average T m k z χ φ (fun x => vecDot (g ω x) (h ω x))
      (fun x hx => Function.notMem_support.1 (fun hm => hx (hχ (subset_tsupport _ hm))))
      (fun l hl x hx => Function.notMem_support.1 (fun hm => hx ((hφ l hl).2.2.1 (subset_tsupport _ hm)))) hsum
      (fun l hl => omission_patch_integrable (hQI l hl) u v hu hv (hφ l hl).1 (hφ l hl).2.1)
    change ν.1 * _ = _
    rw [H, ← Finset.mul_sum]
    ring
  have hEn : ∑ l ∈ T, eLpNorm (E l) 2 P.toMeasure ≤ ENNReal.ofReal (N * (cD + cM) * (D₀ + M₀)) := by
    have H := Finset.sum_le_sum (s := T) (fun l _ =>
      eLpNorm_add_le (μ := P.toMeasure) (f := D l) (g := fun ω => |M ω|) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hcount : ∑ _l ∈ T, eLpNorm (fun ω => |M ω|) 2 P.toMeasure ≤ ENNReal.ofReal (N * cM * M₀) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hcard.trans_eq (mul_comm ..))) hMabsn
    rw [Finset.sum_add_distrib] at H
    refine H.trans ((add_le_add hDn hcount).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change N * (cD * D₀) + N * cM * M₀ ≤ N * (cD + cM) * (D₀ + M₀)
    have hcross₁ : 0 ≤ N * cD * M₀ := by positivity
    have hcross₂ : 0 ≤ N * cM * D₀ := by positivity
    linarith only [hcross₁, hcross₂]
  obtain ⟨hi, hI⟩ := omission_patch_sum_expectation T fᵢ N (D₀ + M₀) (cD + cM) (by positivity)
    (add_nonneg hD₀ hM₀) (by positivity) hf (fun l hl => (hpatch l hl).1)
    (fun l => eLpNorm (E l) 2 P.toMeasure) (fun l hl => (hpatch l hl).2) hEn
  refine ⟨hi, hI.trans_eq ?_⟩
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  dsimp only [C]
  ring

end SpontaneousStochasticity.Omit
