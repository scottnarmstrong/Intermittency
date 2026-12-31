module

public import AnomalousScaling.FirstOrder.OneShell3.Main
public import AnomalousScaling.FirstOrder.OneShell4.Main
import AnomalousScaling.FirstOrder.OneShellA.Moments
import AnomalousScaling.FirstOrder.OneShell4.UpperFactor
import AnomalousScaling.Prelim.Pullback.Independence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The two shell ranges in a common form

Steps 3 and 4 use different lists of coefficient fields. In both cases each
field is one of the three configurations at one of the two cutoffs.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm vecNorm_nonneg matrixOperatorNorm_nonneg)
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The good-event estimate of Steps 3 and 4 on one sample space, indexed by
the copy and cutoff for each of the fields in the good-event test. -/
theorem fo_oneShell_sample (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ₁ : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar)
    {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C ε γ₀ : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n L' L m : ℤ), m - L = h → L - L' = j * h →
      ∀ (hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L' < k → k ≤ m →
        let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
        let mΩ : MeasurableSpace Ω := inferInstance
        let μ := M.P.toMeasure
        let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) μ
        let G := MeasurableSpace.comap (fun (z : Ω) (l : Set.Iic L') ↦ z.1 l) inferInstance
        let x : Fin 2 → Vec d := ![latticePt n 0, latticePt n i.1.1]
        let l : Fin 2 → ℤ := ![m, L]
        let σ := sigmaBar M L'
        ∃ (ι : Type) (a : ι → Fin 3 × Fin 2) (c : Ω → ℝ≥0∞) (X : Ω → ℝ),
          let η : Ω → ι → CoeffField d :=
            fun z b ↦ (coeffField M.nu (l (a b).2) (fun u ↦ oneShellBandCopies k ((a b).1, u) z)).toFun
          let E := {z | IsFoGood s σ L' (ε / (2 * j * h)) (x ∘ Prod.snd ∘ a) (l ∘ Prod.snd ∘ a) (η z)}
          let ζ := fun z ↦ foSigma s σ L' m (x ∘ Prod.snd ∘ a) (l ∘ Prod.snd ∘ a) (η z)
          MeasurableSet[mΩ] E ∧ Measurable[mΩ] ζ ∧ Measurable[mΩ] c ∧ Measurable[mΩ] X ∧ (∀ z, 0 ≤ X z) ∧
          @Indep Ω G (MeasurableSpace.comap X inferInstance) mΩ (μ.prod (ν.prod ν)) ∧
          (∀ᵐ ω ∂μ, ∀ u v, (ω, u, v) ∈ E →
            ENNReal.ofReal (matrixOperatorNorm
              (coarseSlope M hs' i ω - resampledSlope M hs' i k ω u)) ≤
              c (ω, u, v) + ENNReal.ofReal (C * γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 *
                X (ω, u, v) * (1 + γ ^ (-(1 / 128) : ℝ) * ζ (ω, u, v)) ^ 2 *
                (ζ (ω, u, v) + √γ))) ∧
          (@foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) 4
              (fun ω ↦ (∫⁻ y, ∫⁻ z, c (ω, y, z) ^ (4 : ℝ) ∂ν ∂ν) ^ (1 / 4 : ℝ))
            ≤ᵐ[completedLaw M] fun _ ↦ ENNReal.ofReal (C * √γ * oneShellWeight γ L m k)) ∧
          eLpNorm X 8 (μ.prod (ν.prod ν)) ≤ ENNReal.ofReal (C * (h : ℝ) ^ 2) := by
  obtain ⟨C₃, ε₃, γ₃, hC₃, hε₃, hε₃₁, hγ₃, hγ₃₂, H₃⟩ :=
    fo_oneShell_above d hd hc hκ hκ₁ j Nstar hj hN hs hsN
  obtain ⟨C₄, ε₄, γ₄, hC₄, hε₄, -, hγ₄, -, H₄⟩ :=
    fo_oneShell_band d hd hc hκ hκ₁ j Nstar hj hN hs hsN
  let C := max C₃ C₄
  let ε := min ε₃ ε₄
  refine ⟨C, ε, min γ₃ γ₄, hC₃.trans_le (le_max_left _ _), lt_min hε₃ hε₄,
    (min_le_left _ _).trans hε₃₁, lt_min hγ₃ hγ₄, (min_le_left _ _).trans hγ₃₂, ?_⟩
  intro M γ hM hγ h hh n L' L m hm hL hs' i k hk' hk Ω mΩ μ ν G x l σ
  let : MeasurableSpace Ω := mΩ
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hνm : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hνm.aemeasurable).2 inferInstance
  have hσ : 0 < σ := (Annealed.sigmaBar M L').2
  have hcoef (a : Fin 3) : Measurable fun p : Ω ↦ fun u ↦ oneShellBandCopies k (a, u) p := by
    fin_cases a
    · exact measurable_fst
    · exact measurable_update'.comp (measurable_fst.prodMk measurable_snd.fst)
    · exact measurable_update'.comp (measurable_fst.prodMk measurable_snd.snd)
  have w0 : 0 ≤ oneShellWeight γ L m k := oneShellWeight_nonneg γ hk
  have hE (ι : Type) [Finite ι] (a : ι → Fin 3 × Fin 2) :
      MeasurableSet {z : Ω | IsFoGood s σ L' (ε / (2 * j * h)) (x ∘ Prod.snd ∘ a) (l ∘ Prod.snd ∘ a)
        (fun b ↦ (coeffField M.nu (l (a b).2) (fun u ↦ oneShellBandCopies k ((a b).1, u) z)).toFun)} :=
    measurableSet_isFoGood (fun b y t ↦
      (osa_measurable_foError M (l (a b).2) y t (by positivity : 0 < s / 8) hσ).comp (hcoef (a b).1)) _
  have hbound {B u v : ℝ} (hB : B ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      B * γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 * u *
        (1 + γ ^ (-(1 / 128) : ℝ) * v) ^ 2 * (v + √γ) ≤
      C * γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 * u *
        (1 + γ ^ (-(1 / 128) : ℝ) * v) ^ 2 * (v + √γ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity))
      hu) (sq_nonneg _)) (add_nonneg hv (Real.sqrt_nonneg _))
  rcases le_or_gt k L with hkl | hkl
  · obtain ⟨-, hζ, hXm, hind, c, hcm, hpoint, hcond, hn⟩ :=
      H₄ M γ hM (hγ.trans (min_le_right _ _)) h hh n L' L m hm hL hs' i k hk' hkl
    let a : Fin 3 × Fin 2 → Fin 3 × Fin 2 := id
    let X := oneShellBandFactor M i k
    have hX0 (z : Ω) : 0 ≤ X z := by
      unfold X oneShellBandFactor
      dsimp only
      exact Finset.sum_nonneg fun e _ ↦ mul_nonneg
        (mul_nonneg (pow_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) _)
          (pow_nonneg (add_nonneg zero_le_one (vecNorm_nonneg _)) _))
        (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (matrixOperatorNorm_nonneg _)))
    refine ⟨Fin 3 × Fin 2, a, c, X, hE _ a, hζ, hcm, hXm, hX0,
      indep_of_indep_of_le hind le_sup_left le_rfl, ?_, ?_, ?_⟩
    · filter_upwards [hpoint] with ω hw u v he
      have hδ : ε / (2 * j * h) ≤ ε₄ / (2 * j * h) :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      refine (hw u v (fun a y t ht ↦ (he a y t ht).trans hδ)).trans
        (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
      exact hbound (le_max_right _ _) (hX0 _) (foSigma_nonneg hs ..)
    · exact hcond.mono fun ω hω ↦ hω.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))
    · exact hn.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))
  · obtain ⟨-, hζ, c, X₀, hcm, hXm, hX0, hpoint, hcond, hn⟩ :=
      H₃ M γ hM (hγ.trans (min_le_left _ _)) h hh n L' L m hm hL hs' i k hkl hk
    let a : Fin 4 → Fin 3 × Fin 2 := ![(0, 0), (1, 0), (2, 0), (0, 1)]
    let f : Ω → ShellField d × ShellField d × ShellField d := fun z ↦ (z.1 k, z.2)
    let X := X₀ ∘ f
    have hf : MeasurePreserving f (μ.prod (ν.prod ν)) (ν.prod (ν.prod ν)) :=
      (show MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω k) μ ν from ⟨hνm, rfl⟩).prod
        (MeasurePreserving.id _)
    have hXlo : Indep G (MeasurableSpace.comap X inferInstance) (μ.prod (ν.prod ν)) := by
      have h := (IndepFun_iff_Indep _ _ _).1 (oneShell_band_indep_prod M L' (μ := ν.prod ν)).symm
      refine indep_of_indep_of_le h le_rfl ?_
      let f' (z : (Set.Ioi L' → ShellField d) × ShellField d × ShellField d) :=
        X₀ (z.1 ⟨k, hk'⟩, z.2)
      have hm' : Measurable f' := hXm.comp
        (((measurable_pi_apply (⟨k, hk'⟩ : Set.Ioi L')).comp measurable_fst).prodMk measurable_snd)
      let U (z : Ω) : (Set.Ioi L' → ShellField d) × ShellField d × ShellField d :=
        ((fun b ↦ z.1 b), z.2)
      have hXu : X = f' ∘ U := rfl
      rw [hXu]
      exact (hm'.comp (comap_measurable U)).comap_le
    have hx : (x ∘ Prod.snd ∘ a) = (![latticePt n 0, latticePt n 0, latticePt n 0, latticePt n i.1.1] : Fin 4 → Vec d) := by
      funext b
      fin_cases b <;> rfl
    have hl : (l ∘ Prod.snd ∘ a) = (![m, m, m, L] : Fin 4 → ℤ) := by
      funext b
      fin_cases b <;> rfl
    have hη (z : Ω) : (fun b ↦
        (coeffField M.nu (l (a b).2) (fun u ↦ oneShellBandCopies k ((a b).1, u) z)).toFun) =
        os3Eta M L m k z := by
      funext b
      fin_cases b <;> rfl
    refine ⟨Fin 4, a, c, X, hE _ a, ?_, hcm, hXm.comp hf.measurable, fun z ↦ hX0 (f z),
      hXlo, ?_, ?_, ?_⟩
    · simpa only [hx, hl, hη] using hζ
    · simp only [hx, hl, hη]
      filter_upwards [hpoint] with ω hw u v he
      have hδ : ε / (2 * j * h) ≤ ε₃ / (2 * j * h) :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      refine (hw u v (fun a y t ht ↦ (he a y t ht).trans hδ)).trans
        (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
      exact hbound (le_max_left _ _) (hX0 _) (foSigma_nonneg hs ..)
    · exact hcond.mono fun ω hω ↦ hω.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
    · exact (eLpNorm_comp_measurePreserving hXm.aestronglyMeasurable hf).trans_le
        (hn.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)))

end AnomalousScaling.FirstOrder
