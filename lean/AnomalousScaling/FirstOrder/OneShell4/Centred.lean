module

public import AnomalousScaling.FirstOrder.OneShell12.CentredSolution
import AnomalousScaling.FirstOrder.OneShell4.Conditional
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# The centred estimate given the lower shells

For a shell in the intermediate band, the affine datum is independent of
the lower shells. The larger σ-algebra in (e.fo.centred) leaves out the
forcing shell but contains this datum.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

universe u

/-- One summand of AZ 13:381, conditioned on the lower σ-algebra of 13:383.
The datum contributes its ordinary (L^{16}) norm. -/
theorem exists_oneShell_band_centred_le (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ : ℝ} (hc : 0 < cstar) (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j)
    (hN : j + 1 ≤ Nstar) {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧
      ∀ {Ω : Type u} {G H mΩ : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ], G ≤ H → H ≤ mΩ →
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → ∀ L' m : ℤ, m - L' = (j + 1) * h →
      ∀ (xV : Vec d) (mV : ℤ), (∃ z : Fin d → ℤ, xV = latticePt (L' - 2) z) → mV ≤ m →
      ∀ k : ℤ, L' < k → k ≤ mV → ∀ {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω H (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
      ∀ ν : ℝ, 0 < ν → ∀ η : Ω → CoeffField d,
        (∀ i i', Measurable[MeasurableSpace.prod inferInstance H]
          fun p : Vec d × Ω ↦ η p.2 p.1 i i') →
        (∀ ω, IsUniformlyElliptic (cube xV mV) (η ω)) →
        (∀ ω, ∀ᵐ x ∂volume.restrict (cube xV mV), symmPart (η ω x) = ν • (1 : Mat d)) →
      ∀ ξ : Ω → Vec d, Measurable[H] ξ →
        @Indep Ω G (MeasurableSpace.comap ξ inferInstance) mΩ μ →
      ∀ w : Ω → H1Function (cube xV mV),
        (∀ ω, IsDivFormWeakSolutionOn (η ω) (cube xV mV) (w ω) 0) →
        (∀ ω, ∃ z : H10Function (cube xV mV), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube xV mV)] fun x ↦ (w ω).toFun x - vecDot (ξ ω) x) →
      ∀ E : Set Ω, (∀ ω ∈ E, IsFoGood s (sigmaBar M L') L' (εbar / (2 * j * h))
          (fun _ : Unit ↦ xV) (fun _ ↦ mV) (fun _ ↦ η ω)) →
      ∀ (y : Vec d) (t : ℤ), (y = xV ∧ t = mV) ∨ IsFoInner 1 L' xV mV y t →
        @foCondNorm Ω mΩ G μ 16 (E.indicator fun ω ↦ ENNReal.ofReal
            (foNegForcing (sigmaBar M L') y t
              (partitionForcing (K ω) k xV mV (w ω).toFun))) ≤ᵐ[μ]
          fun _ ↦ ENNReal.ofReal (C * √γ * √(1 + ((t - k).toNat : ℝ)) *
            (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) *
            eLpNorm (fun ω ↦ vecNorm (ξ ω)) 16 μ := by
  obtain ⟨C, εbar, γ₀, hC, hε, hε1, hγ₀, hc⟩ :=
    exists_foCondNorm_negForcing_solution_le.{u} d hd hc hκ hκ1 j Nstar hj hN hs hsN
  refine ⟨C, εbar, γ₀, hC, hε, hε1, hγ₀, ?_⟩
  intro Ω G H mΩ μ _ hGH hH M γ hM hγ h hh L' m hm xV mV hx hmV k hklo hkhi K hK
    hindK hlaw ν hν η hηm hηe hηs ξ hξ hindξ w hw hbc E hE y t hyt
  let a := C * √γ * √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let Z (v : Vec d) := ENNReal.ofReal (a * vecNorm v)
  have hnorm := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm (d := d)
  have hZ : Measurable Z := (hnorm.measurable.const_mul a).ennreal_ofReal
  have hZξ : Measurable[mΩ] (Z ∘ ξ) := hZ.comp (hξ.mono hH le_rfl)
  have hindZ : Indep G (MeasurableSpace.comap (Z ∘ ξ) inferInstance) μ :=
    indep_of_indep_of_le hindξ le_rfl (hZ.comp (comap_measurable ξ)).comap_le
  have hcent := hc hH M γ hM hγ h hh L' m hm xV mV hx hmV k hklo hkhi hK hindK hlaw
    ν hν η hηm hηe hηs ξ hξ w hw hbc E hE y t hyt
  have hcent' : _ ≤ᵐ[μ] Z ∘ ξ := hcent.mono fun ω hω ↦ by
    refine hω.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp [Z, a, Function.comp_def]
    ring
  refine (foCondNorm_le_of_indep_majorant hGH hH (by norm_num : (0 : ℝ) < 16) hZξ hindZ hcent').trans_eq ?_
  apply Filter.Eventually.of_forall
  intro ω
  have hξm : Measurable[mΩ] fun ω ↦ vecNorm (ξ ω) := hnorm.measurable.comp (hξ.mono hH le_rfl)
  have ha' (ω : Ω) : Z (ξ ω) = ENNReal.ofReal a * ‖vecNorm (ξ ω)‖ₑ := by
    dsimp only [Z]
    rw [ENNReal.ofReal_mul ha, ← ofReal_norm, Real.norm_of_nonneg (vecNorm_nonneg _)]
  simp only [Function.comp_apply, ha', ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
  rw [lintegral_const_mul _ (hξm.enorm.pow_const _),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (16 : ℝ) * (1 / 16) = 1 by norm_num, ENNReal.rpow_one]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hξm.aestronglyMeasurable]
  norm_num

end AnomalousScaling.FirstOrder
