module

public import AnomalousScaling.FirstOrder.OneShell4.Centred
public import AnomalousScaling.FirstOrder.OneShell3.Data
import AnomalousScaling.FirstOrder.OneShell4.CopyLaw
import AnomalousScaling.FirstOrder.OneShell12.ForcingMeasurable
import AnomalousScaling.FirstOrder.OneShell12.SolutionFamily
import AnomalousScaling.LocalStability.Meas.Field
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Model.Core.Facts

/-!
# Centred forcings for the two resamplings

Apply (e.fo.centred) with either the original shell and the first resampled
field, or the first copy and the second resampled field. The same proof
handles the parent and the child.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

private theorem band_joint_coeff {d : ℕ} {Ω : Type*} {H : MeasurableSpace Ω}
    (F : Ω → ℤ → ShellField d) (hF : Measurable[H] F) (ν : ℝ) (m : ℤ) (a b : Fin d) :
    Measurable[MeasurableSpace.prod inferInstance H]
      fun p : Vec d × Ω ↦ coeffField ν m (F p.2) p.1 a b := by
  let : MeasurableSpace Ω := H
  have hm : Measurable (fun p : Vec d × (ℤ → ShellField d) ↦
      (coeffField ν m p.2).toFun p.1 a b) :=
    AnomalousScaling.LocalStability.measurable_coeffField_prod ν m a b fun w ↦
      (measurable_apply_entry w a b).comp (measurable_coeffField ν m)
  have hp : Measurable[MeasurableSpace.prod inferInstance H]
      fun p : Vec d × Ω ↦ (p.1, F p.2) :=
    measurable_fst.prodMk (hF.comp measurable_snd)
  change Measurable[MeasurableSpace.prod inferInstance H]
    ((fun p : Vec d × (ℤ → ShellField d) ↦ (coeffField ν m p.2).toFun p.1 a b) ∘
      (fun p : Vec d × Ω ↦ (p.1, F p.2)))
  exact hm.comp hp

/-- Step 4's pair of centred forcings on one outer cube, for a datum
measurable in the original coordinates strictly above (L). -/
theorem oneShell_band_centred_cube (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar)
    {s : ℝ} (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ L' L m : ℤ, m - L' = (j + 1) * h →
      ∀ (x : Vec d) (mV : ℤ), (∃ z, x = latticePt (L' - 2) z) → mV ≤ m →
      ∀ k : ℤ, L' < k → k ≤ L → k ≤ mV →
      let P := M.P.toMeasure
      let ν := P.map fun ω : ℤ → ShellField d ↦ ω k
      let μ := P.prod (ν.prod ν)
      let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
      let mΩ : MeasurableSpace Ω := inferInstance
      let G := MeasurableSpace.comap (fun (p : Ω) (l : Set.Iic L') ↦ p.1 l) inferInstance
      let U := MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (l : Set.Ioi L) ↦ ω l) inferInstance
      ∀ (ξ : (ℤ → ShellField d) → Vec d), Measurable[U] ξ →
      ∀ (u₁ u₂ : Ω → H1Function (cube x mV)),
      (∀ p, IsDivFormWeakSolutionOn (os3Eta M L mV k p 1) (cube x mV) (u₁ p) 0 ∧
        ∃ v : H10Function (cube x mV), v.toH1Function.toFun =ᵐ[volume.restrict (cube x mV)]
          fun y ↦ (u₁ p).toFun y - vecDot (ξ p.1) y) →
      (∀ p, IsDivFormWeakSolutionOn (os3Eta M L mV k p 2) (cube x mV) (u₂ p) 0 ∧
        ∃ v : H10Function (cube x mV), v.toH1Function.toFun =ᵐ[volume.restrict (cube x mV)]
          fun y ↦ (u₂ p).toFun y - vecDot (ξ p.1) y) →
      ∀ E : Set Ω, MeasurableSet[mΩ] E →
      (∀ p ∈ E, ∀ b : Fin 4, b = 1 ∨ b = 2 →
        IsFoGood s (sigmaBar M L') L' (εbar / (2 * j * h))
          (fun _ : Unit ↦ x) (fun _ ↦ mV) (fun _ ↦ os3Eta M L mV k p b)) →
      ∀ (y : Vec d) (t : ℤ), (y = x ∧ t = mV) ∨ IsFoInner 1 L' x mV y t →
      let q := E.indicator fun p ↦ ENNReal.ofReal
        (foNegForcing (sigmaBar M L') y t (partitionForcing (p.1 k) k x mV (u₁ p).toFun) +
          foNegForcing (sigmaBar M L') y t (partitionForcing p.2.1 k x mV (u₂ p).toFun))
      Measurable[mΩ] q ∧ (@foCondNorm Ω mΩ G μ 16 q ≤ᵐ[μ]
        fun _ ↦ ENNReal.ofReal (C * √γ * √(1 + ((t - k).toNat : ℝ)) *
          (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) *
          eLpNorm (fun ω ↦ vecNorm (ξ ω)) 16 P) := by
  obtain ⟨C, ε, γ₀, hC, hε, hε1, hγ₀, HC⟩ :=
    exists_oneShell_band_centred_le.{0} d hd hc hκ hκ1 j Nstar hj hN hs hsN
  refine ⟨2 * C, ε, γ₀, by positivity, hε, hε1, hγ₀, ?_⟩
  intro M γ hM hγ h hh L' L m hm x mV hx hmV k hk' hk hkm P ν μ Ω mΩ G U ξ hξ u₁ u₂
    hu₁ hu₂ E hE hgood y t hyt q
  let : MeasurableSpace (ℤ → ShellField d) := MeasurableSpace.pi
  let : MeasurableSpace Ω := mΩ
  have hkmeas : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hkmeas.aemeasurable).2 inferInstance
  let R := fun (ω : ℤ → ShellField d) (i : {i : ℤ // i ≠ k}) ↦ ω i
  let π₁ := fun p : Ω ↦ (R p.1, p.2)
  let π₂ := fun p : Ω ↦ (p.1, p.2.2)
  let H₁ := MeasurableSpace.comap π₁ inferInstance
  let H₂ := MeasurableSpace.comap π₂ inferInstance
  let : MeasurableSpace Ω := mΩ
  let K₁ := fun p : Ω ↦ p.1 k
  let K₂ := fun p : Ω ↦ p.2.1
  have hR : Measurable R := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hπ₁ : Measurable[mΩ] π₁ := (hR.comp measurable_fst).prodMk measurable_snd
  have hπ₂ : Measurable[mΩ] π₂ := measurable_fst.prodMk measurable_snd.snd
  have hK₁ : Measurable[mΩ] K₁ := hkmeas.comp measurable_fst
  have hK₂ : Measurable[mΩ] K₂ := measurable_snd.fst
  have hind₁ : Indep H₁ (MeasurableSpace.comap K₁ inferInstance) μ :=
    (IndepFun_iff_Indep _ _ _).1 (os3_indepFun_prod hR hkmeas (os3_indepFun_shells M k))
  have hind₂ : Indep H₂ (MeasurableSpace.comap K₂ inferInstance) μ :=
    (IndepFun_iff_Indep _ _ _).1 os3_indepFun_copy.1
  have hlaw₁ : μ.map K₁ = ν := by
    change μ.map ((fun ω : ℤ → ShellField d ↦ ω k) ∘ Prod.fst) = ν
    rw [← Measure.map_map hkmeas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hlaw₂ : μ.map K₂ = ν := os3_indepFun_copy.2
  have hlow₁ : Measurable[H₁] fun (p : Ω) (l : Set.Iic L') ↦ p.1 l := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun l ↦ ?_
    have hl : l.1 ≠ k := ne_of_lt (lt_of_le_of_lt l.2 hk')
    exact ((measurable_pi_apply (⟨l.1, hl⟩ : {i : ℤ // i ≠ k})).comp measurable_fst).comp
      (comap_measurable π₁)
  have hlow₂ : Measurable[H₂] fun (p : Ω) (l : Set.Iic L') ↦ p.1 l := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun l ↦ ?_
    have he : Measurable fun p : (ℤ → ShellField d) × ShellField d ↦ p.1 l.1 :=
      (measurable_pi_apply l.1).comp measurable_fst
    exact he.comp (comap_measurable π₂)
  let F₁ := fun p : Ω ↦ Function.update p.1 k p.2.1
  let F₂ := fun p : Ω ↦ Function.update p.1 k p.2.2
  have hF₁ : Measurable[H₁] F₁ := by
    let F (p : ({i : ℤ // i ≠ k} → ShellField d) × ShellField d × ShellField d) (l : ℤ) :=
      if hl : l = k then p.2.1 else p.1 ⟨l, hl⟩
    have hF : Measurable F := Measurable.of_eval fun l ↦ by
      by_cases hl : l = k
      · simp only [F, dite_eq_left hl]
        exact measurable_snd.fst
      · simp only [F, dite_eq_right hl]
        exact (measurable_pi_apply (⟨l, hl⟩ : {i : ℤ // i ≠ k})).comp measurable_fst
    have e : F₁ = F ∘ π₁ := by
      funext p l
      by_cases hl : l = k
      · subst hl
        simp only [F₁, Function.update_self, Function.comp_apply, F, dite_eq_left, π₁]
      · simp only [F₁, Function.update_of_ne hl, Function.comp_apply, F, dite_eq_right hl, π₁, R]
    rw [e]
    exact hF.comp (comap_measurable π₁)
  have hF₂ : Measurable[H₂] F₂ := (measurable_update' (a := k)).comp (comap_measurable π₂)
  have hη₁ : ∀ a b, Measurable[MeasurableSpace.prod inferInstance H₁]
      fun p : Vec d × Ω ↦ os3Eta M L mV k p.2 1 p.1 a b := band_joint_coeff F₁ hF₁ M.nu mV
  have hη₂ : ∀ a b, Measurable[MeasurableSpace.prod inferInstance H₂]
      fun p : Vec d × Ω ↦ os3Eta M L mV k p.2 2 p.1 a b := band_joint_coeff F₂ hF₂ M.nu mV
  let f := fun p : Ω ↦ ξ p.1
  have hupper {H : MeasurableSpace Ω} {F : Ω → ℤ → ShellField d} (hF : Measurable[H] F)
      (h : ∀ p l, L < l → F p l = p.1 l) : Measurable[H] f := by
    have hm : Measurable[H] fun (p : Ω) (l : Set.Ioi L) ↦ p.1 l := by
      refine @Measurable.of_eval _ _ _ (_) _ _ fun l ↦ ?_
      have e : (fun p : Ω ↦ p.1 l.1) = (fun ω : ℤ → ShellField d ↦ ω l.1) ∘ F :=
        funext fun p ↦ (h p l.1 l.2).symm
      rw [e]
      exact (measurable_pi_apply l.1).comp hF
    exact hξ.comp (show @Measurable Ω (ℤ → ShellField d) H U Prod.fst from by
      apply measurable_iff_comap_le.2
      dsimp only [U]
      rw [MeasurableSpace.comap_comp]
      exact hm.comap_le)
  have hf₁ := hupper hF₁ (fun p l hl ↦ Function.update_of_ne (by omega) _ _)
  have hf₂ := hupper hF₂ (fun p l hl ↦ Function.update_of_ne (by omega) _ _)
  let F := fun (p : Ω) ↦ ((fun l : Set.Ioi L' ↦ p.1 l), p.2)
  have hfF : Measurable[MeasurableSpace.comap F inferInstance] f := by
    have hm : Measurable[MeasurableSpace.comap F inferInstance]
        fun (p : Ω) (l : Set.Ioi L) ↦ p.1 l := by
      refine @Measurable.of_eval _ _ _ (_) _ _ fun l ↦ ?_
      have hl : L' < l.1 := hk'.trans (hk.trans_lt l.2)
      exact ((measurable_pi_apply (⟨l.1, hl⟩ : Set.Ioi L')).comp measurable_fst).comp (comap_measurable F)
    have hm' : @Measurable Ω (ℤ → ShellField d) (MeasurableSpace.comap F inferInstance) U Prod.fst := by
      apply measurable_iff_comap_le.2
      dsimp only [U]
      rw [MeasurableSpace.comap_comp]
      exact hm.comap_le
    exact hξ.comp hm' 
  have hindf : Indep G (MeasurableSpace.comap f inferInstance) μ :=
    indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).1 (oneShell_band_indep_prod M L')).symm
      le_rfl hfF.comap_le
  have hV := (compare_cube_domain x mV).1
  have hVd := cube_isDomain (d := d) x mV
  have hsub : cube y t ⊆ cube x mV := by
    rcases hyt with ⟨rfl, rfl⟩ | hin
    · exact subset_rfl
    · exact hin.1.2.2.2
  have hηe b (p : Ω) := os3Eta_elliptic M L mV k p b hVd.2.1
  have hηs b (p : Ω) : ∀ᵐ w ∂volume.restrict (cube x mV), symmPart (os3Eta M L mV k p b w) =
      M.nu • (1 : Mat d) := Filter.Eventually.of_forall (os3Eta_symmPart M L mV k p b)
  let q₁ := fun p : Ω ↦ foNegForcing (sigmaBar M L') y t (partitionForcing (K₁ p) k x mV (u₁ p).toFun)
  let q₂ := fun p : Ω ↦ foNegForcing (sigmaBar M L') y t (partitionForcing (K₂ p) k x mV (u₂ p).toFun)
  have hmeas (H : MeasurableSpace Ω) (hH : H ≤ mΩ) (b : Fin 4) (K : Ω → ShellField d) (hK : Measurable[mΩ] K)
      (hηm : ∀ a a', Measurable[MeasurableSpace.prod inferInstance H]
        fun p : Vec d × Ω ↦ os3Eta M L mV k p.2 b p.1 a a')
      (hf : Measurable[H] f) (u : Ω → H1Function (cube x mV))
      (hu : ∀ p, IsDivFormWeakSolutionOn (os3Eta M L mV k p b) (cube x mV) (u p) 0 ∧
        ∃ w : H10Function (cube x mV), w.toH1Function.toFun =ᵐ[volume.restrict (cube x mV)]
          fun y ↦ (u p).toFun y - vecDot (f p) y) :
      Measurable[mΩ] fun p ↦ foNegForcing (sigmaBar M L') y t (partitionForcing (K p) k x mV (u p).toFun) := by
    obtain ⟨Φ, hΦ, hae⟩ := oneShell_exists_measurable_solution hV hVd hηm (hηe b) hf u
      (fun p ↦ (hu p).1) (fun p ↦ (hu p).2)
    exact oneShell_measurable_negForcing hH hK (sigmaBar M L') k hsub u hΦ hae
  have hq₁ : Measurable[mΩ] q₁ := hmeas H₁ hπ₁.comap_le 1 K₁ hK₁ hη₁ hf₁ u₁ hu₁
  have hq₂ : Measurable[mΩ] q₂ := hmeas H₂ hπ₂.comap_le 2 K₂ hK₂ hη₂ hf₂ u₂ hu₂
  have hc₁ := HC hlow₁.comap_le hπ₁.comap_le M γ hM hγ h hh L' m hm x mV hx hmV k hk' hkm
    hK₁ hind₁ hlaw₁ M.nu M.nu_pos _ hη₁ (hηe 1) (hηs 1) f hf₁ hindf u₁
    (fun p ↦ (hu₁ p).1) (fun p ↦ (hu₁ p).2) E (fun p hp ↦ hgood p hp 1 (Or.inl rfl)) y t hyt
  have hc₂ := HC hlow₂.comap_le hπ₂.comap_le M γ hM hγ h hh L' m hm x mV hx hmV k hk' hkm
    hK₂ hind₂ hlaw₂ M.nu M.nu_pos _ hη₂ (hηe 2) (hηs 2) f hf₂ hindf u₂
    (fun p ↦ (hu₂ p).1) (fun p ↦ (hu₂ p).2) E (fun p hp ↦ hgood p hp 2 (Or.inr rfl)) y t hyt
  have hσ := (Annealed.sigmaBar M L').2
  have hdecomp : q = E.indicator (fun p ↦ ENNReal.ofReal (q₁ p)) +
      E.indicator (fun p ↦ ENNReal.ofReal (q₂ p)) := by
    ext p
    by_cases hp : p ∈ E
    · simp only [q, q₁, q₂, K₁, K₂, Set.indicator_of_mem hp, Pi.add_apply]
      exact ENNReal.ofReal_add (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..)
    · simp only [q, Set.indicator_of_notMem hp, Pi.add_apply, add_zero]
  have hq₁' := hq₁.ennreal_ofReal.indicator hE
  have hq₂' := hq₂.ennreal_ofReal.indicator hE
  have hmP : MeasurePreserving (Prod.fst : Ω → ℤ → ShellField d) μ P :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hv : Measurable fun ω ↦ vecNorm (ξ ω) :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp
      (hξ.mono (Measurable.of_eval (fun l : Set.Ioi L ↦ measurable_pi_apply l.1)).comap_le le_rfl)
  have hnorm : eLpNorm (fun p : Ω ↦ vecNorm (f p)) 16 μ = eLpNorm (fun ω ↦ vecNorm (ξ ω)) 16 P :=
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hmP
  rw [hdecomp]
  refine ⟨hq₁'.add hq₂', ?_⟩
  have ha := foCondNorm_add_le (μ := μ) (hlow₁.comap_le.trans hπ₁.comap_le)
    (by norm_num : (1 : ℝ) ≤ 16) hq₁' hq₂'
  filter_upwards [ha, hc₁, hc₂] with p ha h₁ h₂
  refine (ha.trans (add_le_add h₁ h₂)).trans_eq ?_
  rw [hnorm, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end AnomalousScaling.FirstOrder
