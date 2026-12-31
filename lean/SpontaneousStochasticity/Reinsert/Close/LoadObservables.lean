module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Sobolev.Fractional.CongruenceAE
import Algsuperdiff.Section5.Support.DensePoints

/-! # Measurability of the two centered-load seminorms -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Filter Interfaces.Blocksetup
open scoped ENNReal Topology

private theorem reinsertion_load_holder_dense {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {U D : Set (Vec d)} (hU : IsOpen U) (hD : Dense D)
    {f : Vec d → E} (hf : ContinuousOn f U) (α : ℝ) :
    Pairing.pairingHolderSeminormOn U α f =
      ⨆ x ∈ U ∩ D, ⨆ y ∈ U ∩ D, ⨆ _ : x ≠ y,
        ENNReal.ofReal (‖f x - f y‖ / euclideanDist x y ^ α) := by
  unfold Pairing.pairingHolderSeminormOn
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hne => ?_
    obtain ⟨p, hp, hp₀⟩ := Algsuperdiff.Section5.Support.exists_seq_mem_inter_tendsto hU hD hx
    obtain ⟨q, hq, hq₀⟩ := Algsuperdiff.Section5.Support.exists_seq_mem_inter_tendsto hU hD hy
    have hfp := (hf.continuousAt (hU.mem_nhds hx)).tendsto.comp hp₀
    have hfq := (hf.continuousAt (hU.mem_nhds hy)).tendsto.comp hq₀
    have hl : Tendsto (fun n => euclideanDist (p n) (q n)) atTop (𝓝 (euclideanDist x y)) := by
      simp only [euclideanDist_eq_norm_sub_ofVec]
      exact (((HilbertVec.ofVecL d).continuous.tendsto x |>.comp hp₀).sub
        ((HilbertVec.ofVecL d).continuous.tendsto y |>.comp hq₀)).norm
    have hpos : 0 < euclideanDist x y :=
      (euclideanDist_nonneg _ _).lt_of_ne (Ne.symm (mt euclideanDist_eq_zero_iff.mp hne))
    have hden := (Real.continuousAt_rpow_const _ α (Or.inl hpos.ne')).tendsto.comp hl
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
      ((hfp.sub hfq).norm.div hden (Real.rpow_pos_of_pos hpos α).ne')
    refine le_of_tendsto hlim ?_
    filter_upwards [hl.eventually (lt_mem_nhds hpos)] with n hn
    have hn' : p n ≠ q n := fun he => hn.ne' (euclideanDist_eq_zero_iff.mpr he)
    exact le_iSup_of_le (p n) (le_iSup_of_le (hp n) (le_iSup_of_le (q n)
      (le_iSup_of_le (hq n) (le_iSup_of_le hn' le_rfl))))
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hne => ?_
    exact le_iSup_of_le x (le_iSup_of_le hx.1 (le_iSup_of_le y
      (le_iSup_of_le hy.1 (le_iSup_of_le hne le_rfl))))

/-- A continuous-on-window load has a measurable Hölder seminorm
when its values there have a jointly measurable version. -/
theorem reinsertion_load_holder_aemeasurable {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} {U : Set (Vec d)} (hU : IsOpen U) (α : ℝ)
    {F G : Ω → Vec d → HilbertVec d} (hG : Measurable (Function.uncurry G))
    (hFG : ∀ᵐ ω ∂μ, Set.EqOn (G ω) (F ω) U ∧ ContinuousOn (F ω) U) :
    AEMeasurable (fun ω => Pairing.pairingHolderSeminormOn U α (F ω)) μ := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (α := Vec d)
  let N (ω : Ω) :=
    ⨆ x ∈ U ∩ D, ⨆ y ∈ U ∩ D, ⨆ _ : x ≠ y,
      ENNReal.ofReal (‖G ω x - G ω y‖ / euclideanDist x y ^ α)
  have hN : Measurable N := by
    refine Measurable.biSup _ (hDc.mono Set.inter_subset_right) fun x _ =>
      Measurable.biSup _ (hDc.mono Set.inter_subset_right) fun y _ => ?_
    refine Measurable.iSup fun _ => ?_
    have h (z : Vec d) : Measurable (fun ω => G ω z) :=
      hG.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp (((h x).sub (h y)).norm.div_const _)
  refine hN.aemeasurable.congr ?_
  filter_upwards [hFG] with ω ⟨he, hc⟩
  rw [reinsertion_load_holder_dense hU hD hc α]
  exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => by
    simp only [he hx.1, he hy.1]

private theorem reinsertion_load_kernel_measurable {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (z : Vec d) (s : FractionalOrder)
    {G : Ω → Vec d → Vec d} (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (fun ω =>
      cubeEuclideanWspKernel s FiniteLpExponent.two (fun x => G ω (x + z)))) := by
  have h (v : Ω × (Vec d × Vec d) → Vec d) (hv : Measurable v) :
      Measurable (fun p : Ω × (Vec d × Vec d) => G p.1 (v p + z)) :=
    hG.comp (measurable_fst.prodMk (hv.add_const z))
  have h₁ := h (fun p => p.2.1) (measurable_fst.comp measurable_snd)
  have h₂ := h (fun p => p.2.2) (measurable_snd.comp measurable_snd)
  have hD : Continuous (fun p : Vec d × Vec d => euclideanDist p.1 p.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.ofVecL d).continuous.comp continuous_fst).sub
      ((HilbertVec.ofVecL d).continuous.comp continuous_snd)).norm
  change Measurable (fun p : Ω × (Vec d × Vec d) =>
    euclideanDist p.2.1 p.2.2 ^ (-(s.1 + (d : ℝ) / FiniteLpExponent.two.exponent.toReal)) •
      HilbertVec.ofVec (G p.1 (p.2.1 + z) - G p.1 (p.2.2 + z)))
  exact (hD.measurable.comp measurable_snd |>.pow_const _).smul
    ((HilbertVec.ofVecL d).continuous.measurable.comp (h₁.sub h₂))

private theorem reinsertion_load_norm_two_measurable {Ω X E : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (η : Measure X) [SFinite η] {K : Ω → X → E}
    (hK : Measurable (Function.uncurry K)) :
    Measurable (fun ω => eLpNorm (K ω) 2 η) := by
  have he (ω : Ω) : eLpNorm (K ω) 2 η =
      (∫⁻ xy, ‖K ω xy‖ₑ ^ (2 : ℝ) ∂η) ^ (1 / 2 : ℝ) := by
    have hm : Measurable (K ω) := hK.comp measurable_prodMk_left
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [he]
  exact ((hK.enorm.pow_const (2 : ℝ)).lintegral_prod_right' (ν := η)).pow_const _

private theorem reinsertion_frac_load_measurable {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (z : Vec d) (j : ℤ)
    {G : Ω → Vec d → Vec d} (hG : Measurable (Function.uncurry G)) :
    Measurable (fun ω => blockFractionalSeminorm z j (G ω)) := by
  let Q := originCube d j
  let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  let K (ω : Ω) := cubeEuclideanWspKernel s FiniteLpExponent.two (fun x => G ω (x + z))
  have hK : Measurable (Function.uncurry K) := reinsertion_load_kernel_measurable z s hG
  change Measurable (fun ω => eLpNorm (K ω) FiniteLpExponent.two.exponent
    (Gagliardo.gagliardoCubeMeasure Q))
  rw [FiniteLpExponent.two_exponent]
  exact reinsertion_load_norm_two_measurable _ hK

/-- The fractional load norm depends only on the values inside its cube. -/
theorem reinsertion_frac_load_eqOn {d : ℕ} (z : Vec d) (j : ℤ)
    {F G : Vec d → Vec d} (he : Set.EqOn G F (openCube z ((3 : ℝ) ^ j))) :
    blockFractionalSeminorm z j G = blockFractionalSeminorm z j F := by
  let Q := originCube d j
  let : SFinite (cubeMeasure Q) := by unfold cubeMeasure; infer_instance
  have hcg : (fun x => G (x + z)) =ᵐ[cubeMeasure Q] fun x => F (x + z) := by
    have hν : cubeMeasure Q = volume.restrict (openCubeSet Q) := by
      rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    rw [hν]
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet Q)] with x hx
    apply he
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, mem_translateSet_iff_sub_mem,
      add_sub_cancel_right]
    exact hx
  have h₁ := Measure.quasiMeasurePreserving_fst.ae_eq_comp
    (μa := (normalizedCubeMeasure Q).prod (cubeMeasure Q))
    (Gagliardo.ae_normalizedCubeMeasure_iff.2 hcg)
  have h₂ := Measure.quasiMeasurePreserving_snd.ae_eq_comp
    (μa := (normalizedCubeMeasure Q).prod (cubeMeasure Q)) hcg
  apply eLpNorm_congr_ae
  change _ =ᵐ[(normalizedCubeMeasure Q).prod (cubeMeasure Q)] _
  filter_upwards [h₁, h₂] with xy hx hy
  change G (xy.1 + z) = F (xy.1 + z) at hx
  change G (xy.2 + z) = F (xy.2 + z) at hy
  simp only [cubeEuclideanWspKernel_apply, hx, hy]

/-- The scaled Hölder and fractional seminorms of a continuous load are
a.e. measurable if the load has a jointly measurable version on its cube. -/
theorem reinsertion_load_seminorm_aemeasurable {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω} (m j : ℤ) (z : Vec d) (σ β : ℝ)
    (F G : Ω → Vec d → Vec d) (hG : Measurable (Function.uncurry G)) :
    let U := openCube z ((3 : ℝ) ^ j)
    (∀ᵐ ω ∂μ, Set.EqOn (G ω) (F ω) U ∧ ContinuousOn (F ω) U) →
      AEMeasurable (fun ω => ENNReal.ofReal σ⁻¹ *
        (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F ω) +
        ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j (F ω))) μ := by
  intro U he
  have hU : IsOpen U := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isOpen
  have hH := reinsertion_load_holder_aemeasurable hU (1 - β)
    (F := fun ω => HilbertVec.ofVec ∘ F ω) (G := fun ω => HilbertVec.ofVec ∘ G ω)
    ((HilbertVec.ofVecL d).continuous.measurable.comp hG)
    (he.mono fun ω h => ⟨fun _ hx => congrArg HilbertVec.ofVec (h.1 hx),
      (HilbertVec.ofVecL d).continuous.comp_continuousOn h.2⟩)
  have hR := (reinsertion_frac_load_measurable z j hG).aemeasurable.congr
    (he.mono fun ω h => reinsertion_frac_load_eqOn z j h.1)
  exact aemeasurable_const.mul ((aemeasurable_const.mul hH).add (aemeasurable_const.mul hR))

end SpontaneousStochasticity.Reinsert
