module

public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Reversal.EndpointUniqueness
import MarkovProcess.Kernel.Lp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Lebesgue invariance and adjoint L² contractions from compact transition tests -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Markov
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory RealInnerProductSpace

local instance : Fact (1 ≤ (2 : ℝ≥0)) := ⟨by norm_num⟩

private theorem markov_endpoint_locallyFinite {d : ℕ} (K : Kernel (Vec d) (Vec d))
    [IsMarkovKernel K] : IsFiniteMeasureOnCompacts ((volume : Measure (Vec d)) ⊗ₘ K) := by
  refine ⟨fun S hS => ?_⟩
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  have hh : MeasurableSet (Prod.fst '' S) := (hS.image continuous_fst).measurableSet
  calc
    μ S ≤ μ (Prod.fst ⁻¹' (Prod.fst '' S)) := measure_mono (subset_preimage_image _ _)
    _ = μ.fst (Prod.fst '' S) := (Measure.map_apply measurable_fst hh).symm
    _ = volume (Prod.fst '' S) := by rw [Measure.fst_compProd]
    _ < ⊤ := (hS.image continuous_fst).measure_lt_top

private theorem markov_marginal_integral {d : ℕ} (L : Vec d → PathLaw d)
    (t : ℝ≥0) (K : Kernel (Vec d) (Vec d))
    (hK : ∀ x, (L x).toMeasure.map (ContinuousPath.eval t) = K x)
    (f : Vec d →ᵇ ℝ) (x : Vec d) :
    kernelIntegral K f x = ∫ w, f (w t) ∂(L x).toMeasure := by
  rw [kernelIntegral, ← hK x]
  exact integral_map (ContinuousPath.continuous_eval t).measurable.aemeasurable
    f.continuous.aestronglyMeasurable

private theorem markov_endpoint_pairing {d : ℕ} (L : Vec d → PathLaw d)
    (t : ℝ≥0) (K : Kernel (Vec d) (Vec d)) [IsMarkovKernel K]
    (hK : ∀ x, (L x).toMeasure.map (ContinuousPath.eval t) = K x)
    (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) :
    (∫ z, g z.1 * f z.2 ∂((volume : Measure (Vec d)) ⊗ₘ K)) =
      ∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure) := by
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  have hfst : MeasurePreserving (Prod.fst : Vec d × Vec d → Vec d) μ volume :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hint : Integrable (fun z : Vec d × Vec d => g z.1 * f z.2) μ := by
    have hgI := hfst.integrable_comp_of_integrable (g.continuous.integrable_of_hasCompactSupport hg)
    refine (hgI.norm.const_mul ‖f‖).mono'
      ((g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm z.2) (norm_nonneg _)
  rw [Measure.integral_compProd hint]
  simp_rw [integral_const_mul, ← markov_marginal_integral L t K hK f]
  rfl

private theorem markov_endpoint_swap {d : ℕ} (L R : Vec d → PathLaw d) (t : ℝ≥0)
    (K J : Kernel (Vec d) (Vec d)) [IsMarkovKernel K] [IsMarkovKernel J]
    (hK : ∀ x, (L x).toMeasure.map (ContinuousPath.eval t) = K x)
    (hJ : ∀ x, (R x).toMeasure.map (ContinuousPath.eval t) = J x)
    (hpair : ∀ f g : Vec d →ᵇ ℝ, HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure)) :
    (volume : Measure (Vec d)) ⊗ₘ K = ((volume : Measure (Vec d)) ⊗ₘ J).map Prod.swap := by
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  let ν := (volume : Measure (Vec d)) ⊗ₘ J
  let : IsFiniteMeasureOnCompacts μ := markov_endpoint_locallyFinite K
  let : IsFiniteMeasureOnCompacts ν := markov_endpoint_locallyFinite J
  let : IsFiniteMeasureOnCompacts (ν.map Prod.swap) :=
    Measure.IsFiniteMeasureOnCompacts.map ν (Homeomorph.prodComm (Vec d) (Vec d))
  apply Reversal.reversal_endpointMeasure_ext (μ := μ) (ν := ν.map Prod.swap)
  intro g f hg hf
  have htest : Continuous (fun z : Vec d × Vec d => g z.1 * f z.2) :=
    (g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  rw [integral_map measurable_swap.aemeasurable htest.aestronglyMeasurable]
  change (∫ z, g z.1 * f z.2 ∂μ) = ∫ z : Vec d × Vec d, g z.2 * f z.1 ∂ν
  have hmul (z : Vec d × Vec d) : g z.2 * f z.1 = f z.1 * g z.2 := mul_comm _ _
  simp_rw [hmul]
  exact (markov_endpoint_pairing L t K hK f g hg).trans
    ((hpair f g hf hg).trans (markov_endpoint_pairing R t J hJ g f hf).symm)

private theorem markov_preserve_of_endpoint_swap {d : ℕ}
    (K J : Kernel (Vec d) (Vec d)) [IsMarkovKernel K] [IsMarkovKernel J]
    (h : (volume : Measure (Vec d)) ⊗ₘ K = ((volume : Measure (Vec d)) ⊗ₘ J).map Prod.swap) :
    K ∘ₘ (volume : Measure (Vec d)) = volume := by
  rw [← Measure.snd_compProd, h, Measure.snd_map_swap, Measure.fst_compProd]

private theorem markov_integral_invariant {d : ℕ} (L : Vec d → PathLaw d) (t : ℝ≥0)
    (K : Kernel (Vec d) (Vec d)) [IsMarkovKernel K]
    (hK : ∀ x, (L x).toMeasure.map (ContinuousPath.eval t) = K x)
    (hstat : K ∘ₘ (volume : Measure (Vec d)) = volume) (f : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) :
    Integrable (fun x => ∫ w, f (w t) ∂(L x).toMeasure) volume ∧
      (∫ x, (∫ w, f (w t) ∂(L x).toMeasure)) = ∫ x, f x := by
  have hi : Integrable f (K ∘ₘ (volume : Measure (Vec d))) :=
    hstat.symm ▸ f.continuous.integrable_of_hasCompactSupport hf
  rw [Measure.comp_eq_comp_const_apply] at hi
  have hid := Kernel.integral_comp hi
  have hh := hi.integral_comp
  simp only [Kernel.const_apply] at hh hid
  rw [← Measure.comp_eq_comp_const_apply, hstat] at hid
  have he (x : Vec d) : (∫ y, f y ∂K x) = ∫ w, f (w t) ∂(L x).toMeasure :=
    markov_marginal_integral L t K hK f x
  simp_rw [he] at hh hid
  exact ⟨hh, hid.symm⟩

private noncomputable def markov_kernelL2 {d : ℕ} (K : Kernel (Vec d) (Vec d))
    (hsub : IsSubMarkovKernel K) (hstat : K ∘ₘ (volume : Measure (Vec d)) ≤ volume) :
    Lp ℝ 2 (volume : Measure (Vec d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Vec d)) :=
  kernelLpFinite volume K hsub hstat 2

private theorem markov_kernelL2_apply {d : ℕ} (K : Kernel (Vec d) (Vec d))
    (hsub : IsSubMarkovKernel K) (hstat : K ∘ₘ (volume : Measure (Vec d)) ≤ volume)
    (u : Lp ℝ 2 (volume : Measure (Vec d))) :
    (markov_kernelL2 K hsub hstat u : Vec d → ℝ) =ᵐ[volume] kernelIntegral K u :=
  coeFn_kernelLpFinite volume K hsub hstat 2 u

private theorem markov_pairing_L2 {d : ℕ}
    (K : Kernel (Vec d) (Vec d)) [IsMarkovKernel K]
    (hstat : K ∘ₘ (volume : Measure (Vec d)) = volume)
    (hsub : IsSubMarkovKernel K)
    (v u : Lp ℝ 2 (volume : Measure (Vec d))) :
    inner ℝ v (markov_kernelL2 K hsub hstat.le u) =
      ∫ z, v z.1 * u z.2 ∂((volume : Measure (Vec d)) ⊗ₘ K) := by
  let μ := (volume : Measure (Vec d)) ⊗ₘ K
  have hfst : MeasurePreserving (Prod.fst : Vec d × Vec d → Vec d) μ volume :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hsnd : MeasurePreserving (Prod.snd : Vec d × Vec d → Vec d) μ volume :=
    ⟨measurable_snd, (Measure.snd_compProd _ _).trans hstat⟩
  have hv : MemLp (fun z : Vec d × Vec d => v z.1) 2 μ := (Lp.memLp v).comp_measurePreserving hfst
  have hu : MemLp (fun z : Vec d × Vec d => u z.2) 2 μ := (Lp.memLp u).comp_measurePreserving hsnd
  have hi : Integrable (fun z : Vec d × Vec d => v z.1 * u z.2) μ := hv.integrable_mul hu
  rw [MeasureTheory.L2.inner_def, Measure.integral_compProd hi]
  simp_rw [integral_const_mul, Real.inner_apply]
  exact integral_congr_ae ((markov_kernelL2_apply K hsub hstat.le u).mono fun x hx => by
    change v x * ((markov_kernelL2 K hsub hstat.le u) x) =
      v x * (∫ y, u y ∂K x)
    rw [hx]
    rfl)

private theorem markov_dual_integrability {d : ℕ} (L R : Vec d → PathLaw d)
    (K J : SubMarkovKernelSemigroup (Vec d))
    (hK : IsStrongMarkovPathFamily L K) (hJ : IsStrongMarkovPathFamily R J)
    (hpair : ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure)) :
    selectedLebesgueDuality L R := by
  intro t f g hf hg
  let : IsMarkovKernel (K t) := hK.2.1.isMarkovKernel t
  let : IsMarkovKernel (J t) := hJ.2.1.isMarkovKernel t
  have hstat := markov_preserve_of_endpoint_swap (K t) (J t)
    (markov_endpoint_swap L R t (K t) (J t) (hK.2.2.2.1 t) (hJ.2.2.2.1 t) (hpair t))
  obtain ⟨hi, he⟩ := markov_integral_invariant L t (K t) (hK.2.2.2.1 t) hstat f hf
  exact ⟨hi, hpair t f g hf hg, he⟩

/-- Two conservative path families whose compact transition tests are dual
preserve Lebesgue measure and have mutually adjoint L² contractions. -/
theorem selected_duality_of_compact_pairing {d : ℕ} (L R : Vec d → PathLaw d)
    (K J : SubMarkovKernelSemigroup (Vec d))
    (hK : IsStrongMarkovPathFamily L K) (hJ : IsStrongMarkovPathFamily R J)
    (hpair : ∀ (t : ℝ≥0) (f g : Vec d →ᵇ ℝ), HasCompactSupport f → HasCompactSupport g →
      (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure)) :
    selectedLebesgueDuality L R ∧ selectedLebesgueDuality R L ∧
      ∀ t : ℝ≥0,
        let H := Lp ℝ 2 (volume : Measure (Vec d))
        ∃ U V : H →L[ℝ] H, ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 ∧
          (∀ u v : H, @inner ℝ H _ v (U u) = @inner ℝ H _ (V v) u) ∧
          ∀ (f : Vec d →ᵇ ℝ), HasCompactSupport f → ∀ u : H,
            (u : Vec d → ℝ) =ᵐ[volume] f →
              ((U u : Vec d → ℝ) =ᵐ[volume] fun x => ∫ w, f (w t) ∂(L x).toMeasure) ∧
              ((V u : Vec d → ℝ) =ᵐ[volume] fun x => ∫ w, f (w t) ∂(R x).toMeasure) := by
  have hpair' (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hf : HasCompactSupport f) (hg : HasCompactSupport g) :=
    (hpair t g f hg hf).symm
  refine ⟨markov_dual_integrability L R K J hK hJ hpair,
    markov_dual_integrability R L J K hJ hK hpair', ?_⟩
  intro t H
  let : IsMarkovKernel (K t) := hK.2.1.isMarkovKernel t
  let : IsMarkovKernel (J t) := hJ.2.1.isMarkovKernel t
  have he := markov_endpoint_swap L R t (K t) (J t) (hK.2.2.2.1 t) (hJ.2.2.2.1 t) (hpair t)
  have he' := markov_endpoint_swap R L t (J t) (K t) (hJ.2.2.2.1 t) (hK.2.2.2.1 t) (hpair' t)
  have hstat := markov_preserve_of_endpoint_swap (K t) (J t) he
  have hstat' := markov_preserve_of_endpoint_swap (J t) (K t) he'
  let U := markov_kernelL2 (K t) (K.isSubMarkovKernel t) hstat.le
  let V := markov_kernelL2 (J t) (J.isSubMarkovKernel t) hstat'.le
  refine ⟨U, V, norm_kernelLpFinite_le .., norm_kernelLpFinite_le .., ?_, ?_⟩
  · intro u v
    rw [← real_inner_comm (V v) u]
    change inner ℝ v (markov_kernelL2 (K t) _ _ u) =
      inner ℝ u (markov_kernelL2 (J t) _ _ v)
    rw [markov_pairing_L2 _ hstat, markov_pairing_L2 _ hstat', he,
      integral_map measurable_swap.aemeasurable]
    · simp only [Prod.swap, mul_comm]
    · have hfst : MeasurePreserving (Prod.fst : Vec d × Vec d → Vec d)
          (((volume : Measure (Vec d)) ⊗ₘ J t).map Prod.swap) volume :=
        ⟨measurable_fst, Measure.fst_map_swap.trans ((Measure.snd_compProd _ _).trans hstat')⟩
      have hsnd : MeasurePreserving (Prod.snd : Vec d × Vec d → Vec d)
          (((volume : Measure (Vec d)) ⊗ₘ J t).map Prod.swap) volume :=
        ⟨measurable_snd, Measure.snd_map_swap.trans (Measure.fst_compProd _ _)⟩
      exact ((Lp.aestronglyMeasurable v).comp_measurePreserving hfst).mul
        ((Lp.aestronglyMeasurable u).comp_measurePreserving hsnd)
  · intro f _ u huf
    refine ⟨(markov_kernelL2_apply _ _ _ _).trans ?_,
      (markov_kernelL2_apply _ _ _ _).trans ?_⟩
    · exact (kernelIntegral_congr_ae hstat.le huf).trans
        (Eventually.of_forall (markov_marginal_integral L t (K t) (hK.2.2.2.1 t) f))
    · exact (kernelIntegral_congr_ae hstat'.le huf).trans
        (Eventually.of_forall (markov_marginal_integral R t (J t) (hJ.2.2.2.1 t) f))

end SpontaneousStochasticity.Markov
