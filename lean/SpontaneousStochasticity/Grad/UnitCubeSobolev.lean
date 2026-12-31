module

public import Homogenization.Sobolev.Foundations.H1Graph.CoerciveHilbert
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import Homogenization.Sobolev.CubeEmbedding.LimitFiniteP
import Homogenization.Sobolev.W1p.FiniteMeasureDowngrade
import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # A bounded embedding above the square-integrable exponent

Use the finite-exponent Sobolev inequality at derivative exponent
(2d/(d+1)). This yields an exponent strictly above two in dimension two
as well as in all higher dimensions.
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

local notation "Q₀" => openCube (0 : Vec d) 1

private theorem unitCube_probability : IsProbabilityMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := by
  constructor
  rw [volumeMeasureOn, Measure.restrict_apply_univ, Classical.volume_openCube_side _ zero_lt_one]
  simp

local instance : IsProbabilityMeasure (volumeMeasureOn (Q₀ : Set (Vec d))) := unitCube_probability

private theorem unitCube_value_norm (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) :
    eLpNorm (H1CoerciveHilbert.value z) 2 (volumeMeasureOn Q₀) ≤ ENNReal.ofReal ‖z‖ := by
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le _ z.1)

private theorem unitCube_grad_norm (z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d)))) (i : Fin d) :
    eLpNorm (fun x => H1CoerciveHilbert.gradient z x i) 2 (volumeMeasureOn Q₀) ≤
      ENNReal.ofReal ‖z‖ := by
  have hc : Continuous (fun w : HilbertVec d => w i) :=
    (continuous_apply i).comp (HilbertVec.continuousLinearEquivVec d).continuous
  calc
    _ ≤ eLpNorm (H1CoerciveHilbert.gradient z) 2 (volumeMeasureOn Q₀) :=
      eLpNorm_mono ((hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))) fun x => by
        simpa only [Real.norm_eq_abs] using HilbertVec.abs_apply_le_norm (H1CoerciveHilbert.gradient z x) i
    _ ≤ _ := by
      rw [← Lp.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le _ z.1)

private theorem unitCube_sobolev_of_exponents (hd : 0 < d) {p s : FiniteLpExponent}
    (hpd : p.exponent.toReal < d) (hp₂ : p.exponent ≤ 2)
    (hps : s.exponent.toReal⁻¹ = p.exponent.toReal⁻¹ - (d : ℝ)⁻¹) :
    ∃ B : ℝ≥0, ∀ z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))),
      eLpNorm (H1CoerciveHilbert.value z) s.exponent (volumeMeasureOn Q₀) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal ‖z‖ := by
  obtain ⟨C, _, hC⟩ := cubeSobolevEmbedding_finiteLp hd p hpd
  refine ⟨C * (d + 1), fun z => ?_⟩
  let u := (H1CoerciveHilbert.toH1MeanZeroFunction z).toH1Function
  have uval : u.toFun =ᵐ[volumeMeasureOn Q₀] H1CoerciveHilbert.value z := by
    have hu := H1CoerciveHilbert.toH1MeanZeroFunction_toScalarL2 z
    exact u.coeFn_toScalarL2.symm.trans (congrArg (fun v : ScalarL2 Q₀ => (v : Vec d → ℝ)) hu).eventuallyEq
  have ugrad : (fun x => HilbertVec.ofVec (u.grad x)) =ᵐ[volumeMeasureOn Q₀]
      H1CoerciveHilbert.gradient z := by
    have hg := H1CoerciveHilbert.toH1MeanZeroFunction_gradToHilbertVectorL2 z
    exact u.coeFn_gradToHilbertVectorL2.symm.trans
      (congrArg (fun v : HilbertVectorL2 Q₀ => (v : Vec d → HilbertVec d)) hg).eventuallyEq
  have hu (i : Fin d) : eLpNorm (fun x => u.grad x i) p.exponent (volumeMeasureOn Q₀) ≤
      ENNReal.ofReal ‖z‖ := by
    have he : (fun x => u.grad x i) =ᵐ[volumeMeasureOn Q₀]
        fun x => H1CoerciveHilbert.gradient z x i := ugrad.fun_comp fun w => w i
    rw [eLpNorm_congr_ae he]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp₂).trans (unitCube_grad_norm z i)
  have hv : eLpNorm u.toFun p.exponent (volumeMeasureOn Q₀) ≤ ENNReal.ofReal ‖z‖ := by
    rw [eLpNorm_congr_ae uval]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp₂).trans (unitCube_value_norm z)
  have hs (v : H1Function (Q₀ : Set (Vec d))) :
      eLpNorm v.toFun s.exponent (volumeMeasureOn Q₀) ≤
        (C : ℝ≥0∞) * ((∑ i, eLpNorm (fun x => v.grad x i) p.exponent (volumeMeasureOn Q₀)) +
          eLpNorm v.toFun p.exponent (volumeMeasureOn Q₀)) := by
    revert v
    rw [FractionalNecas.necas_cube_eq_axisCube]
    intro v
    let : IsFiniteMeasure (volumeMeasureOn (axisCube (FractionalNecas.necasCubeCorner (0 : Vec d) 1) 1)) :=
      (isOpenBoundedConvexDomain_axisCube _ _).isFiniteMeasure_restrict_volume
    simpa only [inv_one, ENNReal.ofReal_one, one_mul, H1Function.toW1pOfExponentLETwo_toFun,
      H1Function.toW1pOfExponentLETwo_grad] using
      hC s hps _ 1 zero_lt_one (v.toW1pOfExponentLETwo p hp₂)
  rw [← eLpNorm_congr_ae (p := s.exponent) uval]
  refine (hs u).trans ?_
  push_cast
  rw [mul_assoc, add_mul, one_mul]
  gcongr
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hu i)

theorem exists_unitCube_sobolev_above_two (hd : 2 ≤ d) :
    ∃ s : ℝ, 2 < s ∧ ∃ B : ℝ≥0,
      ∀ z : H1CoerciveHilbertSpace (U := (Q₀ : Set (Vec d))),
        eLpNorm (H1CoerciveHilbert.value z) (ENNReal.ofReal s) (volumeMeasureOn Q₀) ≤
          (B : ℝ≥0∞) * ENNReal.ofReal ‖z‖ := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let p₀ := 2 * (d : ℝ) / ((d : ℝ) + 1)
  let s₀ := 2 * (d : ℝ) / ((d : ℝ) - 1)
  have hp₁ : 1 < p₀ := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hp₂ : p₀ ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hpd : p₀ < d := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hs₂ : 2 < s₀ := (lt_div_iff₀ (by linarith)).2 (by linarith)
  let p : FiniteLpExponent := ⟨ENNReal.ofReal p₀, by simpa using hp₁, ENNReal.ofReal_lt_top⟩
  let s : FiniteLpExponent := ⟨ENNReal.ofReal s₀, by simpa using (lt_trans one_lt_two hs₂), ENNReal.ofReal_lt_top⟩
  have hp : p.exponent.toReal = p₀ := ENNReal.toReal_ofReal (by linarith)
  have hs : s.exponent.toReal = s₀ := ENNReal.toReal_ofReal (by linarith)
  have hps : s.exponent.toReal⁻¹ = p.exponent.toReal⁻¹ - (d : ℝ)⁻¹ := by
    rw [hp, hs]
    dsimp [p₀, s₀]
    simp only [inv_div]
    field_simp
    ring
  refine ⟨s₀, hs₂, unitCube_sobolev_of_exponents (by omega) (hp ▸ hpd) ?_ hps⟩
  simpa only [p, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp₂

end SpontaneousStochasticity.Grad
