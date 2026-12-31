module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Energy.AverageMoment
import Homogenization.Sobolev.H1.Algebra.H1Function
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The radial energy of a local correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces FractionalNecas Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_grad_memLp_necas {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube z r)) :
    MemLp (fun x => HilbertVec.ofVec (u.grad x)) 2 (necasCubeMeasure z r) := by
  have h := (Lp.memLp u.gradToHilbertVectorL2).ae_eq u.coeFn_gradToHilbertVectorL2
  rw [necas_cube_measure_eq_restrict z hr]
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- The energy factor in the physical radial budget is the extended-real
version of the normalized gradient norm in the block energy theorem. -/
theorem reinsertion_physical_energy_eq {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (ν σ : ℝ) (hνσ : 0 ≤ ν / σ) (u : H1Function (openCube z r)) :
    (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec (u.grad x)) 2 (necasCubeMeasure z r) =
      ENNReal.ofReal (Energy.blockNormalizedEnergy ν σ (openCube z r) u.grad) := by
  change _ = ENNReal.ofReal (Real.sqrt (ν / σ) *
    normalizedL2On (openCube z r) (fun x => ‖HilbertVec.ofVec (u.grad x)‖))
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg hνσ (by norm_num),
    Energy.block_normalizedL2On_eq_eLpNorm z hr (reinsertion_grad_memLp_necas z hr u)]

private theorem reinsertion_grad_slice_norm_measurable {d : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (η : Measure (Vec d)) [SFinite η] {G : Ω → Vec d → HilbertVec d}
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun ω => eLpNorm (G ω) 2 η) := by
  have he (ω : Ω) : eLpNorm (G ω) 2 η = (∫⁻ x, ‖G ω x‖ₑ ^ (2 : ℝ) ∂η) ^ (1 / 2 : ℝ) := by
    have hm : Measurable (G ω) := hG.comp measurable_prodMk_left
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [he]
  exact ((hG.enorm.pow_const (2 : ℝ)).lintegral_prod_right' (ν := η)).pow_const _

private theorem reinsertion_normalized_energy_congr {d : ℕ} (ν σ : ℝ)
    {Q : Set (Vec d)} {f g : Vec d → Vec d} (h : f =ᵐ[volumeMeasureOn Q] g) :
    Energy.blockNormalizedEnergy ν σ Q f = Energy.blockNormalizedEnergy ν σ Q g := by
  have he : (∫ x in Q, ‖HilbertVec.ofVec (f x)‖ ^ 2) =
      ∫ x in Q, ‖HilbertVec.ofVec (g x)‖ ^ 2 :=
    integral_congr_ae (h.mono fun x hx => congrArg (fun a => ‖HilbertVec.ofVec a‖ ^ 2) hx)
  unfold Energy.blockNormalizedEnergy normalizedL2On volumeAverage
  rw [he]

/-- The energy of a correction is bounded by the two individual stationary
energies on its cube. This gives the order-20 factor of the first radial
budget using the order-64 estimates for the constituent potentials. -/
theorem reinsertion_physical_correction_energy_moment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : ℝ≥0∞) (hp : 1 ≤ p)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (ν σ : ℝ) (hνσ : 0 ≤ ν / σ) :
    let Q := openCube z r
    let η := necasCubeMeasure z r
    ∀ (u v : Ω → H1Function Q) (g g₀ : Ω → Vec d → Vec d),
    Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x))) →
    Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g₀ ω x))) →
    (∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volumeMeasureOn Q] g ω ∧ (v ω).grad =ᵐ[volumeMeasureOn Q] g₀ ω) →
    let D (G : Ω → Vec d → Vec d) (ω : Ω) := Energy.blockNormalizedEnergy ν σ Q (G ω)
    MemLp (D g) p μ → MemLp (D g₀) p μ →
    let Dδ (ω : Ω) := (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => HilbertVec.ofVec ((u ω - v ω).grad x)) 2 η
    MemLp Dδ p μ ∧ eLpNorm Dδ p μ ≤ eLpNorm (D g) p μ + eLpNorm (D g₀) p μ := by
  intro Q η u v g g₀ hg hg₀ he D hD hD₀ Dδ
  let G (ω : Ω) (x : Vec d) := HilbertVec.ofVec (g ω x)
  let G₀ (ω : Ω) (x : Vec d) := HilbertVec.ofVec (g₀ ω x)
  let C := (ENNReal.ofReal (ν / σ)) ^ (1 / 2 : ℝ)
  let : SFinite η := by
    change SFinite (necasCubeMeasure z r)
    rw [necas_cube_measure_eq_restrict z hr]
    infer_instance
  have hμ : η ≪ volumeMeasureOn Q := by
    change necasCubeMeasure z r ≪ volume.restrict (openCube z r)
    rw [necas_cube_measure_eq_restrict z hr]
    exact Measure.smul_absolutelyContinuous
  have hrep : ∀ᵐ ω ∂μ,
      (fun x => HilbertVec.ofVec ((u ω).grad x)) =ᵐ[η] G ω ∧
        (fun x => HilbertVec.ofVec ((v ω).grad x)) =ᵐ[η] G₀ ω :=
    he.mono fun _ h => ⟨(h.1.filter_mono hμ.ae_le).fun_comp HilbertVec.ofVec,
      (h.2.filter_mono hμ.ae_le).fun_comp HilbertVec.ofVec⟩
  have hsub (ω : Ω) : (fun x => HilbertVec.ofVec ((u ω - v ω).grad x)) =
      (fun x => HilbertVec.ofVec ((u ω).grad x)) - (fun x => HilbertVec.ofVec ((v ω).grad x)) := by
    funext x
    rw [H1Function.sub_grad]
    exact (HilbertVec.ofVecL d).map_sub _ _
  have hm : AEMeasurable Dδ μ := by
    have hG : Measurable (Function.uncurry (G - G₀)) := hg.sub hg₀
    have hm' : Measurable (fun ω => C * eLpNorm ((G - G₀) ω) 2 η) :=
      measurable_const.mul (reinsertion_grad_slice_norm_measurable η hG)
    refine hm'.aemeasurable.congr ?_
    filter_upwards [hrep] with ω ⟨hu, hv⟩
    change C * eLpNorm ((G - G₀) ω) 2 η = Dδ ω
    rw [show (G - G₀) ω = G ω - G₀ ω from rfl, eLpNorm_congr_ae (hu.sub hv).symm]
    change _ = C * _
    rw [hsub]
  have hle : ∀ᵐ ω ∂μ, ‖Dδ ω‖ₑ ≤ ‖((fun ω => ENNReal.ofReal (D g ω)) +
      (fun ω => ENNReal.ofReal (D g₀ ω))) ω‖ₑ := by
    filter_upwards [he] with ω ⟨hu, hv⟩
    have hD₁ : C * eLpNorm (fun x => HilbertVec.ofVec ((u ω).grad x)) 2 η =
        ENNReal.ofReal (D g ω) := by
      rw [reinsertion_physical_energy_eq z hr ν σ hνσ, reinsertion_normalized_energy_congr ν σ hu]
    have hD₂ : C * eLpNorm (fun x => HilbertVec.ofVec ((v ω).grad x)) 2 η =
        ENNReal.ofReal (D g₀ ω) := by
      rw [reinsertion_physical_energy_eq z hr ν σ hνσ, reinsertion_normalized_energy_congr ν σ hv]
    simp only [enorm_eq_self, Pi.add_apply]
    change C * _ ≤ _
    rw [hsub, ← hD₁, ← hD₂, ← mul_add]
    gcongr
    exact eLpNorm_sub_le (by norm_num)

  have ofD (A : Ω → ℝ) (hA : MemLp A p μ) : MemLp (fun ω => ENNReal.ofReal (A ω)) p μ ∧
      eLpNorm (fun ω => ENNReal.ofReal (A ω)) p μ ≤ eLpNorm A p μ := by
    have hMeas := (ENNReal.measurable_ofReal.comp_aemeasurable hA.aemeasurable).aestronglyMeasurable
    have hB := eLpNorm_mono_enorm (g := A) (p := p) hMeas fun ω => by
      rw [enorm_eq_self, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
    exact ⟨memLp_iff.mpr (hB.trans_lt hA.eLpNorm_lt_top), hB⟩
  have huₚ := ofD _ hD
  have hvₚ := ofD _ hD₀
  have hN := eLpNorm_mono_enorm_ae (p := p) hm.aestronglyMeasurable hle
  exact ⟨memLp_iff.mpr (hN.trans_lt (huₚ.1.add hvₚ.1).eLpNorm_lt_top),
    hN.trans ((eLpNorm_add_le hp).trans (add_le_add huₚ.2 hvₚ.2))⟩

end SpontaneousStochasticity.Reinsert
