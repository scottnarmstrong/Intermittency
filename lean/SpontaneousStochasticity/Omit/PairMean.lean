module

public import SpontaneousStochasticity.Omit.StationaryAverage
public import SpontaneousStochasticity.Grad.BoundedSolve
public import SpontaneousStochasticity.Omit.SliceL2
import SpontaneousStochasticity.Shell.Actions

/-! # The mixed comparison pairing of box-averaged slopes -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open scoped ENNReal InnerProductSpace

/-- Only one gradient's oscillation enters the covariance correction.
The unchanged second factor is the full stationary comparison gradient. -/
theorem omission_comparison_slope_pair_error {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (p q : ShellGradientL2 P) {V : ShellSequence d → ℝ} (hV : MemLp V 2 P.toMeasure)
    (h : ∀ᵐ ω ∂P.toMeasure,
      let a := omissionStationaryAverage hP η p
      let f := fun x => shellRealization p ω x - a ω
      MemLp f 2 η ∧ eLpNorm f 2 η ≤ ‖V ω‖ₑ) :
    let a := omissionStationaryAverage hP η p
    let b := omissionStationaryAverage hP η q
    ENNReal.ofReal |⟪a, b⟫_ℝ - ⟪p, q⟫_ℝ| ≤ eLpNorm V 2 P.toMeasure * eLpNorm q 2 P.toMeasure := by
  intro a b
  let μ := P.toMeasure
  let Psp : ShellSequence d × Vec d → HilbertVec d := Function.uncurry (shellRealization (⇑p))
  let Qsp : ShellSequence d × Vec d → HilbertVec d := Function.uncurry (shellRealization (⇑q))
  let A : ShellSequence d × Vec d → HilbertVec d := fun v => a v.1
  have hp := memLp_shellRealization (Lp.memLp p) hP η
  have hq := memLp_shellRealization (Lp.memLp q) hP η
  have ha : MemLp A 2 (μ.prod η) := (Lp.memLp a).comp_measurePreserving measurePreserving_fst
  have hf : MemLp (A - Psp) 2 (μ.prod η) := ha.sub hp
  have hD (ω : ShellSequence d) (x : Vec d) : (A - Psp) (ω, x) = -(shellRealization p ω x - a ω) := by
    exact (neg_sub _ _).symm
  have hslice : ∀ᵐ ω ∂μ, MemLp (fun x => (A - Psp) (ω, x)) 2 η ∧
      eLpNorm (fun x => (A - Psp) (ω, x)) 2 η ≤ ‖V ω‖ₑ := by
    filter_upwards [h] with ω hω
    rw [show (fun x => (A - Psp) (ω, x)) = -(fun x => shellRealization p ω x - a ω) from funext (hD ω),
      eLpNorm_neg]
    exact ⟨hω.1.neg, hω.2⟩
  have hnorm := omission_product_l2_le_slice_majorant hf hV hslice
  have hqnorm : eLpNorm Qsp 2 (μ.prod η) = eLpNorm q 2 μ := by
    let T := Function.uncurry (shellRealization (id : ShellSequence d → ShellSequence d))
    have hT : MeasurePreserving T (μ.prod η) μ :=
      ⟨measurable_shellRealization measurable_id, by rw [map_shell_shift_prod hP η, measure_univ, one_smul]⟩
    exact eLpNorm_comp_measurePreserving (Lp.stronglyMeasurable q).aestronglyMeasurable hT
  obtain ⟨_, hpair⟩ := omission_inner_integral_bound hf hq
  obtain ⟨hAB, _⟩ := omission_inner_integral_bound ha hq
  obtain ⟨hPQ, _⟩ := omission_inner_integral_bound hp hq
  have hqint : Integrable Qsp (μ.prod η) := hq.integrable (by norm_num)
  have heA : (∫ y, ⟪A y, Qsp y⟫_ℝ ∂(μ.prod η)) = ⟪a, b⟫_ℝ := by
    rw [integral_prod _ hAB, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [omissionStationaryAverage_ae hP η q, hqint.prod_right_ae] with ω hb hqω
    change (∫ x, ⟪a ω, Qsp (ω, x)⟫_ℝ ∂η) = ⟪a ω, b ω⟫_ℝ
    rw [integral_inner hqω, hb]
    rfl
  have heP : (∫ y, ⟪Psp y, Qsp y⟫_ℝ ∂(μ.prod η)) = ⟪p, q⟫_ℝ := by
    rw [integral_prod_symm _ hPQ, L2.inner_def]
    have he (x : Vec d) : (∫ ω, ⟪Psp (ω, x), Qsp (ω, x)⟫_ℝ ∂μ) =
        ∫ ω, ⟪p ω, q ω⟫_ℝ ∂μ := by
      let g := fun ω => ⟪p ω, q ω⟫_ℝ
      have hmp := Shell.measurePreserving_translate hP x
      have hg : AEStronglyMeasurable g (Measure.map (ShellField.translateSequence x) μ) :=
        hmp.map_eq.symm ▸ (L2.integrable_inner p q).aestronglyMeasurable
      have hmap := integral_map hmp.measurable.aemeasurable hg
      rw [hmp.map_eq] at hmap
      exact hmap.symm
    change (∫ x, ∫ ω, ⟪Psp (ω, x), Qsp (ω, x)⟫_ℝ ∂μ ∂η) = _
    simp_rw [he]
    simp [μ]
  rw [← heA, ← heP, ← integral_sub hAB hPQ]
  simp_rw [← inner_sub_left]
  exact hpair.trans (mul_le_mul' hnorm hqnorm.le)

end SpontaneousStochasticity.Omit
