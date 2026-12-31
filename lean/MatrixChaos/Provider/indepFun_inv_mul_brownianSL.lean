module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Frozen.identDistrib_brownianSL
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Det.Basic
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Frozen.tensorC_chat_eq_one_and_tensorH_chat_eq_zero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Proof of `MatrixChaos.indepFun_inv_mul_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), second sentence: for `s, t ≥ 0`, `𝐅_t⁻¹ 𝐅_{t+s}` is independent of
`(𝐅_u)_{0 ≤ u ≤ t}` and has the law of `𝐅_s`. -/
theorem indepFun_inv_mul_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (s t : ℝ≥0) :
    IndepFun (fun ω => (brownianSL hG t ω)⁻¹ * brownianSL hG (t + s) ω)
        (fun ω (u : Set.Iic t) => brownianSL hG u ω) P ∧
      IdentDistrib (fun ω => (brownianSL hG t ω)⁻¹ * brownianSL hG (t + s) ω) (brownianSL hG s)
        P P :=
by
  obtain ⟨hrestart, hind⟩ := brownianSL_restart hd hG s t
  have hdet : ∀ᵐ ω ∂P, det (brownianSL hG t ω) = 1 := by
    have h := Brownian.ae_det_dyadicLimit hd (hG.transpose hd) 1 t
      (tendstoInL2_eulerProduct_transpose_brownianSL hG t)
    simpa only [det_transpose, tensorC_chat_eq_one_and_tensorH_chat_eq_zero.2,
      mul_zero, zero_mul, neg_zero, zero_div, Real.exp_zero] using h
  have heq : (fun ω => (brownianSL hG t ω)⁻¹ * brownianSL hG (t + s) ω) =ᵐ[P]
      brownianSL (hG.shift t) s := by
    filter_upwards [hrestart, hdet] with ω hr hdω
    rw [hr, ← mul_assoc, nonsing_inv_mul _ (hdω ▸ isUnit_one), one_mul]
  have hshiftIndep : IndepFun (brownianSL (hG.shift t) s)
      (fun ω (u : Set.Iic t) => brownianSL hG u ω) P := by
    rw [IndepFun_iff_Indep]
    apply indep_of_indep_of_le_right (indep_of_indep_of_le_left hind (le_iSup _ s))
    rw [MeasurableSpace.comap_process_pi]
    exact iSup_le fun u : Set.Iic t =>
      (measurable_brownianSL_augmentedFiltration hG u).comap_le.trans
        ((augmentedFiltration P G hG.measurable).mono u.property)
  have hshiftLaw : IdentDistrib (brownianSL (hG.shift t) s) (brownianSL hG s) P P :=
    (identDistrib_brownianSL (hG.shift t) hG (fun _ : Fin 1 => s)).comp
      (measurable_pi_apply 0)
  exact ⟨hshiftIndep.congr heq.symm .rfl,
    (IdentDistrib.of_ae_eq hshiftLaw.aemeasurable_fst heq.symm).symm.trans hshiftLaw⟩

end MatrixChaos.Provider
