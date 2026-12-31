module

public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Lengths.Gram.Basic
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.det_leftBrownian
import MatrixChaos.Frozen.leftBrownian_spec
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-! Proof of `MatrixChaos.martingale_gram_leftBrownian`: the restart property and
`E[𝐇ᵗ𝐇] = e^{cβ²t} Id`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem martingale_gram_leftBrownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ} (_hβ : β ≠ 0)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    (∀ i j, Martingale
      (fun (t : ℝ≥0) ω => (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) i j)
      (augmentedFiltration P G hG.measurable) P) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)).PosDef) ∧
    ∀ t : ℝ≥0, matrixIntegral P
      (fun ω => Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) = 1 := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hYH : ∀ t, Y t =ᵐ[P] leftBrownian hG β t := hY.2.2
  have hLp (t : ℝ≥0) (i j : Fin d) : MemLp (fun ω => Y t ω i j) 2 P :=
    ((leftBrownian_spec hG β t).1.1 i j).ae_eq <| (hYH t).mono fun ω hω => by simp only [hω]
  have hmean (t : ℝ≥0) : matrixIntegral P (fun ω => (Y t ω)ᵀ * Y t ω) =
      Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS.le hΩ hne hG β t]
    ext i j
    refine integral_congr_ae ?_
    filter_upwards [hYH t] with ω hω
    rw [hω]
  refine ⟨?_, ?_, fun t => ?_⟩
  · have hadp (t : ℝ≥0) (i j : Fin d) :
        StronglyMeasurable[augmentedFiltration P G hG.measurable t] fun ω => Y t ω i j := by
      have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
        inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
      have h := measurable_sup_nullSets_of_ae_eq
        ((augmentedFiltration P G hG.measurable).le t) (hY.1 t)
        (measurable_leftBrownian_augmentedFiltration hG β t) (hYH t)
      have hnull : augmentedFiltration P G hG.measurable t ⊔
          MeasurableSpace.generateFrom {a | MeasurableSet a ∧ P a = 0} =
          augmentedFiltration P G hG.measurable t := by
        change (_ ⊔ _) ⊔ _ = _ ⊔ _
        rw [sup_assoc, sup_idem]
      rw [hnull] at h
      have he : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A i j :=
        (measurable_pi_apply j).comp (measurable_pi_apply i)
      exact (he.comp h).stronglyMeasurable
    refine Lengths.martingale_gram _ (tensorC σS2 σΩ2 * β ^ 2) hadp hLp fun s t hst => ?_
    have hr := leftBrownian_restart hG β (t - s) s
    rw [add_tsub_cancel_of_le hst] at hr
    refine ⟨leftBrownian (hG.shift s) β (t - s), (leftBrownian (hG.shift s) β (t - s)).measurable,
      indep_of_indep_of_le_left hr.2 (le_iSup (fun u => MeasurableSpace.comap
        (leftBrownian (hG.shift s) β u) inferInstance) (t - s)),
      (leftBrownian_spec (hG.shift s) β (t - s)).1.1, ?_, ?_⟩
    · rw [Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS.le hΩ hne (hG.shift s),
        NNReal.coe_sub hst]
    · filter_upwards [hr.1, hYH s, hYH t] with ω h hs ht
      rw [ht, hs, h]
  · filter_upwards [det_leftBrownian hd hS.le hΩ hne hG β hY] with ω hω t
    have h : Function.Injective (Y t ω).mulVec :=
      mulVec_injective_iff_isUnit.2 <| (isUnit_iff_isUnit_det _).2 <|
        isUnit_iff_ne_zero.2 (hω t ▸ Real.exp_ne_zero _)
    have hp := PosDef.conjTranspose_mul_self (Y t ω) h
    rw [conjTranspose_eq_transpose_of_trivial] at hp
    exact hp.smul (Real.exp_pos _)
  · ext i j
    have h := congrFun (congrFun (hmean t) i) j
    simp only [matrixIntegral, of_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [integral_const_mul, h, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]

end MatrixChaos.Provider
