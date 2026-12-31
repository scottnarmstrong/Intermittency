module

public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Frozen.exists_isContinuousVersion_leftBrownian
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Separable.ContVersion.Paths

/-! Proof of `MatrixChaos.exists_isContJointVersion_sepChaos`: Proposition 4.3(i): the separable ordered chaos has a
version measurable in `(ω, t, x)` and continuous in `t`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proof of Proposition 4.3(i), 08:12: the separable ordered chaos has a version which is
measurable in `(ω, t, x)` and continuous in `t`. -/
theorem exists_isContJointVersion_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β E' := by
  obtain ⟨F, hFm, hF⟩ := exists_isJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 hX β
  have hex (x : EuclideanSpace ℝ (Fin d)) :
      ∃ Y, IsContinuousVersion P Y (fun t => sepChaos hX β t x) := by
    obtain ⟨hG, he⟩ := sepChaos_eq_leftBrownian hd hS hΩ hne hk₀ hk₀1 hX β x
    simp only [he]
    exact exists_isContinuousVersion_leftBrownian hG β
  choose Y hY using hex
  have hF' (t : ℝ≥0) : Measurable (β := Fin d → Fin d → ℝ)
      fun p : Ω × EuclideanSpace ℝ (Fin d) => Matrix.of.symm (F t p.1 p.2) :=
    hFm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  obtain ⟨V, hVm, hV⟩ := Separable.exists_measurable_continuousMap_version (P := P)
    (E := Fin d → Fin d → ℝ) (fun t p => Matrix.of.symm (F t p.1 p.2))
    hF' (fun x ω => ⟨fun t => Matrix.of.symm (Y x t ω), (hY x).2.1 ω⟩) fun x t => by
      filter_upwards [hF.2 t x, (hY x).2.2 t] with ω h1 h2
      exact congrArg Matrix.of.symm (h1.trans h2.symm)
  have hev : Measurable (fun p : C(ℝ≥0, Fin d → Fin d → ℝ) × ℝ≥0 => p.1 p.2) :=
    continuous_eval.measurable
  have he : Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      Matrix.of (V (p.1, p.2.2) p.2.1)) :=
    (Matrix.measurable_of _ _ _).comp
      (hev.comp
        ((hVm.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst))
  refine ⟨fun t ω x => Matrix.of (V (ω, x) t), he, fun ω x => (V (ω, x)).continuous,
    fun t => he.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)),
    fun t x => ?_⟩
  filter_upwards [hV x, (hY x).2.2 t] with ω hω hYω
  exact (congrArg (fun p : C(ℝ≥0, Fin d → Fin d → ℝ) => Matrix.of (p t)) hω).trans hYω

end MatrixChaos.Provider
