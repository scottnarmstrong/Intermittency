module

public import MatrixChaos.Separable.Restart.Noise
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Law.Drivers
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.sepChaos_spec
import Mathlib.Topology.Instances.Matrix

/-! # Cocycle, adaptedness and band measurability for the separable chaos

The fixed-point Euler limits are the left Brownian Euler limits of their drivers.
The measurable spaces for the random fields below are the product measurable spaces.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem sepChaos_point (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀1 : k₀ 0 = 1) (β : ℝ) (u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    sepChaos hX β u x = leftBrownian (hX.isSlBrownian_apply hk₀1 x) β u :=
  ((sepChaos_spec hX β u x).2 _ (leftBrownian_spec (hX.isSlBrownian_apply hk₀1 x) β u).1).symm

private theorem restart_scale_cancel (r : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(r : ℝ)) • (Real.exp (r : ℝ) • x) = x := by
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- At each spatial point, the restarted chaos multiplies the earlier chaos on the left. -/
theorem sepChaos_restart_ae (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀ : SatisfiesK1 k₀)
    (hk₀1 : k₀ 0 = 1) (β : ℝ) (r t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (sepChaos hX β (r + t) x : Ω → Matrix (Fin d) (Fin d) ℝ) =ᵐ[P]
      fun ω => sepChaos (isSepNoise_restart hX r hk₀.1) β t (Real.exp (r : ℝ) • x) ω *
        sepChaos hX β r x ω := by
  let hG := hX.isSlBrownian_apply hk₀1 x
  have he : sepChaos (isSepNoise_restart hX r hk₀.1) β t (Real.exp (r : ℝ) • x) =
      leftBrownian (hG.shift r) β t := by
    refine ((sepChaos_spec (isSepNoise_restart hX r hk₀.1) β t _).2 _ ?_).symm
    simpa only [restart_scale_cancel] using (leftBrownian_spec (hG.shift r) β t).1
  rw [sepChaos_point hX hk₀1 β (r + t) x, sepChaos_point hX hk₀1 β r x, he]
  exact (leftBrownian_restart hG β t r).1

private theorem measurable_sepChaos_point_filtration (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀1 : k₀ 0 = 1) (β : ℝ) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s]
      (sepChaos hX β s x) := by
  rw [sepChaos_point hX hk₀1]
  refine (measurable_leftBrownian_augmentedFiltration
    (hX.isSlBrownian_apply hk₀1 x) β s).mono ?_ le_rfl
  change (_ ⊔ _) ≤ (_ ⊔ _)
  refine sup_le_sup_right (iSup₂_le fun u hu => ?_) _
  have hx : Measurable[MeasurableSpace.comap (X u) inferInstance] (fun ω => X u ω x) :=
    (measurable_pi_apply x).comp (Measurable.of_comap_le le_rfl)
  exact hx.comap_le.trans (le_iSup₂ (f := fun u (_ : u ≤ s) =>
    MeasurableSpace.comap (X u) inferInstance) u hu)

/-- Every jointly measurable version of the chaos is strongly measurable at a fixed
point for the null-augmented filtration of the entire driving field. -/
theorem stronglyMeasurable_sepChaos_filtration (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀1 : k₀ 0 = 1) (β : ℝ)
    {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s]
      (fun ω => E s ω x) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm : Measurable (fun ω => E s ω x) := (hE.1 s).comp (measurable_id.prodMk measurable_const)
  have he := measurable_sup_nullSets_of_ae_eq
    ((augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))).le s)
    hm (measurable_sepChaos_point_filtration hX hk₀1 β s x) (hE.2 s x)
  apply Measurable.stronglyMeasurable
  have hnull : (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s) ⊔
      MeasurableSpace.generateFrom {a | MeasurableSet a ∧ P a = 0} =
      augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s := by
    change (_ ⊔ _) ⊔ _ = _ ⊔ _
    rw [sup_assoc, sup_idem]
  rwa [hnull] at he

/-- At a point, the chaos of a band has the law of the left Brownian motion at the length
of the band, for any Brownian driver with the same tensor. -/
theorem identDistrib_sepChaos_band {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hG : IsSlBrownian P' G σS2 σΩ2) (β : ℝ) (s t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (sepChaos (isSepNoise_restart hX s hk₀.1) β (t - s) (Real.exp (s : ℝ) • x))
      (leftBrownian hG β (t - s)) P P' := by
  rw [sepChaos_point _ hk₀1]
  exact (IsSlBrownian.identDistrib_leftBrownian_fdd
    ((isSepNoise_restart hX s hk₀.1).isSlBrownian_apply hk₀1 _) hG β
    (fun _ : Fin 1 => t - s)).comp (measurable_pi_apply 0)

/-- The σ-algebra generated by the noise increments over a time band at the selected points. -/
@[expose] def sepBandNoise {I : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (s t : ℝ≥0) (x : I → EuclideanSpace ℝ (Fin d)) : MeasurableSpace Ω :=
  ⨆ u : Set.Icc s t, MeasurableSpace.comap (fun ω i => X u ω (x i) - X s ω (x i)) inferInstance

/-- Band chaos at the selected points is measurable for their band increments, augmented by
ambient measurable null sets. The codomain uses the product measurable space over the points. -/
theorem measurable_sepChaos_band {I : Type*} (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (β : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : I → EuclideanSpace ℝ (Fin d)) :
    Measurable[sepBandNoise X s t x ⊔ MeasurableSpace.generateFrom {a | MeasurableSet a ∧ P a = 0}]
      (fun ω i => sepChaos (isSepNoise_restart hX s hk₀.1) β (t - s)
        (Real.exp (s : ℝ) • x i) ω) := by
  rw [@measurable_pi_iff]
  intro i
  rw [sepChaos_point _ hk₀1]
  refine (measurable_leftBrownian_augmentedFiltration
    ((isSepNoise_restart hX s hk₀.1).isSlBrownian_apply hk₀1 (Real.exp (s : ℝ) • x i))
    β (t - s)).mono ?_ le_rfl
  change (_ ⊔ _) ≤ (_ ⊔ _)
  refine sup_le_sup_right (iSup₂_le fun u hu => ?_) _
  have hv : s + u ∈ Set.Icc s t := ⟨le_self_add, (add_le_add_right hu s).trans_eq
    (add_tsub_cancel_of_le hst)⟩
  let Z (ω : Ω) (j : I) := X (s + u) ω (x j) - X s ω (x j)
  have hZ : Measurable[MeasurableSpace.comap Z inferInstance] Z := Measurable.of_comap_le le_rfl
  have hx := (measurable_pi_apply i).comp hZ
  simp only [restart_scale_cancel]
  exact hx.comap_le.trans
    (le_iSup (fun v : Set.Icc s t => MeasurableSpace.comap
      (fun ω j => X v ω (x j) - X s ω (x j)) inferInstance) ⟨s + u, hv⟩)

/-- The band chaos field is independent of the null-augmented past at the start of the band. -/
theorem indep_sepChaos_band_past {I : Type*} (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (β : ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : I → EuclideanSpace ℝ (Fin d)) :
    Indep (MeasurableSpace.comap (fun ω i => sepChaos (isSepNoise_restart hX s hk₀.1) β
      (t - s) (Real.exp (s : ℝ) • x i) ω) inferInstance)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s) P := by
  have h := (Indep.sup_nullSets (indep_restart hX s).symm).symm
  refine indep_of_indep_of_le_left h ((measurable_sepChaos_band hX hk₀ hk₀1 β hst x).comap_le.trans ?_)
  refine sup_le_sup_right (iSup_le fun u => ?_) _
  rw [MeasurableSpace.comap_process_pi]
  refine iSup_le fun i => ?_
  have hsu : s + ((u : ℝ≥0) - s) = u := add_tsub_cancel_of_le u.2.1
  rw [← hsu]
  exact le_iSup_of_le ((u : ℝ≥0) - s) (le_iSup
    (fun y => MeasurableSpace.comap (fun ω => X (s + ((u : ℝ≥0) - s)) ω y - X s ω y)
      inferInstance) (x i))

end MatrixChaos.Separable
