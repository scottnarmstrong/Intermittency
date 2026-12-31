module

public import MatrixChaos.Noise.Moments2.Products
public import MatrixChaos.Noise.Moments2.Step
import MatrixChaos.Noise.Moments.Increment
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Common.Law.NullSets

/-! Entrywise Gaussian moments for the linearized Euler step. -/

public section

open MeasureTheory ProbabilityTheory Filter Matrix TopologicalSpace
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- A spatial entry of the Euler update admits the predictable Schur variance bound. -/
theorem condMoments_noiseEuler_entry (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK2 k₀ 1 φ) (hE : IsJointVersion hX β E)
    (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) [IsFiniteMeasure (volume.restrict A)]
    {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΦm : Measurable Φ)
    {F : ℝ} (hΦ : ∀ x, frobNorm (Φ x) ≤ F) {s t : ℝ≥0} (hst : s ≤ t)
    (i j : Fin d) {p : ℝ} (hp : 2 ≤ p) :
    let a (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Φ x * (E s ω x)ᵀ) i j
    let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Y t ω x - Y s ω x) i j
    let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
    let ξ (ω : Ω) := ∫ x in A, a ω x * W ω x
    let v (ω : Ω) := |isoTensor d σS2 σΩ2 i j i j| *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
      ((t : ℝ) - s) * Real.exp (-(d : ℝ) * s) * ∫ x in A, a ω x ^ 2
    StronglyMeasurable[ℱ t] ξ ∧ MemLp ξ (ENNReal.ofReal p) P ∧ StronglyMeasurable[ℱ s] v ∧ (∀ ω, 0 ≤ v ω) ∧
      P[ξ | ℱ s] =ᵐ[P] 0 ∧ P[(fun ω => ξ ω ^ 2) | ℱ s] ≤ᵐ[P] v ∧
      P[(fun ω => |ξ ω| ^ p) | ℱ s] ≤ᵐ[P]
        fun ω => (∫ x, |x| ^ p ∂gaussianReal 0 1) * v ω ^ (p / 2) := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hk0 := Kernel.k2_apply_zero hk
  obtain ⟨hl, ha2, hf⟩ := noiseEuler_entry_integrability (μ := volume.restrict A)
    hd hS hΩ hne (SatisfiesK2.satisfiesK1 hd hk) hk0 hE hm he hΦm hΦ hst i j hp
  obtain ⟨hg, hind, h0, hcov⟩ :=
    noiseIncrement_entry_law hX (fun u x => (hm u).comp measurable_prodMk_right) he hst i j
  have hc := (Separable.contDiff_of_satisfiesK2 hk).continuous
  have hmk (x y : EuclideanSpace ℝ (Fin d)) : kernelK k₀ s x y ≤ kernelK k₀ t x y :=
    Separable.monotone_kernelK hc (Kernel.k2_nonneg hk) x y hst
  have hmW : Measurable (fun z : Ω × EuclideanSpace ℝ (Fin d) =>
      (Y t z.1 z.2 - Y s z.1 z.2) i j) := (hm t).eval_matrix.sub (hm s).eval_matrix
  let a (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Φ x * (E s ω x)ᵀ) i j
  let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Y t ω x - Y s ω x) i j
  have ha : Measurable (Function.uncurry a) := by
    simp only [a, Matrix.mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun l _ =>
      ((hΦm.comp measurable_snd).eval_matrix (i := i) (j := l)).mul
        ((hE.1 s).eval_matrix (i := j) (j := l))
  have hs (x) : Measurable[ℱ s] (fun ω => a ω x) := by
    have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have h := (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE s x).measurable
    let : MeasurableSpace Ω := ℱ s
    simp only [a, Matrix.mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun l _ => (h.eval.eval).const_mul (Φ x i l)
  have had (x) : Measurable[ℱ t] (fun ω => a ω x * W ω x) := by
    have ht := measurable_noise_version_past (hX := hX) (s := t)
      (fun r y => (hm r).comp measurable_prodMk_right) he le_rfl x
    have hs' := measurable_noise_version_past (hX := hX)
      (fun r y => (hm r).comp measurable_prodMk_right) he hst x
    let : MeasurableSpace Ω := ℱ t
    exact ((hs x).mono (ℱ.mono hst) le_rfl).mul ((ht.eval.eval).sub (hs'.eval.eval))
  have hξ := Energy.aestronglyMeasurable_spatialIntegral (P := P) (μ := volume.restrict A)
    (ℱ.le t) (D := fun ω x => a ω x * W ω x) (ha.mul hmW) had
  obtain ⟨f, hfm, heq⟩ := hξ
  have hf' := measurable_sup_nullSets_of_ae_eq (ℱ.le t)
    ((ha.mul hmW).stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable hfm.measurable heq
  refine ⟨(hf'.mono (sup_eq_left.mpr (le_sup_right : _ ≤ ℱ t)).le le_rfl).stronglyMeasurable, ?_⟩
  refine condMoments_noiseSchur_of_sections (one_le_two.trans hd) hk hst hA hmW hg h0
    (abs_nonneg _) (fun x y => ?_) hp hl ha2 hf (ℱ.le s) le_sup_right hind ha hs
  rw [hcov, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmk x y))]

end MatrixChaos.Noise
