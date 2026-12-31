module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Prelim.Pullback.Environment
public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Prelim.Pullback.Cells

/-!
# Translations of the environment and the coarse slope

AZ Lemma `l.so.slopes` also holds when the parent of the configuration is replaced by an
unrotated window (`sections/11-second-order.tex:51,54`). The translation `ω ↦ ω^{I,y}`
preserves `𝓕_{≤l}`, the completed law and hence the conditional expectation given `𝓕_{≤l}`,
and it carries the cell moment of a cube to that of the translated cube.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

/-- `j_k^{I,y}(z) = j_k(z + y)`. -/
theorem so_envPull_one_apply (y : Vec d) (ω : ℤ → ShellField d) (k : ℤ) (z : Vec d) :
    envPull 1 y ω k z = ω k (z + y) := by
  have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
  have h2 : matVecMul (1 : Mat d) (z + y) = z + y := Matrix.one_mulVec _
  change shellPull 1 y (ω k) z = _
  rw [shellPull_apply, rigidPull, h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem so_envPull_one_add (y y' : Vec d) (ω : ℤ → ShellField d) :
    envPull 1 y (envPull 1 y' ω) = envPull 1 (y + y') ω :=
  funext fun k ↦ ShellField.ext fun z ↦ by
    simp only [so_envPull_one_apply, add_assoc]

theorem so_envPull_one_zero (ω : ℤ → ShellField d) : envPull 1 0 ω = ω :=
  funext fun k ↦ ShellField.ext fun z ↦ by rw [so_envPull_one_apply, add_zero]

/-- Translations preserve the completed law. -/
theorem so_measurePreserving_completed (M : ABKModel d) (hrot : IsRotationInvariant M)
    (y : Vec d) :
    @MeasurePreserving _ _ (completedSigma M) (completedSigma M) (envPull 1 y)
      (completedLaw M) (completedLaw M) := by
  have hmp : MeasurePreserving (envPull (d := d) 1 y) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) y⟩
  have hm : @Measurable _ _ (completedSigma M) (completedSigma M) (envPull (d := d) 1 y) :=
    fun s hs ↦ NullMeasurableSet.preimage (s := s) hs hmp.quasiMeasurePreserving
  refine @MeasurePreserving.mk _ _ (completedSigma M) (completedSigma M) _ _ _ hm ?_
  refine @Measure.ext _ (completedSigma M) _ _ fun s hs ↦ ?_
  rw [@Measure.map_apply _ _ (completedSigma M) (completedSigma M) (completedLaw M) _ hm s hs]
  exact hmp.measure_preimage hs

/-- A property which holds a.e. holds a.e. in the translated environment. -/
theorem so_ae_translate (M : ABKModel d) (hrot : IsRotationInvariant M) (y : Vec d)
    {P : (ℤ → ShellField d) → Prop} (h : ∀ᵐ ω ∂completedLaw M, P ω) :
    ∀ᵐ ω ∂completedLaw M, P (envPull 1 y ω) := by
  have hmp : MeasurePreserving (envPull (d := d) 1 y) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) y⟩
  exact ae_iff.2 (hmp.quasiMeasurePreserving.preimage_null (ae_iff.1 h))

/-- Translations carry the shells in `U` to those in `U'` if `U + y ⊆ U'`. -/
theorem so_measurable_sigmaLE_of_add_mem (M : ABKModel d) (hrot : IsRotationInvariant M) (l : ℤ)
    {y : Vec d} {U U' : Set (Vec d)} (h : ∀ x ∈ U, x + y ∈ U') :
    @Measurable _ _ (sigmaLE M l U') (sigmaLE M l U) (envPull (d := d) 1 y) := by
  have hmp : MeasurePreserving (envPull (d := d) 1 y) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) y⟩
  refine measurable_iff_comap_le.2 ?_
  unfold sigmaLE completion
  rw [MeasurableSpace.comap_sup]
  refine sup_le (le_trans ?_ le_sup_left) ?_
  · simp only [MeasurableSpace.comap_iSup]
    refine iSup₂_le fun k hk ↦ iSup₂_le fun x hx ↦ ?_
    have he : (fun ω : ℤ → ShellField d ↦ ω k x) ∘ envPull 1 y =
        fun ω ↦ ω k (x + y) := funext fun ω ↦ so_envPull_one_apply y ω k x
    rw [MeasurableSpace.comap_comp, he]
    exact le_iSup₂_of_le k hk (le_iSup₂_of_le (x + y) (h x hx) le_rfl)
  · rw [MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    refine le_sup_right (α := MeasurableSpace (ℤ → ShellField d)) _
      (MeasurableSpace.measurableSet_generateFrom ?_)
    exact (hmp.measure_preimage (NullMeasurableSet.of_null hs)).trans hs

/-- Translations are measurable for `𝓕_{≤l}`. -/
theorem so_measurable_sigmaLE (M : ABKModel d) (hrot : IsRotationInvariant M) (l : ℤ)
    (y : Vec d) :
    @Measurable _ _ (sigmaLE M l Set.univ) (sigmaLE M l Set.univ) (envPull (d := d) 1 y) :=
  so_measurable_sigmaLE_of_add_mem M hrot l fun _ _ ↦ Set.mem_univ _

/-- Conditional expectations given `𝓕_{≤l}` commute with translations. -/
theorem so_condLExp_translate (M : ABKModel d) (hrot : IsRotationInvariant M) (l : ℤ)
    (y : Vec d) {f : (ℤ → ShellField d) → ℝ≥0∞}
    (hf : Measurable[completedSigma M] f) :
    @condLExp _ (completedSigma M) (sigmaLE M l Set.univ) (completedLaw M)
        (fun ω ↦ f (envPull 1 y ω)) =ᵐ[completedLaw M]
      fun ω ↦ @condLExp _ (completedSigma M) (sigmaLE M l Set.univ) (completedLaw M) f
        (envPull 1 y ω) := by
  have hG := sigmaLE_le_completedSigma M l Set.univ
  have hmp := so_measurePreserving_completed M hrot y
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  refine (ae_eq_condLExp hG (completedLaw M) _
    ((measurable_condLExp _ _ _).comp (so_measurable_sigmaLE M hrot l y)) fun s hs ↦ ?_).symm
  set t := envPull (d := d) 1 (-y) ⁻¹' s with ht
  have htm : MeasurableSet[sigmaLE M l Set.univ] t := so_measurable_sigmaLE M hrot l (-y) hs
  have hst : envPull 1 y ⁻¹' t = s := by
    ext ω
    rw [ht, Set.mem_preimage, Set.mem_preimage, so_envPull_one_add, neg_add_cancel,
      so_envPull_one_zero]
  simp only [Function.comp_def]
  rw [← hst, hmp.setLIntegral_comp_preimage (hG _ htm) hf,
    hmp.setLIntegral_comp_preimage (hG _ htm) ((measurable_condLExp _ _ _).mono hG le_rfl),
    setLIntegral_condLExp hG _ _ htm]

/-- The cell moment of the cube translated by `3^n w` is that of the cube in the translated
environment. -/
theorem so_windowCellMatrixMoment_translate [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) (w v : Fin d → ℤ) (e' : Vec d) (p : ℝ) (ω : ℤ → ShellField d) :
    windowCellMatrixMoment hν hl (w + v) e' p ω =
      windowCellMatrixMoment hν hl v e' p
        (envPull 1 ((3 : ℝ) ^ n • fun i ↦ (w i : ℝ)) ω) := by
  let E : {z' : Fin d → ℤ | z' - v ∈ cellIndex d n (l - 2)} ≃
      {z' : Fin d → ℤ | z' - (w + v) ∈ cellIndex d n (l - 2)} :=
    (Equiv.addLeft w).subtypeEquiv fun z ↦ by
      change z - v ∈ cellIndex d n (l - 2) ↔ w + z - (w + v) ∈ cellIndex d n (l - 2)
      rw [add_sub_add_left_eq_sub]
  rw [windowCellMatrixMoment, windowCellMatrixMoment, ← finsum_comp_equiv E]
  refine congrArg (· / _) (finsum_congr fun z ↦ ?_)
  set y := z.1 - v with hy
  have hz : z.1 = v + y := by rw [hy, add_sub_cancel]
  have hy0 : y - 0 ∈ cellIndex d n (l - 2) := by
    rw [sub_zero]
    exact z.2
  have hadd : ∀ u : Fin d → ℤ, u + y - u ∈ cellIndex d n (l - 2) := fun u ↦ by
    rw [add_sub_cancel_left]
    exact z.2
  have key : ∀ (c u u' : Fin d → ℤ) (hu : u - c ∈ cellIndex d n (l - 2)), u = u' →
      ∀ (hu' : u' - c ∈ cellIndex d n (l - 2)) (η : ℤ → ShellField d),
        cellMatrix hν hl hu η = cellMatrix hν hl hu' η := by
    rintro c u u' hu rfl hu' η
    rfl
  have h1 : (E z).1 = w + v + y := by
    change w + z.1 = _
    rw [hz, add_assoc]
  rw [key _ _ _ (E z).2 h1 (hadd _), key _ _ _ z.2 hz (hadd _),
    cellMatrix_translate hν hl (w + v) hy0 (hadd _), cellMatrix_translate hν hl v hy0 (hadd _),
    so_envPull_one_add]
  have h : ((3 : ℝ) ^ n • fun i ↦ (((w + v) i : ℤ) : ℝ)) =
      ((3 : ℝ) ^ n • fun i ↦ (v i : ℝ)) + (3 : ℝ) ^ n • fun i ↦ (w i : ℝ) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h]

end AnomalousScaling.SecondOrder
