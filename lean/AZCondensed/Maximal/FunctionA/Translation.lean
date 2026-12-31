module

public import AZCondensed.Frozen.Defs.maximalAverage
public import Algsuperdiff.Section4.Support.Events
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import Algsuperdiff.Section5.Support.Translation
import Algsuperdiff.Section3.Cutoff.Symmetry
import Homogenization.Book.Ch01.Theorems.NormScaling
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Translation of the maximal observation and its moments -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch01 (volumeAverage_translateSet_eq_comp_addRight)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- Translation by a spatial offset adds that offset to the cube centre. -/
theorem maximal_cube_shift (t y : Vec d) (i : ℤ) :
    translateSet t (cube y i) = cube (y + t) i := by
  ext x
  rw [mem_translateSet_iff_sub_mem, cube, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add]
  abel

private theorem maximal_euclideanBall_shift (t x : Vec d) (r : ℝ) :
    translateSet t (euclideanBall x r) = euclideanBall (x + t) r := by
  ext y
  rw [mem_translateSet_iff_sub_mem]
  change vecNormSq (y - t - x) < r ^ 2 ↔ vecNormSq (y - (x + t)) < r ^ 2
  rw [show y - t - x = y - (x + t) by abel]

private theorem maximal_shell_shift_cancel (t : Vec d) (ω : ℤ → ShellField d) :
    ShellField.translateSequence (-t) (ShellField.translateSequence t ω) = ω := by
  funext k
  exact ShellField.ext fun x ↦ by
    simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc,
      neg_add_cancel, add_zero]

/-- The canonical shrinking averages commute with translations. -/
theorem maximal_representative_shift (t : Vec d) (f : Vec d → ℝ) (x : Vec d) :
    shrinkingAverageLimit (fun v ↦ f (v + t)) x = shrinkingAverageLimit f (x + t) := by
  unfold shrinkingAverageLimit
  congr 1
  funext k
  unfold shrinkingBallAverage
  rw [average_eq, average_eq]
  rw [← maximal_euclideanBall_shift t x, Measure.real, Measure.real, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, volume_translateSet_eq, setIntegral_comp_addRight_translateSet]

private theorem maximal_observation_shift (t : Vec d) (n : ℤ) (e' : Vec d)
    (obs : Observation d n) (x : Vec d) (f : Vec d → ℝ) (G : Vec d → Vec d) :
    observationValue n e' obs x (shrinkingAverageLimit (fun v ↦ f (v + t))) (fun v ↦ G (v + t)) =
      observationValue n e' obs (x + t) (shrinkingAverageLimit f) G := by
  cases obs with
  | none =>
      simp only [observationValue]
      congr 1
      funext l
      change volumeAverage (cube x n) (fun v ↦ G (v + t) l) =
        volumeAverage (cube (x + t) n) (fun v ↦ G v l)
      rw [← maximal_cube_shift, volumeAverage_translateSet_eq_comp_addRight]
  | some rv =>
      simp only [observationValue, maximal_representative_shift]
      congr 2 <;> abel

private theorem maximal_holder_shift_le (t : Vec d) (U : Set (Vec d)) (f : Vec d → Vec d) :
    holderHalfSeminorm U (fun x ↦ f (x + t)) ≤ holderHalfSeminorm (translateSet t U) f := by
  unfold holderHalfSeminorm
  refine le_iInf₂ fun v hv ↦ (iInf₂_le (fun x ↦ v (x + t))
    ((measurePreserving_addRight_restrict_translateSet t U).quasiMeasurePreserving.ae hv)).trans ?_
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun hn ↦ ?_
  have hxt : x + t ∈ translateSet t U := by
    rwa [mem_translateSet_iff_sub_mem, add_sub_cancel_right]
  have hyt : y + t ∈ translateSet t U := by
    rwa [mem_translateSet_iff_sub_mem, add_sub_cancel_right]
  have hnt : x + t ≠ y + t := fun h ↦ hn (add_right_cancel h)
  rw [← show x + t - (y + t) = x - y by abel]
  exact le_iSup_of_le (x + t) (le_iSup_of_le hxt (le_iSup_of_le (y + t)
    (le_iSup_of_le hyt (le_iSup_of_le hnt le_rfl))))

private theorem maximal_holder_shift (t : Vec d) (U : Set (Vec d)) (f : Vec d → Vec d) :
    holderHalfSeminorm U (fun x ↦ f (x + t)) = holderHalfSeminorm (translateSet t U) f := by
  refine le_antisymm (maximal_holder_shift_le t U f) ?_
  have h := maximal_holder_shift_le (-t) (translateSet t U) (fun x ↦ f (x + t))
  have hs : translateSet (-t) (translateSet t U) = U := by
    ext x
    simp only [mem_translateSet_iff_sub_mem, sub_neg_eq_add, add_sub_cancel_right]
  simpa only [hs, add_assoc, neg_add_cancel, add_zero] using h

private theorem maximal_holder_congr {U : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict U] g) : holderHalfSeminorm U f = holderHalfSeminorm U g := by
  unfold holderHalfSeminorm
  simp only [show ∀ v : Vec d → Vec d, (v =ᵐ[volume.restrict U] f) ↔
    (v =ᵐ[volume.restrict U] g) from fun _ ↦ ⟨(·.trans h), (·.trans h.symm)⟩]

private theorem maximal_pair_pullback {U V : Set (Vec d)} (t : Vec d) (hV : V = translateSet t U)
    (M : ABKModel d) (i : ℤ) (a : CoeffField d) (u : H1Function V) (g : VectorL2 V)
    (h : IsNormalizedPair M i V a u g) :
    ∃ (v : H1Function U) (g' : VectorL2 U),
      v.toFun = (fun x ↦ u.toFun (x + t)) ∧ v.grad = (fun x ↦ u.grad (x + t)) ∧
      IsNormalizedPair M i U (fun x ↦ a (x + t)) v g' := by
  subst V
  let f := fun x ↦ g (x + t)
  have hf : MemVectorL2 U f :=
    (Lp.memLp g).comp_measurePreserving (measurePreserving_addRight_restrict_translateSet t U)
  let g' := hf.toLp f
  have he : (g' : Vec d → Vec d) =ᵐ[volume.restrict U] f := hf.coeFn_toLp
  have hw := (isDivFormWeakSolutionOn_translateSet_iff t a u g).1 h.1
  refine ⟨H1Function.untranslate t u, g', rfl, rfl,
    fun φ ↦ (hw φ).trans (congrArg Neg.neg (integral_congr_ae ?_)), ?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
  · have ho : oscillationScaled i U (H1Function.untranslate t u).toFun =
        oscillationScaled i (translateSet t U) u.toFun := by
      have hav : volumeAverage U (H1Function.untranslate t u).toFun =
          volumeAverage (translateSet t U) u.toFun :=
        (volumeAverage_translateSet_eq_comp_addRight t U u.toFun).symm
      simp only [oscillationScaled, normalizedL2On, hav, H1Function.untranslate_toFun,
        volumeAverage_translateSet_eq_comp_addRight t U
          (fun x ↦ (u.toFun x - volumeAverage (translateSet t U) u.toFun) ^ 2)]
    have hg : sizeDelta M i U g' = sizeDelta M i (translateSet t U) g := by
      unfold sizeDelta
      rw [maximal_holder_congr he, maximal_holder_shift]
    change ENNReal.ofReal (oscillationScaled i U (H1Function.untranslate t u).toFun) +
      sizeDelta M i U g' ≤ 1
    rw [ho, hg]
    exact h.2

/-- Spatial translation of the cutoff coefficient is translation of the environment. -/
theorem maximal_coeff_shift (M : ABKModel d) (i : ℤ) (t : Vec d)
    (ω : ℤ → ShellField d) :
    (fun x ↦ coeffField M.nu i ω (x + t)) =
      (coeffField M.nu i (ShellField.translateSequence t ω) : CoeffField d) := by
  classical
  by_cases h : Cutoff.LowerTailGood ω
  · simp only [coeffField, dite_eq_left h, dite_eq_left (Cutoff.lowerTailGood_translate t h)]
    funext x
    rw [add_comm x t]
    exact congrFun (coefficientCutoff_add_eq_translateCutoffSample M i t ⟨ω, h⟩) x
  · have ht : ¬ Cutoff.LowerTailGood (ShellField.translateSequence t ω) := by
      intro ht
      apply h
      have hh := Cutoff.lowerTailGood_translate (-t) ht
      exact maximal_shell_shift_cancel t ω ▸ hh
    simp only [coeffField, dite_eq_right h, dite_eq_right ht, RegCoeffField.constRegCoeffField_apply]
    rfl

private theorem maximal_average_shift_le (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (i : ℤ) (z z' : Fin d → ℤ) (ω : ℤ → ShellField d) :
    let t := triadicLatticePoint (i - 2) z - triadicLatticePoint (i - 2) z'
    maximalAverage M n e' obs p i z ω ≤
      maximalAverage M n e' obs p i z' (ShellField.translateSequence t ω) := by
  intro t
  let y := triadicLatticePoint (i - 2) z
  let y' := triadicLatticePoint (i - 2) z'
  have hy : y' + t = y := by dsimp [t, y, y']; abel
  have hU : cube y i = translateSet t (cube y' i) := by rw [maximal_cube_shift, hy]
  unfold maximalAverage
  change (⨆ (u : H1Function (cube y i)) (g : VectorL2 (cube y i))
      (_ : IsNormalizedPair M i (cube y i) (coeffField M.nu i ω) u g),
      (ENNReal.ofReal (latticeAverage y n (i - 2) (fun x ↦
        |observationValue n e' obs x (shrinkingAverageLimit u) u.grad| ^ p))) ^ (1 / p)) ≤ _
  refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun h ↦ ?_
  obtain ⟨v, f, hvfun, hvgrad, hv⟩ := maximal_pair_pullback t hU M i _ u g h
  rw [maximal_coeff_shift] at hv
  have he : latticeAverage y n (i - 2) (fun x ↦
        |observationValue n e' obs x (shrinkingAverageLimit u) u.grad| ^ p) =
      latticeAverage y' n (i - 2) (fun x ↦
        |observationValue n e' obs x (shrinkingAverageLimit v) v.grad| ^ p) := by
    unfold latticeAverage
    congr 1
    apply finsum_congr
    intro b
    apply finsum_congr
    intro _
    have hpt : y' + (3 : ℝ) ^ n • (fun l ↦ (b l : ℝ)) + t =
        y + (3 : ℝ) ^ n • (fun l ↦ (b l : ℝ)) := by rw [← hy]; abel
    simp only [hvfun, hvgrad, maximal_observation_shift, hpt]
  rw [he]
  exact le_iSup_of_le v (le_iSup_of_le f (le_iSup_of_le hv le_rfl))

/-- Translating the shell environment transports the normalized supremum
from any admissible cube centre to the origin. -/
theorem maximal_average_translate (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (i : ℤ) (z : Fin d → ℤ) (ω : ℤ → ShellField d) :
    let y := triadicLatticePoint (i - 2) z
    maximalAverage M n e' obs p i z ω =
      maximalAverage M n e' obs p i 0 (ShellField.translateSequence y ω) := by
  intro y
  have hz : triadicLatticePoint (d := d) (i - 2) 0 = 0 := by
    funext l
    simp [triadicLatticePoint]
  have hy := maximal_shell_shift_cancel y ω
  refine le_antisymm ?_ ?_
  · simpa only [hz, sub_zero, y] using maximal_average_shift_le M n e' obs p i z 0 ω
  · have hh := maximal_average_shift_le M n e' obs p i 0 z (ShellField.translateSequence y ω)
    dsimp only at hh
    rw [hz, zero_sub] at hh
    change _ ≤ maximalAverage M n e' obs p i z (ShellField.translateSequence (-y)
      (ShellField.translateSequence y ω)) at hh
    rwa [hy] at hh

private theorem maximal_completion_shift_measurable (M : ABKModel d) (y : Vec d) :
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    @Measurable Ω Ω _ _ (fun ω ↦ ShellField.translateSequence y ω) := by
  intro Ω
  have hm : MeasurePreserving (ShellField.translateSequence y) M.P.toMeasure M.P.toMeasure :=
    ⟨ShellField.measurable_translateSequence y, Cutoff.sequenceLaw_stationary M y⟩
  intro s hs
  let s₀ : Set (ℤ → ShellField d) := s
  have hs₀ : NullMeasurableSet s₀ M.P.toMeasure := hs
  obtain ⟨t, ht, he⟩ := hs₀
  exact ⟨(ShellField.translateSequence y) ⁻¹' t, hm.measurable ht, hm.quasiMeasurePreserving.ae he⟩

/-- The shift of the shell sequence preserves the completed law and is a measurable embedding. -/
theorem shell_translate_completion (M : ABKModel d) (y : Vec d) :
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let shift : Ω → Ω := ShellField.translateSequence y
    MeasurableEmbedding shift ∧
      MeasurePreserving shift M.P.toMeasure.completion M.P.toMeasure.completion := by
  intro Ω shift
  let e : Ω ≃ᵐ Ω :=
    { toFun := ShellField.translateSequence y
      invFun := ShellField.translateSequence (-y)
      left_inv := maximal_shell_shift_cancel y
      right_inv := by
        intro ω
        have h := maximal_shell_shift_cancel (-y) ω
        rw [neg_neg] at h
        exact h
      measurable_toFun := maximal_completion_shift_measurable M y
      measurable_invFun := maximal_completion_shift_measurable M (-y) }
  let e₀ : (ℤ → ShellField d) ≃ᵐ (ℤ → ShellField d) :=
    { toEquiv := e.toEquiv
      measurable_toFun := ShellField.measurable_translateSequence y
      measurable_invFun := ShellField.measurable_translateSequence (-y) }
  refine ⟨e.measurableEmbedding, e.measurable, Measure.ext fun s _ ↦ ?_⟩
  change Measure.map e M.P.toMeasure.completion s = M.P.toMeasure.completion s
  rw [e.measurableEmbedding.map_apply]
  let s₀ : Set (ℤ → ShellField d) := s
  calc
    _ = Measure.map e₀ M.P.toMeasure s₀ := (e₀.measurableEmbedding.map_apply _ _).symm
    _ = _ := congrArg (fun μ : Measure (ℤ → ShellField d) ↦ μ s₀) (Cutoff.sequenceLaw_stationary M y)

/-- Moments of the normalized supremum are invariant under admissible
translations, with respect to the completed environment law. -/
theorem maximal_average_lintegral_translate (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p q : ℝ) (i : ℤ) (z : Fin d → ℤ) :
    (∫⁻ ω, maximalAverage M n e' obs p i z ω ^ q ∂M.P.toMeasure.completion) =
      ∫⁻ ω, maximalAverage M n e' obs p i 0 ω ^ q ∂M.P.toMeasure.completion := by
  obtain ⟨he, hm⟩ := shell_translate_completion M (triadicLatticePoint (i - 2) z)
  calc
    _ = ∫⁻ ω, maximalAverage M n e' obs p i 0
        (ShellField.translateSequence (triadicLatticePoint (i - 2) z) ω) ^ q ∂M.P.toMeasure.completion :=
      lintegral_congr fun ω ↦ congrArg (· ^ q) (maximal_average_translate M n e' obs p i z ω)
    _ = _ := hm.lintegral_comp_emb he (fun ω ↦ maximalAverage M n e' obs p i 0 ω ^ q)

end AZCondensed.Maximal
