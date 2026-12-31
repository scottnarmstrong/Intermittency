module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.RemoveNoise
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.SwapDefect
import AnomalousScaling.Root.Near.Radius
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoisePattern

/-! # The probability of the swap

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
The configurations `swapSet O` with `d` heavy points at prescribed places have a positive probability
(`shotNoise_swapSet_pos`). The boxes of different scales are independent, and they are independent of the
removed sample, so the probability of an event of the removed sample together with the swap at every scale
`k ∈ I` is a product (`noiseSeq_swap`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal ENNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

theorem isOpen_swapNear (ε : ℝ) (z : Vec d) (E : Mat d) : IsOpen (swapNear ε z E) := by
  have h1 : Continuous fun q : Vec d × Mat d ↦ skewPart q.2 := continuous_skewPart.comp continuous_snd
  have h2 : Continuous fun q : Vec d × Mat d ↦ vecNorm (q.1 - z) :=
    AnomalousScaling.Root.rootNear_continuous_vecNorm.comp (continuous_fst.sub continuous_const)
  have h3 : IsOpen {q : Vec d × Mat d | ∀ a b, |skewPart q.2 a b - E a b| < ε} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
      isOpen_lt ((h1.matrix_elem a b).sub continuous_const).abs continuous_const
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt (continuous_matrixFrobeniusNorm.comp h1) continuous_const).inter
      ((isOpen_lt (continuous_const.mul h2) continuous_const).inter h3))

theorem mem_swapNear [NeZero d] {ε : ℝ} (hε : 0 < ε) {z : Vec d} {E : Mat d} (hz : ‖z‖ ≤ 1 / 5)
    (hE : ∀ a b, E a b = -E b a) : (z, E) ∈ swapNear ε z E := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨hz.trans_lt (by norm_num), ?_, ?_, fun a b ↦ ?_⟩
  · rw [skewPart_eq_self hE]
    exact lt_add_of_pos_right _ (by positivity)
  · simpa [vecNorm] using hε
  · simpa [skewPart_eq_self hE] using hε

private theorem measurableSet_of_isOpen {O : Set (Vec d × Mat d)} (hO : IsOpen O) :
    MeasurableSet O := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact hO.measurableSet

/-- A point of the closed orthant near the origin and a skew mark of size less than one are charged by
the cell of the heavy points. -/
private theorem localLaw_ne_zero {O : Set (Vec d × Mat d)} (hO : IsOpen O) {z : Vec d} {E : Mat d}
    (hmem : (z, E) ∈ O) (hz : ∀ a, 0 ≤ z a) (hz1 : ‖z‖ ≤ 1 / 5) (hE : ∀ a b, E a b = -E b a)
    (hE1 : matrixFrobeniusNorm E < 1) :
    (cubeUniform d).prod (markLaw d) {v | (cellPoint (swapCell d) v).2 ∈ O} ≠ 0 := by
  obtain ⟨U, V, hU, hV, hzU, hEV, hUV⟩ := isOpen_prod_iff.1 hO z E hmem
  let Q : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo 0 1
  have hQ : IsOpen Q := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hzQ : z ∈ closure Q := by
    rw [closure_pi_set]
    refine fun a _ ↦ ?_
    rw [closure_Ioo zero_ne_one]
    exact ⟨hz a, ((le_abs_self _).trans (norm_le_pi_norm z a)).trans (hz1.trans (by norm_num))⟩
  have hne : (U ∩ Q).Nonempty := mem_closure_iff.1 hzQ U hU hzU
  have hpos : cubeUniform d (U ∩ Q) ≠ 0 := by
    have hsub : U ∩ Q ⊆ Set.univ.pi fun _ ↦ Set.Ico 0 1 :=
      fun x hx a ha ↦ Set.Ioo_subset_Ico_self (hx.2 a ha)
    rw [cubeUniform, Measure.restrict_eq_self _ hsub]
    exact ((hU.inter hQ).measure_pos volume hne).ne'
  have hsub : (U ∩ Q) ×ˢ V ⊆ {v : (Fin d → ℝ) × Mat d | (cellPoint (swapCell d) v).2 ∈ O} := by
    rintro ⟨x, B⟩ ⟨⟨hxU, hxQ⟩, hB⟩
    refine hUV ⟨?_, hB⟩
    have hx : (cellPoint (swapCell d) (x, B)).2.1 = x := funext fun a ↦ by
      have h := hxQ a trivial
      change ((0 : ℤ) : ℝ) + Int.fract (x a) = x a
      rw [Int.cast_zero, zero_add, Int.fract_eq_self.2 ⟨h.1.le, h.2⟩]
    rwa [hx]
  refine fun h0 ↦ mul_ne_zero hpos (markLaw_pos hV hEV hE hE1).ne' ?_
  rw [← Measure.prod_prod]
  exact measure_mono_null hsub h0

private theorem swapSet_eq (O : Fin d → Set (Vec d × Mat d)) :
    swapSet O = cellPattern (boxCells d) (fun c ↦ if c = swapCell d then d else 0)
      fun _ i ↦ {v | ∀ h : i < d, (cellPoint (swapCell d) v).2 ∈ O ⟨i, h⟩} := by
  ext η
  constructor
  · rintro ⟨h1, h0, hO⟩ c hc
    by_cases hcs : c = swapCell d
    · subst hcs
      dsimp only
      rw [ite_eq_left rfl]
      exact ⟨h1, fun i _ hi ↦ hO ⟨i, hi⟩⟩
    · dsimp only
      rw [ite_eq_right hcs]
      exact ⟨h0 c hc hcs, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · intro h
    have hs := h _ (swapCell_mem d)
    dsimp only at hs
    rw [ite_eq_left rfl] at hs
    refine ⟨hs.1, fun c hc hcs ↦ ?_, fun p ↦ hs.2 p p.2 p.2⟩
    have := (h c hc).1
    dsimp only at this
    rwa [ite_eq_right hcs] at this

private theorem measurableSet_localSet {O : Fin d → Set (Vec d × Mat d)} (hO : ∀ p, IsOpen (O p))
    (i : ℕ) : MeasurableSet {v | ∀ h : i < d, (cellPoint (swapCell d) v).2 ∈ O ⟨i, h⟩} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun h ↦ (measurable_snd.comp (measurable_cellPoint (swapCell d)))
    (measurableSet_of_isOpen (hO _))

theorem measurableSet_swapSet {O : Fin d → Set (Vec d × Mat d)} (hO : ∀ p, IsOpen (O p)) :
    MeasurableSet (swapSet O) := by
  rw [swapSet_eq]
  exact measurableSet_cellPattern _ _ fun _ i ↦ measurableSet_localSet hO i

/-- **`p_swap > 0`.** -/
theorem shotNoise_swapSet_pos {lam₂ : ℝ≥0} (hlam : 0 < lam₂) {O : Fin d → Set (Vec d × Mat d)}
    (hO : ∀ p, IsOpen (O p)) {z : Fin d → Vec d} {E : Fin d → Mat d} (hmem : ∀ p, (z p, E p) ∈ O p)
    (hz : ∀ p a, 0 ≤ z p a) (hz1 : ∀ p, ‖z p‖ ≤ 1 / 5) (hE : ∀ p a b, E p a b = -E p b a)
    (hE1 : ∀ p, matrixFrobeniusNorm (E p) < 1) : 0 < shotNoise d lam₂ (swapSet O) := by
  rw [swapSet_eq, shotNoise]
  refine noise_cellPattern_pos _ _ _ _ (fun _ i ↦ measurableSet_localSet hO i) (fun c _ ↦ ?_)
    fun c _ i hi ↦ ?_
  · have hs : ∀ s : Fin 2, 0 < ![1, lam₂] s := by
      rw [Fin.forall_fin_two]
      exact ⟨one_pos, hlam⟩
    exact hs c.1
  · by_cases hcs : c = swapCell d
    · rw [ite_eq_left hcs] at hi
      have h := localLaw_ne_zero (hO ⟨i, hi⟩) (hmem _) (hz _) (hz1 _) (hE _) (hE1 _)
      exact fun h0 ↦ h (measure_mono_null (fun v hv _ ↦ hv) h0)
    · rw [ite_eq_right hcs] at hi
      exact absurd hi (Nat.not_lt_zero i)

/-- **Independence of the swap.** An event of the removed sample and the swap in the boxes at the scales
`k ∈ I` occur together with the product probability. -/
theorem noiseSeq_swap (γ A amp : ℝ) (lam₂ : ℝ≥0) (I : Finset ℤ) {O : Fin d → Set (Vec d × Mat d)}
    (hO : ∀ p, IsOpen (O p)) {s : Set (ℤ → ShellField d)} (hs : MeasurableSet s) :
    noiseSeq d lam₂ {η | removedSample γ A amp I η ∈ s ∧ ∀ k ∈ I, η k ∈ swapSet O} =
      noiseSeq d lam₂ {η | removedSample γ A amp I η ∈ s} *
        shotNoise d lam₂ (swapSet O) ^ I.card := by
  let t : Set (↥(I ×ˢ boxCells d) → ℕ × (ℕ → (Fin d → ℝ) × Mat d)) :=
    {u | ∀ p, (p.1.2 = swapCell d → (u p).1 = d ∧
      ∀ i, (cellPoint (swapCell d) ((u p).2 (i : Fin d))).2 ∈ O i) ∧
        (p.1.2 ≠ swapCell d → (u p).1 = 0)}
  have ht : MeasurableSet t := by
    simp only [t, Set.ofPred_forall, Set.ofPred_and]
    have hn (p : ↥(I ×ˢ boxCells d)) (n : ℕ) : MeasurableSet
        {u : ↥(I ×ˢ boxCells d) → ℕ × (ℕ → (Fin d → ℝ) × Mat d) | (u p).1 = n} :=
      (measurable_fst.comp (measurable_pi_apply p)) (measurableSet_singleton n)
    refine MeasurableSet.iInter fun p ↦ (MeasurableSet.iInter fun _ ↦ (hn p d).inter
      (MeasurableSet.iInter fun i ↦ ?_)).inter (MeasurableSet.iInter fun _ ↦ hn p 0)
    exact (measurable_snd.comp ((measurable_cellPoint (swapCell d)).comp ((measurable_pi_apply _).comp
      (measurable_snd.comp (measurable_pi_apply p))))) (measurableSet_of_isOpen (hO i))
  have hset : {η | ∀ k ∈ I, η k ∈ swapSet O} = boxNoise (d := d) I ⁻¹' t := by
    ext η
    constructor
    · rintro h ⟨⟨k, c⟩, hp⟩
      obtain ⟨hk, hc⟩ := Finset.mem_product.1 hp
      obtain ⟨h1, h0, h2⟩ := h k hk
      refine ⟨fun hcs ↦ ?_, fun hcs ↦ h0 c hc hcs⟩
      change c = swapCell d at hcs
      subst hcs
      exact ⟨h1, h2⟩
    · intro h k hk
      have h1 := (h ⟨(k, swapCell d), Finset.mem_product.2 ⟨hk, swapCell_mem d⟩⟩).1 rfl
      exact ⟨h1.1, fun c hc hcs ↦ (h ⟨(k, c), Finset.mem_product.2 ⟨hk, hc⟩⟩).2 hcs, h1.2⟩
  have hprod := (indepFun_removedSample_boxNoise (d := d) γ A amp lam₂ I).measure_inter_preimage_eq_mul
    s t hs ht
  have hpow : noiseSeq d lam₂ {η | ∀ k ∈ I, η k ∈ swapSet O} =
      shotNoise d lam₂ (swapSet O) ^ I.card := by
    rw [show {η : ℤ → ShotConfig d | ∀ k ∈ I, η k ∈ swapSet O} = Set.pi I fun _ ↦ swapSet O from rfl,
      noiseSeq, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_swapSet hO, Finset.prod_const]
  rw [← hset, hpow] at hprod
  exact hprod

end QuenchedIntermittency.ShellGrowth
