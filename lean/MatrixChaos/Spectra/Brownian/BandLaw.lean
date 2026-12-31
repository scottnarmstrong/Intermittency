module

public import MatrixChaos.Spectra.Brownian.Band
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Frozen.identDistrib_leftBrownian
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Pair
import Mathlib.MeasureTheory.Constructions.Projective

/-! # The law of an orthogonally conjugated normalized band -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem band_id_finite_coordinates
    {T M : Type*} [MeasurableSpace M] {A B : Ω → T → M} (hA : Measurable A) (hB : Measurable B)
    (h : ∀ S : Finset T, IdentDistrib (fun ω (u : S) => A ω u) (fun ω (u : S) => B ω u) P P) :
    IdentDistrib A B P P := by
  let μ (S : Finset T) := P.map (fun ω (u : S) => A ω u)
  have (S : Finset T) : IsFiniteMeasure (μ S) := Measure.isFiniteMeasure_map _ _
  have hr (S : Finset T) : Measurable (S.restrict (π := fun _ => M)) :=
    Measurable.of_eval (fun u : S => measurable_pi_apply u.1)
  exact ⟨hA.aemeasurable, hB.aemeasurable, IsProjectiveLimit.unique (P := μ)
    (fun S => Measure.map_map (hr S) hA)
    (fun S => by
      change (P.map B).map S.restrict = μ S
      rw [Measure.map_map (hr S) hB]
      exact (h S).map_eq.symm)⟩

private theorem identDistrib_bandFlow_finite (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) {n : ℕ} (u : Fin n → ℝ≥0) :
    IdentDistrib (fun ω i => Q * bandFlow σS2 σΩ2 β E' s (s + u i) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x) * Qᵀ)
      (fun ω i => detOneFlow σS2 σΩ2 β E' (u i) ω x) P P := by
  let hR := Separable.isSepNoise_restart hX s hk₀.1
  let y := Real.exp (s : ℝ) • x
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨hGs, hs⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hR β y
  obtain ⟨hG, h0⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
  let c (t : ℝ≥0) := Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2)
  have hid := (identDistrib_leftBrownian (hGs.conj hd hQ) hG β u).comp
    (u := fun f : Fin n → Matrix (Fin d) (Fin d) ℝ => fun i => c (u i) • f i)
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul (c (u i)))
  have hb (i : Fin n) : ∀ᵐ ω ∂P,
      Q * bandFlow σS2 σΩ2 β E' s (s + u i) ω x le_self_add
        (detOneFlow_det_ne_zero hE' s ω x) * Qᵀ =
        c (u i) • leftBrownian (hGs.conj hd hQ) β (u i) ω := by
    filter_upwards [bandFlow_ae_eq_restart hd hk₀ hk₀1 hE' s (u i) x,
      leftBrownian_conj_ae hd hGs β (u i) hQ] with ω hb hc
    change bandFlow _ _ _ _ _ _ _ _ _ _ =
      c (u i) • sepChaos hR β (u i) y ω at hb
    rw [hb, hs, mul_smul_comm, smul_mul_assoc, hc]
  have he (i : Fin n) : ∀ᵐ ω ∂P, detOneFlow σS2 σΩ2 β E' (u i) ω x =
      c (u i) • leftBrownian hG β (u i) ω := by
    filter_upwards [hE'.1.2.2.2 (u i) x] with ω hω
    change E' (u i) ω x = sepChaos hX β (u i) x ω at hω
    rw [detOneFlow, hω, h0]
  have hb' := (ae_all_iff.mpr hb).mono fun _ h => funext h
  have he' := (ae_all_iff.mpr he).mono fun _ h => funext h
  exact ((IdentDistrib.of_ae_eq hid.aemeasurable_fst (Filter.EventuallyEq.symm hb')).symm.trans hid).trans
    (IdentDistrib.of_ae_eq hid.aemeasurable_snd (Filter.EventuallyEq.symm he'))

/-- Conjugating a normalized band at a point by a deterministic orthogonal matrix gives the law
of the original normalized flow at that point, jointly over all times. -/
theorem identDistrib_conj_bandFlow (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hE' : IsSmoothContVersion hX β E')
    (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω t => Q * bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
      (detOneFlow_det_ne_zero hE' s ω x) * Qᵀ)
      (fun ω t => detOneFlow σS2 σΩ2 β E' t ω x) P P := by
  have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => Q * A * Qᵀ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  refine band_id_finite_coordinates (Measurable.of_eval fun t =>
    hc.measurable.comp (measurable_bandFlow hE' s t x)) (Measurable.of_eval fun t => ?_) ?_
  · have hm : Measurable (fun ω => E' t ω x) :=
      (hE'.1.2.2.1 t).comp (measurable_id.prodMk measurable_const)
    exact hm.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2))
  · intro S
    let e := Fintype.equivFin S
    convert (identDistrib_bandFlow_finite hd hS hΩ hk₀ hk₀1 hE' s x hQ
      (fun i => (e.symm i).1)).comp (Measurable.of_eval fun j => measurable_pi_apply (e j)) using 1
    · funext ω j
      exact congrArg (fun t : ℝ≥0 => Q * bandFlow σS2 σΩ2 β E' s (s + t) ω x le_self_add
        (detOneFlow_det_ne_zero hE' s ω x) * Qᵀ)
        (congrArg Subtype.val (e.symm_apply_apply j).symm)
    · funext ω j
      exact congrArg (fun t : ℝ≥0 => detOneFlow σS2 σΩ2 β E' t ω x)
        (congrArg Subtype.val (e.symm_apply_apply j).symm)

end MatrixChaos
