module

public import MatrixChaos.Noise.Moments2.Remainder
public import MatrixChaos.Frozen.Defs.frob
import MatrixChaos.Noise.Moments.Increment
import MatrixChaos.Separable.Version.Martingale
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional centering of the exact and linearized increments at a spatial point. -/

public section

open MeasureTheory ProbabilityTheory Filter Matrix TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem condExp_noise_point_mul_eq_zero
    (hm : ∀ t x, Measurable fun ω => Y t ω x)
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    {a : Ω → ℝ}
    (ha : StronglyMeasurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s] a)
    (hLa : MemLp a 2 P) :
    let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
    P[(fun ω => a ω * (Y t ω x - Y s ω x) i j) | ℱ s] =ᵐ[P] 0 := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  let W (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) := (Y t ω z - Y s ω z) i j
  let w (ω : Ω) := W ω x
  obtain ⟨hg, hind, h0, -⟩ := noiseIncrement_entry_law hX hm he hst i j
  have hw : MemLp w 2 P := (hg.hasGaussianLaw_eval x).memLp_two
  have hM : Measurable[MeasurableSpace.comap W inferInstance] w :=
    (measurable_pi_apply x).comp (comap_measurable W)
  have hle : MeasurableSpace.comap W inferInstance ≤ mΩ :=
    (Measurable.of_eval fun z => ((hm t z).eval.eval).sub ((hm s z).eval.eval)
      : Measurable W).comap_le
  have hC : P[w | ℱ s] =ᵐ[P] 0 := by
    exact (condExp_indep_eq hle (ℱ.le s) hM.stronglyMeasurable hind).trans
      (.of_forall fun _ => h0 x)
  exact (condExp_mul_of_stronglyMeasurable_left ha (hLa.integrable_mul hw)
    (hw.integrable one_le_two)).trans (by simpa only [mul_zero] using
      (Filter.EventuallyEq.rfl (f := a)).mul hC)

private theorem condExp_noise_linear_entry_eq_zero (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hm : ∀ t x, Measurable fun ω => Y t ω x)
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
    P[(fun ω => ((β • (Y t ω x - Y s ω x)) * E s ω x) i j) | ℱ s] =ᵐ[P] 0 := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let a (l : Fin d) (ω : Ω) := β * E s ω x l j
  have ha (l : Fin d) : StronglyMeasurable[ℱ s] (a l) := by
    have H := (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE s x).measurable
    let : MeasurableSpace Ω := ℱ s
    exact (H.eval.eval.const_mul β).stronglyMeasurable
  have hLa (l : Fin d) : MemLp (a l) 2 P :=
    (((sepChaos_spec hX β s x).1.1 l j).ae_eq
      ((hE.2 s x).symm.mono fun _ h => congrArg (fun M => M l j) h)).const_mul β
  let f (l : Fin d) (ω : Ω) := a l ω * (Y t ω x - Y s ω x) i l
  have hi (l : Fin d) : Integrable (f l) P :=
    (hLa l).integrable_mul (((noiseIncrement_entry_law hX hm he hst i l).1.hasGaussianLaw_eval x).memLp_two)
  have hsum : (fun ω => ((β • (Y t ω x - Y s ω x)) * E s ω x) i j) =
      fun ω => ∑ l, f l ω := by
    funext ω
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Matrix.smul_apply, smul_eq_mul, f, a]
    rw [mul_right_comm]
  change P[(fun ω => ((β • (Y t ω x - Y s ω x)) * E s ω x) i j) | ℱ s] =ᵐ[P] 0
  rw [hsum]
  rw [show (fun ω => ∑ l, f l ω) = ∑ l, f l from funext fun ω => (Finset.sum_apply ω _ _).symm]
  refine (condExp_finsetSum (s := Finset.univ) (fun l _ => hi l) (ℱ s)).trans ?_
  have h0 := ae_all_iff.2 fun l => condExp_noise_point_mul_eq_zero (hX := hX) hm he hst x i l
    (ha l) (hLa l)
  filter_upwards [h0] with ω hω
  have hh (l : Fin d) : P[f l | ℱ s] ω = 0 := hω l
  simp only [Finset.sum_apply, hh, Finset.sum_const_zero, Pi.zero_apply]

/-- Every entry of the local Euler remainder is centred given the past. -/
theorem condExp_noise_remainder_entry_eq_zero (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hm : ∀ t x, Measurable fun ω => Y t ω x)
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
    P[(fun ω => (E t ω x - E s ω x -
      (β • (Y t ω x - Y s ω x)) * E s ω x) i j) | ℱ s] =ᵐ[P] 0 := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  let M (u : ℝ≥0) (ω : Ω) := E u ω x i j
  let L (ω : Ω) := ((β • (Y t ω x - Y s ω x)) * E s ω x) i j
  have hM := Separable.sepChaos_entry_martingale hX hk0 β x
    (fun u => (hE.1 u).comp measurable_prodMk_right) (fun u => hE.2 u x) i j
  have hL : Integrable L P := by
    have H (k : Fin d) : MemLp (fun ω => E s ω x k j) 2 P :=
      ((sepChaos_spec hX β s x).1.1 k j).ae_eq
        ((hE.2 s x).symm.mono fun _ h => congrArg (fun A => A k j) h)
    simp only [L, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    exact integrable_finsetSum _ fun k _ =>
      (MemLp.const_mul ((noiseIncrement_entry_law hX hm he hst i k).1
        |>.hasGaussianLaw_eval x |>.memLp_two) β).integrable_mul (H k)
  change P[M t - M s - L | ℱ s] =ᵐ[P] 0
  refine (condExp_sub ((hM.integrable t).sub (hM.integrable s)) hL _).trans ?_
  have h := (condExp_sub (hM.integrable t) (hM.integrable s) (ℱ s)).trans
    ((hM.condExp_ae_eq hst).sub
      (condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyMeasurable s) (hM.integrable s)).eventuallyEq)
  have hzero := condExp_noise_linear_entry_eq_zero hk0 hE hm he hst x i j
  exact (h.sub hzero).trans (by simp)

end MatrixChaos.Noise
