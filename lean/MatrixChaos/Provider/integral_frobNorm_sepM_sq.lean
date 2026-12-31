module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.tensorC
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Separable.Mart.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of `MatrixChaos.integral_frobNorm_sepM_sq`: Proposition 4.3(iii), last sentence:
`E|M_t(f)|_F² = d ∬ f(x) f(y) e^{β² c(𝖢) K_t(x,y)}`, by integrating the two-point formula with `B = Id`. -/

/-! The second moment of `M_t(f)`: integrate (e.sep.twopoint) with `B = Id` over `(x, y)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Proposition 4.3(iii), last sentence:
`E[|M_t(f)|_F²] = d ∬ f(x) f(y) e^{β² c(𝖢) K_t(x,y)} dx dy` (for every jointly measurable
version, `f` bounded Borel with bounded support). -/
theorem integral_frobNorm_sepM_sq (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) (t : ℝ≥0) :
    Integrable (fun ω => frobNorm (sepM E' t f ω) ^ 2) P ∧ ∫ ω, frobNorm (sepM E' t f ω) ^ 2 ∂P =
      d * ∫ x, ∫ y, f x * f y * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t x y) := by
  have hf := Separable.sepMart_integrable_test hfm hfb hfs
  let g (i j : Fin d) (p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω) : ℝ :=
    (f p.1.1 * E' t p.2 p.1.1 i j) * (f p.1.2 * E' t p.2 p.1.2 i j)
  have hgm (i j : Fin d) : Measurable (g i j) :=
    have h := Separable.sepMart_measurable_entry hE' t i j
    ((hfm.comp measurable_fst.fst).mul
      (h.comp (measurable_fst.fst.prodMk measurable_snd))).mul <|
    (hfm.comp measurable_fst.snd).mul (h.comp (measurable_fst.snd.prodMk measurable_snd))
  have hg (i j : Fin d) : Integrable (g i j) ((volume.prod volume).prod P) := by
    let C : ℝ := d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t)
    have hmem := fun x => Separable.sepMart_memLp_entry hE' t x i j
    have hsq := fun x => Separable.sepMart_integral_sq_le hd hS hΩ hne hk₀ hk₀1 hE' t x i j
    have hint (x y : EuclideanSpace ℝ (Fin d)) :
        Integrable (fun ω => E' t ω x i j * E' t ω y i j) P := (hmem x).integrable_mul (hmem y)
    have he (x y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
        (f x * E' t ω x i j) * (f y * E' t ω y i j) =
          (f x * f y) * (E' t ω x i j * E' t ω y i j) := mul_mul_mul_comm _ _ _ _
    refine (integrable_prod_iff (hgm i j).aestronglyMeasurable).2
      ⟨.of_forall fun z => by simpa only [g, he] using (hint z.1 z.2).const_mul _, ?_⟩
    refine ((hf.norm.mul_prod hf.norm).mul_const C).mono'
      (hgm i j).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [g, he, norm_mul (f z.1 * f z.2), integral_const_mul]
    rw [norm_mul (f z.1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (integral_mono (hint z.1 z.2).norm
      (((hmem z.1).integrable_sq.add (hmem z.2).integrable_sq).div_const 2) fun ω => ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
      nlinarith [sq_abs (E' t ω z.1 i j), sq_abs (E' t ω z.2 i j),
        sq_nonneg (|E' t ω z.1 i j| - |E' t ω z.2 i j|)]
    · simp only [Pi.add_apply]
      rw [integral_div, integral_add (hmem z.1).integrable_sq (hmem z.2).integrable_sq]
      linarith [hsq z.1, hsq z.2]
  have hsq (ω : Ω) : frobNorm (sepM E' t f ω) ^ 2 =
      ∑ i, ∑ j, ∫ z, g i j (z, ω) ∂volume.prod volume := by
    rw [frobNorm_sq_eq_sum_entries]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_two]
    exact (integral_prod_mul (fun x => f x * E' t ω x i j) fun y => f y * E' t ω y i j).symm
  have hI (i j : Fin d) : Integrable (fun ω => ∫ z, g i j (z, ω) ∂volume.prod volume) P :=
    (hg i j).integral_prod_right
  have hJ (i j : Fin d) : Integrable (fun z => ∫ ω, g i j (z, ω) ∂P) (volume.prod volume) :=
    (hg i j).integral_prod_left
  have htwo (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ∑ i, ∑ j, ∫ ω, g i j (z, ω) ∂P =
        d * (f z.1 * f z.2 *
          Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t z.1 z.2)) := by
    have he (i j : Fin d) (ω : Ω) :
        g i j (z, ω) = (f z.1 * f z.2) * (E' t ω z.1 i j * E' t ω z.2 i j) :=
      mul_mul_mul_comm _ _ _ _
    simp only [he, integral_const_mul, ← Finset.mul_sum]
    rw [Separable.sepMart_integral_pairing hd hS hΩ hne hk₀ hk₀1 hE']
    exact mul_left_comm _ _ _
  have hK : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f z.1 * f z.2 * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * kernelK k₀ t z.1 z.2))
      (volume.prod volume) := by
    have h : Integrable (fun z => ∑ i, ∑ j, ∫ ω, g i j (z, ω) ∂P) (volume.prod volume) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hJ i j
    simp only [htwo] at h
    exact (integrable_const_mul_iff (Ne.isUnit (Nat.cast_ne_zero.2 (by lia))) _).1 h
  simp only [hsq]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ?_⟩
  rw [integral_prod _ hK |>.symm, ← integral_const_mul]
  simp only [← htwo]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hJ i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j, integral_finsetSum _ fun j _ => hJ i j]
  exact Finset.sum_congr rfl fun j _ =>
    (integral_integral_swap (f := fun z ω => g i j (z, ω)) (hg i j)).symm

end MatrixChaos.Provider
