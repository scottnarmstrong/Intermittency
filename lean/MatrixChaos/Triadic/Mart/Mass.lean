module

public import MatrixChaos.Triadic.Mart.Field
public import MatrixChaos.Frozen.Defs.triadicM
import MatrixChaos.Triadic.Mart.Spatial
import MatrixChaos.Common.Law.NullSets
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # The spatially integrated triadic martingale -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem integral_triadicE_restrict_support (n : ℕ) (ω : Ω) (i j : Fin d) :
    triadicM P X β n f ω i j =
      ∫ x in Function.support f, f x * triadicE P X β n ω x i j := by
  change (∫ x, f x * triadicE P X β n ω x i j) = _
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [Function.notMem_support.1 hx, zero_mul]

private theorem weighted_triadicE_measurable (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    (hfm : Measurable f) (n : ℕ) (i j : Fin d) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.2 * triadicE P X β n p.1 p.2 i j) := by
  have he : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (hfm.comp measurable_snd).mul (he.comp (measurable_triadicE hXm n))

private theorem memLp_weighted_triadicE [IsProbabilityMeasure P] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0)
    (hfm : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) (n : ℕ) (i j : Fin d) :
    MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.2 * triadicE P X β n p.1 p.2 i j)
      2 (P.prod μ) := by
  have hw : MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => f p.2) ∞ (P.prod μ) :=
    MemLp.of_bound (hfm.comp measurable_snd).aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x.2)
  exact hw.fun_mul (memLp_triadicE_joint hX hXm hm n i j (p := 2) (by norm_num))

/-- At each finite scale, the spatial integrals of the product entries are square integrable. -/
theorem memLp_triadicM [IsProbabilityMeasure P] (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0) (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (n : ℕ) (i j : Fin d) :
    MemLp (fun ω => triadicM P X β n f ω i j) 2 P := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Function.support f)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hfs.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hfb
  simp_rw [integral_triadicE_restrict_support]
  exact memLp_two_integral_spatial (μ := μ) (weighted_triadicE_measurable hXm hfm n i j)
    (memLp_weighted_triadicE hX hXm hm hfm C hC n i j)

/-- Fubini transfers the pointwise martingale identities and mean to the spatial integrals.
For adaptedness, conditional expectation on the unaugmented past fixes the integral almost surely. -/
theorem martingale_and_mean_triadicM [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    (hm : mBeta P X β ≠ 0) (hfm : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hfs : Bornology.IsBounded (Function.support f)) :
    (∀ i j, Martingale (fun N ω => triadicM P X β N f ω i j)
      (fieldFiltration P X fun k => measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right) P) ∧
    ∀ N, matrixIntegral P (triadicM P X β N f) = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Function.support f)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hfs.measure_lt_top.ne
  let hXmeas (k : ℕ) : Measurable (X k) := measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right
  let F := fieldFiltration P X hXmeas
  obtain ⟨C, hC⟩ := hfb
  have hjoint n i j := memLp_weighted_triadicE (μ := μ) hX hXm hm hfm C hC n i j
  have hmeas n i j := weighted_triadicE_measurable (P := P) (β := β) hXm hfm n i j
  have hint n i j := (hjoint n i j).integrable one_le_two
  constructor
  · intro i j
    simp_rw [integral_triadicE_restrict_support]
    change Martingale (fun n ω => ∫ x, f x * triadicE P X β n ω x i j ∂μ) F P
    refine martingale_of_setIntegral_eq_succ (fun n => ?_)
      (fun n => (hint n i j).integral_prod_left) fun n s hs => ?_
    · let m := ⨆ k ≤ n, MeasurableSpace.comap (X k) inferInstance
      let _ : MeasurableSpace Ω := mΩ
      have hle : m ≤ mΩ := iSup₂_le fun k _ => (hXmeas k).comap_le
      have had x : StronglyMeasurable[m] (fun ω => f x * triadicE P X β n ω x i j) := by
        have h := (measurable_triadicE_past (P := P) (X := X) (β := β) n x)
        exact ((((measurable_pi_apply j).comp (measurable_pi_apply i)).comp h).const_mul _).stronglyMeasurable
      have he := integral_spatial_ae_eq_condExp hle (hmeas n i j) (hjoint n i j) had
      exact (measurable_sup_nullSets_of_ae_eq hle
        ((hmeas n i j).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
        stronglyMeasurable_condExp.measurable he).stronglyMeasurable
    · have hI (k : ℕ) := (hint k i j).mono_measure
          (Measure.prod_mono (Measure.restrict_le_self (s := s)) (le_refl μ))
      calc
        _ = ∫ x, ∫ ω in s, f x * triadicE P X β n ω x i j ∂P ∂μ := integral_integral_swap (hI n)
        _ = ∫ x, ∫ ω in s, f x * triadicE P X β (n + 1) ω x i j ∂P ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          simp only [integral_const_mul]
          rw [(martingale_triadicE_section hd hX hXmeas hm x i j).setIntegral_eq (Nat.le_succ n) hs]
        _ = _ := (integral_integral_swap (hI (n + 1))).symm
  · intro n
    ext i j
    change (∫ ω, triadicM P X β n f ω i j ∂P) = (∫ x, f x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j
    simp_rw [integral_triadicE_restrict_support]
    rw [integral_integral_swap (hint n i j)]
    have he (x : EuclideanSpace ℝ (Fin d)) :
        (∫ ω, triadicE P X β n ω x i j ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) i j :=
      congrFun (congrFun (matrixIntegral_triadicE hd hX hXmeas hm n x) i) j
    simp_rw [integral_const_mul, he]
    rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => Function.notMem_support.1 hx)]

end MatrixChaos.Triadic
