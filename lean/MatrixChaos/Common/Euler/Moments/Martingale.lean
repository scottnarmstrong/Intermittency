module

public import MatrixChaos.Common.Euler.Moments.Mean
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Common.Law.NullSets
import Mathlib.Probability.ConditionalExpectation

/-! # Euler products are martingales

`sections/06-pf-brownian.tex:12`: the driver is "adapted to a filtration of whose past its later
increments are independent". For every such `σ`-algebra, the conditional expectation of an Euler
product given the past at one of its times `s` is the product up to `s`; hence the products along an
increasing sequence of times form a martingale. The augmented filtration of the driver is such a
filtration.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ s : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

namespace IsEulerDriver

/-- The driver is adapted to its augmented filtration. -/
theorem measurable_augmentedFiltration (h : IsEulerDriver P Λ C₀ B Sig) (u : ℝ≥0) :
    Measurable[augmentedFiltration P B h.measurable u] (B u) :=
  by
  have hle : MeasurableSpace.comap (B u) inferInstance ≤
      ⨆ v ≤ u, MeasurableSpace.comap (B v) inferInstance :=
    le_iSup₂ (f := fun v (_ : v ≤ u) => MeasurableSpace.comap (B v) inferInstance) u le_rfl
  exact Measurable.of_comap_le (le_trans hle le_sup_left)

/-- The increments of a driver after time `s` are independent of its augmented filtration at
time `s`. -/
theorem indep_augmentedFiltration (h : IsEulerDriver P Λ C₀ B Sig) (hs : s ≤ Λ) :
    Indep (MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance)
      (augmentedFiltration P B h.measurable s) P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  let past := fun ω (u : Set.Iic s) => B u ω - B 0 ω
  have hpast : MeasurableSpace.comap past inferInstance ≤ mΩ :=
    (Measurable.of_eval fun u : Set.Iic s => (h.measurable u).fun_sub (h.measurable 0)).comap_le
  have hind : Indep (MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω)
      inferInstance) (MeasurableSpace.comap past inferInstance) P :=
    ((IndepFun_iff_Indep _ _ _).1 (h.indepFun_past_future hs)).symm
  refine indep_of_indep_of_le_right (Indep.sup_nullSets hind) (sup_le ?_ le_sup_right)
  refine iSup₂_le fun u hu => Measurable.comap_le ?_
  refine measurable_sup_nullSets_of_ae_eq (g := fun ω => past ω ⟨u, hu⟩) hpast (h.measurable u)
    ((measurable_pi_apply _).comp (comap_measurable past)) ?_
  filter_upwards [h.zero] with ω hω
  simp [past, hω]

/-- **Conditional expectation of an Euler product.** Let `𝒢` see the driver up to time `s` and be
independent of its later increments. Then, given `𝒢`, the product over times continuing past `s`
has the expectation of the product up to `s`. -/
theorem condExp_eulerProd (h : IsEulerDriver P Λ C₀ B Sig)
    (h𝒢 : 𝒢 ≤ mΩ) (hs : s ≤ Λ) (hadp : ∀ u ≤ s, Measurable[𝒢] (B u))
    (hind : Indep (MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω)
      inferInstance) 𝒢 P)
    {π r : List ℝ≥0} (hπ : ∀ t ∈ π, t ≤ s) (hr : (s :: r).Pairwise (· ≤ ·))
    (hrΛ : ∀ t ∈ r, t ≤ Λ) (i j : Fin d) :
    P[fun ω => eulerProd B (π ++ s :: r) ω i j | 𝒢] =ᵐ[P]
      fun ω => eulerProd B (π ++ [s]) ω i j := by
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hentry : ∀ k l : Fin d, Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M k l :=
    fun k l => (measurable_pi_apply l).comp (measurable_pi_apply k)
  set X := eulerProd B (π ++ [s]) with hXdef
  set Y := eulerProd B (s :: r) with hYdef
  have hπs : ∀ t ∈ π ++ [s], t ≤ s := fun t ht =>
    (List.mem_append.1 ht).elim (hπ t) fun ht => (List.mem_singleton.1 ht).le
  have hrs : ∀ t ∈ s :: r, t ∈ Set.Icc s Λ := fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [⟨le_rfl, hs⟩, ⟨(List.pairwise_cons.1 hr).1 t ht, hrΛ t ht⟩]
  have hX : Measurable[𝒢] X := MatrixChaos.measurable_eulerProd B fun p hp =>
    (hadp _ (hπs _ (List.mem_of_mem_tail (List.of_mem_zip hp).2))).fun_sub
      (hadp _ (hπs _ (List.of_mem_zip hp).1))
  have hXs : ∀ k, StronglyMeasurable[𝒢] fun ω => X ω k j := fun k =>
    ((hentry k j).comp hX).stronglyMeasurable
  have hXL : ∀ k, MemLp (fun ω => X ω k j) 2 P := fun k =>
    h.memLp_eulerProd (fun t ht => (hπs t ht).trans hs) k j ENNReal.ofNat_ne_top
  have hYL : ∀ k, MemLp (fun ω => Y ω i k) 2 P := fun k =>
    h.memLp_eulerProd (fun t ht => (hrs t ht).2) i k ENNReal.ofNat_ne_top
  have hprod : ∀ k, Integrable (fun ω => Y ω i k * X ω k j) P := fun k =>
    (hYL k).integrable_mul (hXL k)
  have hmean : ∀ k, ∫ ω, Y ω i k ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i k := fun k =>
    congrFun (congrFun (h.integrable_eulerProd hr fun t ht => (hrs t ht).2).2 i) k
  have hterm : ∀ k, P[fun ω => Y ω i k * X ω k j | 𝒢] =ᵐ[P]
      fun ω => (1 : Matrix (Fin d) (Fin d) ℝ) i k * X ω k j := fun k => by
    have hYm : StronglyMeasurable[MeasurableSpace.comap
        (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance] fun ω => Y ω i k :=
      ((hentry i k).comp (measurable_eulerProd_future hrs)).stronglyMeasurable
    have hle : MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω)
        inferInstance ≤ mΩ :=
      (Measurable.of_eval fun v : Set.Icc s Λ => (h.measurable v).fun_sub (h.measurable s)).comap_le
    have h₁ := condExp_mul_of_stronglyMeasurable_right (μ := P) (m := 𝒢) (hXs k) (hprod k)
      ((hYL k).integrable one_le_two)
    have h₂ := condExp_indep_eq (μ := P) hle h𝒢 hYm hind
    filter_upwards [h₁, h₂] with ω e₁ e₂
    rw [show (fun ω => Y ω i k * X ω k j) = (fun ω => Y ω i k) * fun ω => X ω k j from rfl, e₁,
      Pi.mul_apply, e₂, hmean]
  have hsum : (fun ω => eulerProd B (π ++ s :: r) ω i j) =
      ∑ k, fun ω => Y ω i k * X ω k j := by
    funext ω
    rw [eulerProd_append_cons, Matrix.mul_apply, Finset.sum_apply]
  rw [hsum]
  refine (condExp_finsetSum (fun k _ => hprod k) 𝒢).trans ?_
  filter_upwards [ae_all_iff.2 hterm] with ω hω
  rw [Finset.sum_apply]
  simp only [hω, ← Matrix.mul_apply, one_mul]


end IsEulerDriver

end MatrixChaos
