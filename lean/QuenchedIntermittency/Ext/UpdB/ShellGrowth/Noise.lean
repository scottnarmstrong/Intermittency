module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # Poisson points sorted into cells

The shells with bounded Laplacian are built from a Poisson cloud of marked points. We sort the
points into countably many cells: the cell `c` carries a Poisson number of points of mean `lam c`
and an independent sequence of local variables of law `ν`, and `pt c` places a local variable in
the space `X` of marked points. The intensity of the cloud is `∑_c lam c (pt c)_* ν`.

`pointSum pt f η` is the sum of `f` over the points of the configuration `η`; it is a finite sum for
every `η` when `f` vanishes on all but finitely many cells (`CellFinite`). The main result is
Campbell's formula `E exp(i ∑ f) = exp(∫ (e^{if} - 1) d(intensity))`. -/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {κ Y X V : Type*}

/-- A configuration: in every cell the number of points and a sequence of local variables, of which
only the first ones, as many as there are points, are used. -/
abbrev Config (κ Y : Type*) : Type _ := κ → ℕ × (ℕ → Y)

/-- The sum of `f` over the points of the configuration. -/
@[expose] noncomputable def pointSum [AddCommMonoid V] (pt : κ → Y → X) (f : X → V)
    (η : Config κ Y) : V :=
  ∑ᶠ c, ∑ i ∈ Finset.range (η c).1, f (pt c ((η c).2 i))

/-- The function `f` vanishes on all but finitely many cells. -/
@[expose] def CellFinite [Zero V] (pt : κ → Y → X) (f : X → V) : Prop :=
  {c | ∃ y, f (pt c y) ≠ 0}.Finite

/-- For a function which lives on finitely many cells the sum over the points is a finite sum. -/
theorem pointSum_eq_sum [AddCommMonoid V] {pt : κ → Y → X} {f : X → V} {s : Finset κ}
    (hs : ∀ c ∉ s, ∀ y, f (pt c y) = 0) (η : Config κ Y) :
    pointSum pt f η = ∑ c ∈ s, ∑ i ∈ Finset.range (η c).1, f (pt c ((η c).2 i)) := by
  refine finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun hcs ↦ ?_
  exact hc (Finset.sum_eq_zero fun i _ ↦ hs _ hcs _)

theorem CellFinite.exists_finset [Zero V] {pt : κ → Y → X} {f : X → V} (hf : CellFinite pt f) :
    ∃ s : Finset κ, ∀ c ∉ s, ∀ y, f (pt c y) = 0 :=
  ⟨hf.toFinset, fun _ hc y ↦ by_contra fun h ↦ hc (hf.mem_toFinset.2 ⟨y, h⟩)⟩

theorem CellFinite.of_finset [Zero V] {pt : κ → Y → X} {f : X → V} {s : Finset κ}
    (hs : ∀ c ∉ s, ∀ y, f (pt c y) = 0) : CellFinite pt f :=
  s.finite_toSet.subset fun _ ⟨y, hy⟩ ↦ by_contra fun hc ↦ hy (hs _ hc y)

/-- Sums over the points commute with additive maps. -/
theorem map_pointSum {W : Type*} [AddCommMonoid V] [AddCommMonoid W] {pt : κ → Y → X}
    {f : X → V} (hf : CellFinite pt f) (T : V →+ W) (η : Config κ Y) :
    T (pointSum pt f η) = pointSum pt (fun x ↦ T (f x)) η := by
  obtain ⟨s, hs⟩ := hf.exists_finset
  rw [pointSum_eq_sum hs, pointSum_eq_sum (s := s) fun c hc y ↦ by rw [hs c hc y, map_zero]]
  simp only [map_sum]

/-- Linear combinations of sums over the points. -/
theorem sum_mul_pointSum {ι : Type*} (t : Finset ι) (r : ι → ℝ) {pt : κ → Y → X} {f : ι → X → ℝ}
    (hf : ∀ a ∈ t, CellFinite pt (f a)) :
    CellFinite pt (fun x ↦ ∑ a ∈ t, r a * f a x) ∧
      ∀ η, ∑ a ∈ t, r a * pointSum pt (f a) η = pointSum pt (fun x ↦ ∑ a ∈ t, r a * f a x) η := by
  classical
  choose! s hs using fun a ha ↦ (hf a ha).exists_finset
  have hsub (a : ι) (ha : a ∈ t) (c : κ) (hc : c ∉ t.biUnion s) (y : Y) : f a (pt c y) = 0 :=
    hs a ha c (fun h ↦ hc (Finset.mem_biUnion.2 ⟨a, ha, h⟩)) y
  have hsum (c : κ) (hc : c ∉ t.biUnion s) (y : Y) : ∑ a ∈ t, r a * f a (pt c y) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by rw [hsub a ha c hc y, mul_zero]
  refine ⟨.of_finset hsum, fun η ↦ ?_⟩
  rw [pointSum_eq_sum (f := fun x ↦ ∑ a ∈ t, r a * f a x) hsum,
    Finset.sum_congr rfl fun a ha ↦ by rw [pointSum_eq_sum (hsub a ha)]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

variable [MeasurableSpace Y] [MeasurableSpace X]

/-- The law of the configurations: the cells are independent, and in the cell `c` a Poisson number
of points of mean `lam c` is independent of the local variables, which are independent of law
`ν`. -/
@[expose] noncomputable def noise (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Measure (Config κ Y) :=
  Measure.infinitePi fun c ↦ (poissonMeasure (lam c)).prod (Measure.infinitePi fun _ : ℕ ↦ ν)

instance (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (noise lam ν) := by
  unfold noise
  infer_instance

/-- The intensity of the cloud of points. -/
@[expose] noncomputable def intensity (pt : κ → Y → X) (lam : κ → ℝ≥0) (ν : Measure Y) :
    Measure X :=
  Measure.sum fun c ↦ lam c • ν.map (pt c)

section Measurability

variable [AddCommMonoid V] [MeasurableSpace V] [MeasurableAdd₂ V]

private theorem measurable_cellSum {g : Y → V} (hg : Measurable g) :
    Measurable fun p : ℕ × (ℕ → Y) ↦ ∑ i ∈ Finset.range p.1, g (p.2 i) :=
  measurable_from_prod_countable_right fun n ↦
    Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ hg.comp (measurable_pi_apply i)

theorem measurable_pointSum {pt : κ → Y → X} (hpt : ∀ c, Measurable (pt c)) {f : X → V}
    (hf : Measurable f) (hs : CellFinite pt f) : Measurable (pointSum pt f) := by
  obtain ⟨s, hs⟩ := hs.exists_finset
  rw [funext (pointSum_eq_sum hs)]
  exact Finset.measurable_fun_sum _ fun c _ ↦
    (measurable_cellSum (hf.comp (hpt c))).comp (measurable_pi_apply c)

end Measurability

private theorem norm_cexp_real_mul_I (r : ℝ) : ‖cexp (r * I)‖ ≤ 1 :=
  (norm_exp_ofReal_mul_I r).le

/-- The integral of a finite product over a product space. -/
private theorem integral_prod_infinitePi {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (s : Finset ι) {G : (i : ι) → Ω i → ℂ} (hG : ∀ i, Measurable (G i)) :
    ∫ x, ∏ i ∈ s, G i (x i) ∂Measure.infinitePi P = ∏ i ∈ s, ∫ x, G i x ∂P i := by
  let F (x : (i : s) → Ω i) : ℂ := ∏ i : s, G i (x i)
  have hF : Measurable F :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hG i).comp (measurable_pi_apply i)
  have h (x : (i : ι) → Ω i) : ∏ i ∈ s, G i (x i) = F (s.restrict x) :=
    (Finset.prod_coe_sort s fun i ↦ G i (x i)).symm
  simp only [h]
  exact (integral_restrict_infinitePi (μ := P) (f := F) hF.aestronglyMeasurable).trans
    ((integral_fintype_prod_eq_prod (fun i : s ↦ G i)).trans
      (Finset.prod_coe_sort s fun i ↦ ∫ x, G i x ∂P i))

/-- The generating function of a Poisson variable. -/
private theorem integral_pow_poissonMeasure (r : ℝ≥0) (q : ℂ) :
    ∫ n, q ^ n ∂poissonMeasure r = cexp (r * (q - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (Real.exp (-r) : ℂ) * ((r * q) ^ n / n.factorial) := by
      congr with n
      rw [Complex.real_smul]
      push_cast
      rw [mul_pow]
      ring
    _ = (Real.exp (-r) : ℂ) * cexp (r * q) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp (r * q : ℂ)).tsum_eq,
        exp_eq_exp_ℂ]
    _ = _ := by
      rw [ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf

/-- Campbell's formula in one cell. -/
private theorem integral_cexp_cellSum (r : ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν]
    {g : Y → ℝ} (hg : Measurable g) :
    ∫ p, cexp ((∑ i ∈ Finset.range p.1, g (p.2 i) : ℝ) * I)
      ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ ν)) =
      cexp (r * ∫ y, (cexp (g y * I) - 1) ∂ν) := by
  have hm : Measurable fun y ↦ cexp (g y * I) := by fun_prop
  have hint : Integrable (fun y ↦ cexp (g y * I)) ν :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ norm_cexp_real_mul_I _)
  have hmeas : Measurable fun p : ℕ × (ℕ → Y) ↦
      cexp ((∑ i ∈ Finset.range p.1, g (p.2 i) : ℝ) * I) :=
    ((measurable_cellSum hg).complex_ofReal.mul_const I).cexp
  rw [integral_prod _ (.of_bound hmeas.aestronglyMeasurable 1
    (ae_of_all _ fun p ↦ norm_cexp_real_mul_I _))]
  have hcell (n : ℕ) : ∫ y : ℕ → Y, cexp ((∑ i ∈ Finset.range n, g (y i) : ℝ) * I)
      ∂(Measure.infinitePi fun _ ↦ ν) = (∫ y, cexp (g y * I) ∂ν) ^ n := by
    simp only [ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [integral_prod_infinitePi (fun _ : ℕ ↦ ν) _ fun _ ↦ hm, Finset.prod_const,
      Finset.card_range]
  simp only [hcell]
  rw [integral_pow_poissonMeasure, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- The integral against the intensity of a function which lives on finitely many cells. -/
private theorem integral_intensity [Countable κ] {pt : κ → Y → X}
    (hpt : ∀ c, Measurable (pt c)) (lam : κ → ℝ≥0)
    (ν : Measure Y) {F : X → ℂ} (hF : Measurable F) {s : Finset κ}
    (hs : ∀ c ∉ s, ∀ y, F (pt c y) = 0) (hint : ∀ c, Integrable (fun y ↦ F (pt c y)) ν) :
    Integrable F (intensity pt lam ν) ∧
      ∫ x, F x ∂intensity pt lam ν = ∑ c ∈ s, lam c * ∫ y, F (pt c y) ∂ν := by
  have hcell (c : κ) : Integrable F (lam c • ν.map (pt c)) :=
    ((integrable_map_measure hF.aestronglyMeasurable (hpt c).aemeasurable).2
      (hint c)).smul_measure_nnreal
  have hval (c : κ) : ∫ x, F x ∂(lam c • ν.map (pt c)) = lam c * ∫ y, F (pt c y) ∂ν := by
    rw [integral_smul_nnreal_measure, integral_map (hpt c).aemeasurable hF.aestronglyMeasurable,
      NNReal.smul_def, Complex.real_smul]
  have hF' : Integrable F (intensity pt lam ν) := by
    refine integrable_sum_measure hcell (summable_of_ne_finset_zero (s := s) fun c hc ↦ ?_)
    rw [integral_smul_nnreal_measure, integral_map (hpt c).aemeasurable
      hF.norm.aestronglyMeasurable]
    simp only [hs c hc, norm_zero, integral_zero, smul_zero]
  refine ⟨hF', ?_⟩
  rw [intensity, integral_sum_measure hF', tsum_congr hval, tsum_eq_sum fun c hc ↦ ?_]
  simp only [hs c hc, integral_zero, mul_zero]

private theorem integral_cexp_sub_one [Countable κ] {pt : κ → Y → X}
    (hpt : ∀ c, Measurable (pt c)) (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) {s : Finset κ} (hs : ∀ c ∉ s, ∀ y, f (pt c y) = 0) :
    Integrable (fun x ↦ cexp (f x * I) - 1) (intensity pt lam ν) ∧
      ∫ x, (cexp (f x * I) - 1) ∂intensity pt lam ν =
        ∑ c ∈ s, lam c * ∫ y, (cexp (f (pt c y) * I) - 1) ∂ν := by
  refine integral_intensity hpt lam ν (by fun_prop) (fun c hc y ↦ by simp [hs c hc y]) fun c ↦ ?_
  have hg : Measurable fun y ↦ f (pt c y) := hf.comp (hpt c)
  exact Integrable.sub (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun y ↦ norm_cexp_real_mul_I _)) (integrable_const _)

/-- The exponent in Campbell's formula is integrable. -/
theorem integrable_cexp_sub_one [Countable κ] {pt : κ → Y → X} (hpt : ∀ c, Measurable (pt c))
    (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f)
    (hs : CellFinite pt f) : Integrable (fun x ↦ cexp (f x * I) - 1) (intensity pt lam ν) := by
  obtain ⟨s, hs⟩ := hs.exists_finset
  exact (integral_cexp_sub_one hpt lam ν hf hs).1

/-- Campbell's formula: the characteristic functional of the cloud of points. -/
theorem integral_cexp_pointSum [Countable κ] {pt : κ → Y → X} (hpt : ∀ c, Measurable (pt c))
    (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f)
    (hs : CellFinite pt f) :
    ∫ η, cexp (pointSum pt f η * I) ∂noise lam ν =
      cexp (∫ x, (cexp (f x * I) - 1) ∂intensity pt lam ν) := by
  obtain ⟨s, hs⟩ := hs.exists_finset
  have hg (c : κ) : Measurable fun y ↦ f (pt c y) := hf.comp (hpt c)
  rw [(integral_cexp_sub_one hpt lam ν hf hs).2]
  let G (c : κ) (p : ℕ × (ℕ → Y)) : ℂ :=
    cexp ((∑ i ∈ Finset.range p.1, f (pt c (p.2 i)) : ℝ) * I)
  have hG (c : κ) : Measurable (G c) :=
    ((measurable_cellSum (hg c)).complex_ofReal.mul_const I).cexp
  have h (η : Config κ Y) : cexp (pointSum pt f η * I) = ∏ c ∈ s, G c (η c) := by
    rw [pointSum_eq_sum hs, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [h]
  rw [noise, integral_prod_infinitePi _ s hG, Complex.exp_sum]
  exact Finset.prod_congr rfl fun c _ ↦ integral_cexp_cellSum (lam c) ν (hg c)

end QuenchedIntermittency.ShellGrowth
