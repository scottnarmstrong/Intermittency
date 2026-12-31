module

public import ScalarMultifractal.Convex.Stieltjes.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.UniformSpace.HeineCantor
import ScalarMultifractal.Convex.Stieltjes.OneSided

/-! # Vague convergence of the second derivatives of convex functions

If convex functions converge pointwise on `J = (a, b)`, their second derivatives converge vaguely on
`J` (`sections/10-typical.tex:64`, Step 2). The masses of `(r, s]` converge at the differentiability orders
`r`, `s` of the limit, which are dense, and a continuous function with compact support in `J` is uniformly
close to a step function with jumps at such orders. -/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ScalarMultifractal.Curvature

open Convex.Stieltjes

variable {a b : ℝ} {f φ : ℝ → ℝ}

/-- The error of a Riemann sum with respect to a measure. -/
private theorem abs_setIntegral_sub_sum_le {μ : Measure ℝ} {x : ℕ → ℝ} {ε : ℝ} (hx : Monotone x)
    (hφ : Integrable φ μ) (n : ℕ) (hμ : μ (Ioc (x 0) (x n)) ≠ ∞)
    (hε : ∀ j < n, ∀ t ∈ Ioc (x j) (x (j + 1)), |φ t - φ (x (j + 1))| ≤ ε) :
    |∫ t in Ioc (x 0) (x n), φ t ∂μ -
        ∑ j ∈ Finset.range n, φ (x (j + 1)) * μ.real (Ioc (x j) (x (j + 1)))| ≤
      ε * μ.real (Ioc (x 0) (x n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hU := Ioc_union_Ioc_eq_Ioc (hx (Nat.zero_le n)) (hx n.le_succ)
    have hd : Disjoint (Ioc (x 0) (x n)) (Ioc (x n) (x (n + 1))) :=
      Set.disjoint_left.2 fun t h1 h2 ↦ h2.1.not_ge h1.2
    rw [← hU] at hμ
    have h1 := ne_top_of_le_ne_top hμ (measure_mono subset_union_left)
    have h2 := ne_top_of_le_ne_top hμ (measure_mono subset_union_right)
    have h3 := norm_setIntegral_le_of_norm_le_const (f := fun t ↦ φ t - φ (x (n + 1))) h2.lt_top
      (hε n n.lt_succ_self)
    rw [integral_sub hφ.integrableOn (integrableOn_const h2), setIntegral_const, smul_eq_mul,
      Real.norm_eq_abs] at h3
    rw [← hU, setIntegral_union hd measurableSet_Ioc hφ.integrableOn hφ.integrableOn,
      measureReal_union hd measurableSet_Ioc h1 h2, Finset.sum_range_succ]
    have h4 := ih h1 fun j hj ↦ hε j (hj.trans n.lt_succ_self)
    rw [abs_le] at h3 h4 ⊢
    constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]

/-- A fine partition of an interval of `J` by differentiability orders of `f`. -/
private theorem exists_partition (hf : ConvexOn ℝ (Ioo a b) f) {p q δ : ℝ} (hδ : 0 < δ)
    (hpq : p + 2 * δ < q) :
    ∃ (x : ℕ → ℝ) (n : ℕ), Monotone x ∧ (∀ j, x (j + 1) - x j < 2 * δ) ∧ p < x 0 ∧ x 0 < p + δ ∧
      q - 2 * δ < x n ∧ x n < q ∧ ∀ j, x j ∈ Ioo a b → DifferentiableAt ℝ f (x j) := by
  have hG : Dense {x | x ∈ interior (Ioo a b) ∧ ¬ DifferentiableAt ℝ f x}ᶜ :=
    (countable_not_differentiableAt hf).dense_compl ℝ
  choose x hxG hx using fun j : ℕ ↦ hG.exists_mem_open (isOpen_Ioo (a := p + j * δ) (b := p + (j + 1) * δ))
    (nonempty_Ioo.2 (by nlinarith))
  have h1 (j : ℕ) := (hx (j + 1)).1
  have h2 (j : ℕ) := (hx (j + 1)).2
  push_cast at h1 h2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℝ) ≤ (q - p) / δ - 1 ∧ (q - p) / δ - 1 < n + 1 :=
    ⟨⌊(q - p) / δ - 1⌋₊, Nat.floor_le (by rw [sub_nonneg, le_div_iff₀ hδ]; linarith),
      Nat.lt_floor_add_one _⟩
  have e : (q - p) / δ * δ = q - p := div_mul_cancel₀ _ hδ.ne'
  refine ⟨x, n, monotone_nat_of_le_succ fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · linarith [h1 j, (hx j).2]
  · linarith [h2 j, (hx j).1]
  · simpa using (hx 0).1
  · simpa using (hx 0).2
  · nlinarith [(hx n).1]
  · nlinarith [(hx n).2]
  · by_contra h
    exact hxG j ⟨by rwa [isOpen_Ioo.interior_eq], h⟩

/-- **Vague convergence of second derivatives**: if convex functions converge pointwise on `J`, the
integrals of `φ ∈ C_c(J)` against their second derivatives converge. -/
theorem tendsto_integral_secondDerivMeasure {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioo a b) f) (hg : ∀ i, ConvexOn ℝ (Ioo a b) (g i))
    (hlim : ∀ z ∈ Ioo a b, Tendsto (fun i ↦ g i z) l (𝓝 (f z)))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hJ : tsupport φ ⊆ Ioo a b) :
    Tendsto (fun i ↦ ∫ q, φ q ∂secondDerivMeasure (hg i)) l
      (𝓝 (∫ q, φ q ∂secondDerivMeasure hf)) := by
  rcases (tsupport φ).eq_empty_or_nonempty with h0 | hne
  · simpa [tsupport_eq_empty_iff.1 h0] using tendsto_const_nhds
  obtain ⟨p, hap, hp⟩ := exists_between (hJ (hc.isCompact.sInf_mem hne)).1
  obtain ⟨q, hq, hqb⟩ := exists_between (hJ (hc.isCompact.sSup_mem hne)).2
  have hsub : tsupport φ ⊆ Icc (sInf (tsupport φ)) (sSup (tsupport φ)) :=
    subset_Icc_csInf_csSup hc.isCompact.bddBelow hc.isCompact.bddAbove
  have hpq : sInf (tsupport φ) ≤ sSup (tsupport φ) :=
    (hsub hne.some_mem).1.trans (hsub hne.some_mem).2
  have hIJ : Icc p q ⊆ Ioo a b := fun t ht ↦ ⟨hap.trans_le ht.1, ht.2.trans_lt hqb⟩
  have hfin {u : ℝ → ℝ} (hu : ConvexOn ℝ (Ioo a b) u) {s : Set ℝ} (hs : s ⊆ Icc p q) :
      secondDerivMeasure hu s ≠ ∞ :=
    ((measure_mono hs).trans_lt (secondDerivMeasure_lt_top hu isCompact_Icc hIJ)).ne
  set ν := secondDerivMeasure hf
  set M := ν.real (Icc p q)
  have hM : 0 ≤ M := measureReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set η := ε / (4 * (M + 1))
  have hη : 0 < η := by positivity
  have hηM : η * (4 * (M + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨θ, hθ, hmod⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hφ) η hη
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (lt_min (half_pos hθ) (lt_min (half_pos (sub_pos.2 hp)) (half_pos (sub_pos.2 hq))))
  simp only [lt_min_iff] at hδ'
  obtain ⟨hδ1, hδ2, hδ3⟩ := hδ'
  obtain ⟨x, n, hx, hstep, h0, h0', hn, hn', hdiff⟩ := exists_partition hf hδ
    (show p + 2 * δ < q by linarith)
  have hxI (j : ℕ) (hj : j ≤ n) : x j ∈ Icc p q :=
    ⟨h0.le.trans (hx (Nat.zero_le j)), (hx hj).trans hn'.le⟩
  have hR {u : ℝ → ℝ} (hu : ConvexOn ℝ (Ioo a b) u) :
      |∫ t, φ t ∂secondDerivMeasure hu -
          ∑ j ∈ Finset.range n, φ (x (j + 1)) * (secondDerivMeasure hu).real (Ioc (x j) (x (j + 1)))| ≤
        η * (secondDerivMeasure hu).real (Ioc (x 0) (x n)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (x 0) (x n)) fun t ht ↦ ?_]
    · refine abs_setIntegral_sub_sum_le hx (integrable_secondDerivMeasure hu hφ hc hJ) n
        (hfin hu (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc (hxI 0 (Nat.zero_le n)).1 (hxI n le_rfl).2))) fun j _ t ht ↦ ?_
      refine (Real.dist_eq (φ t) _).symm.trans_le (hmod ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hstep j]
    · refine image_eq_zero_of_notMem_tsupport fun hts ↦ ht ?_
      have := hsub hts
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hIoc (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      Tendsto (fun k ↦ (secondDerivMeasure (hg k)).real (Ioc (x i) (x j))) l
        (𝓝 (ν.real (Ioc (x i) (x j)))) :=
    (ENNReal.tendsto_toReal (hfin hf (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc (hxI i hi).1 (hxI j hj).2)))).comp
      (tendsto_secondDerivMeasure_Ioc hf hg hlim (hIJ (hxI i hi)) (hIJ (hxI j hj))
        (hdiff i (hIJ (hxI i hi))) (hdiff j (hIJ (hxI j hj))))
  have hS := tendsto_finsetSum (Finset.range n) fun j hj ↦
    (hIoc j (j + 1) (Finset.mem_range.1 hj).le (Finset.mem_range.1 hj)).const_mul (φ (x (j + 1)))
  have hm : ν.real (Ioc (x 0) (x n)) ≤ M :=
    measureReal_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc (hxI 0 (Nat.zero_le n)).1 (hxI n le_rfl).2)) (hfin hf subset_rfl)
  filter_upwards [(hIoc 0 n (Nat.zero_le n) le_rfl).eventually_lt_const (lt_add_one _),
    Metric.tendsto_nhds.1 hS (ε / 4) (by positivity)] with i hi hSi
  have h1 := abs_le.1 (hR (hg i))
  have h2 := abs_le.1 (hR hf)
  rw [Real.dist_eq, abs_lt] at hSi ⊢
  have h3 := mul_le_mul_of_nonneg_left hi.le hη.le
  have h4 := mul_le_mul_of_nonneg_left hm hη.le
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hSi.1, hSi.2]

/-- For `f ∈ C²(J)` the integral of `φ ∈ C_c(J)` against the measure `f''` is `∫ φ f''`. -/
theorem integral_secondDerivMeasure_eq (hf : ConvexOn ℝ (Ioo a b) f) {f' f'' : ℝ → ℝ}
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hf'' : ∀ x, HasDerivAt f' (f'' x) x)
    (hcont : Continuous f'') (h0 : ∀ x, 0 ≤ f'' x) (hJ : tsupport φ ⊆ Ioo a b) :
    ∫ q, φ q ∂secondDerivMeasure hf = ∫ q, φ q * f'' q := by
  rw [secondDerivMeasure_eq_withDensity hf (fun x _ ↦ hf' x) (fun x _ ↦ hf'' x) hcont.continuousOn,
    integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul, mul_comm (f'' _)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hJ h), zero_mul]

end ScalarMultifractal.Curvature
