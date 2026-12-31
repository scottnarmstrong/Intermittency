module

public import IntermittentField.Inviscid.Cell.Main
public import IntermittentField.Inviscid.Derivative.L1Measurable
public import IntermittentField.Inviscid.Selection.Partition
import IntermittentField.Inviscid.Derivative.Inner
import IntermittentField.Inviscid.Bridge.Cutoff
import Mathlib.MeasureTheory.Function.Holder
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.Prelim.Measurability.Cutoff

/-!
# (e.inv.L1): the `L¹(D)` norm of the derivative in the viscosity (07:94–97)

Step 3 of the proof of Theorem 3.1(a). `‖u̇‖_{L¹(D)}` is the supremum of `|∫ g u̇|` over the countable `L²`-dense
family `ivderiv_family`; for each `g`, `∫_D g u̇ = -∑_{j,k} ∫ χ_{j,k} ∇v_g·∇u` (`ivderiv_pairing`, dominated
convergence over the partition `ivselA_partition`). Each cell pairing is measurable in the sample (the adjoint
solution and `∇u` are, and `(a, b) ↦ ∫_Q χ a·b` is continuous on `L²(D; ℝ^d)²`), so the lower integral of the supremum
over `g` splits over the cells, `ivcell_pairing_le` bounds each cell, the cell count `≤ C 3^{(d-1)j}` makes the series
geometric (`γ` is taken small enough that `Creg √γ ≤ 1/4`, the paper's `2α - 1 ≥ 1/2`), and Tonelli integrates
`t^{κ₁-1}`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The cell pairing `∫_Q χ ∇v·∇u` is continuous on `L²(D; ℝ^d)²` for `Q ⊆ D` and bounded `χ`. -/
private theorem ivselA_cell_continuous {Q : Set (Vec d)} (hQ : MeasurableSet Q) (hQD : Q ⊆ cube (0 : Vec d) 0)
    {χ : Vec d → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Continuous fun p : HilbertVectorL2 (cube (0 : Vec d) 0) × HilbertVectorL2 (cube (0 : Vec d) 0) ↦
      ∫ x in Q, χ x * vecDot (hilbertVectorL2ToVectorL2 p.1 x) (hilbertVectorL2ToVectorL2 p.2 x) := by
  obtain ⟨K, hK⟩ := hχ.bounded_above_of_compact_support hχc
  have hw : MemLp (Q.indicator χ) ⊤ (volumeMeasureOn (cube (0 : Vec d) 0)) :=
    memLp_top_of_bound ((hχ.measurable.indicator hQ).aestronglyMeasurable) K
      (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Q
        · simpa [Set.indicator_of_mem hx] using hK x
        · simpa [Set.indicator_of_notMem hx] using (norm_nonneg _).trans (hK x))
  set w := hw.toLp (Q.indicator χ)
  set M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] HilbertVec d →L[ℝ] HilbertVec d)
  set H := M.holderL (volumeMeasureOn (cube (0 : Vec d) 0)) (⊤ : ℝ≥0∞) 2 2 w
  have hc : Continuous fun p : HilbertVectorL2 (cube (0 : Vec d) 0) × HilbertVectorL2 (cube (0 : Vec d) 0) ↦
      inner ℝ (H p.1) p.2 :=
    continuous_inner.comp ((H.continuous.comp continuous_fst).prodMk continuous_snd)
  refine hc.congr fun p ↦ ?_
  rw [L2.inner_def]
  have hQ' : ∫ x in Q, χ x * vecDot (hilbertVectorL2ToVectorL2 p.1 x) (hilbertVectorL2ToVectorL2 p.2 x) =
      ∫ x in cube (0 : Vec d) 0, Q.indicator (fun x ↦ χ x *
        vecDot (hilbertVectorL2ToVectorL2 p.1 x) (hilbertVectorL2ToVectorL2 p.2 x)) x := by
    rw [integral_indicator hQ, Measure.restrict_restrict hQ, Set.inter_eq_left.2 hQD]
  rw [hQ']
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := (2 : ℝ≥0∞)) M w p.1,
    hw.coeFn_toLp, coeFn_hilbertVectorL2ToVectorL2 p.1, coeFn_hilbertVectorL2ToVectorL2 p.2] with x h1 h2 h3 h4
  have h5 : (H p.1 : Vec d → HilbertVec d) x = (Q.indicator χ x) • (p.1 : Vec d → HilbertVec d) x := by
    rw [ContinuousLinearMap.holderL_apply_apply, h1, show (w : Vec d → ℝ) x = _ from h2]; rfl
  rw [h5, real_inner_smul_left]
  by_cases hx : x ∈ Q
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3, h4, HilbertVec.inner_def]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

/-- The adjoint solution `v^ν_g` is measurable in the sample. -/
private theorem ivselA_adj_measurable (hd : 2 ≤ d) (ν : {v : ℝ // 0 < v}) (g : Vec d → ℝ)
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
    StronglyMeasurable fun ω : ℤ → ShellField d ↦ ivpre_adj hd ν ω g hg := by
  have hm (i j : Fin d) : Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      adjointCoeffField (coeffField ν.1 0 p.2).toFun p.1 i j :=
    LocalStability.measurable_coeffField_prod ν.1 0 j i fun x ↦
      (measurable_apply_entry x j i).comp (measurable_coeffField ν.1 0)
  exact LocalStability.stronglyMeasurable_solutionZeroTrace_of_prod (cube_isDomain 0 0)
    (a := fun ω ↦ adjointCoeffField (coeffField ν.1 0 ω).toFun) hm
    (fun ω ↦ compare_isUniformlyElliptic_adjoint
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)) measurable_const _

/-- The cell pairing is measurable in the sample, for fixed `g`. -/
private theorem ivselA_pairing_measurable (hd : 2 ≤ d) (e : Vec d) (ν : {v : ℝ // 0 < v}) {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hQD : Q ⊆ cube (0 : Vec d) 0) {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (g : Vec d → ℝ) :
    Measurable fun ω ↦ ivcell_pairing hd e ν Q χ g ω := by
  by_cases hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))
  · simp only [ivcell_pairing, hg, ↓reduceDIte]
    have h1 : StronglyMeasurable fun ω : ℤ → ShellField d ↦
        ZeroTraceSobolev.gradient (ivpre_adj hd ν ω g hg) :=
      (ZeroTraceSobolev.gradient (U := cube (0 : Vec d) 0)).continuous.comp_stronglyMeasurable
        (ivselA_adj_measurable hd ν g hg)
    have h2 : StronglyMeasurable fun ω : ℤ → ShellField d ↦ ivderiv_grad e ω ν.1 :=
      stronglyMeasurable_const.add ((ZeroTraceSobolev.gradient (U := cube (0 : Vec d) 0)).continuous.comp_stronglyMeasurable
        ((ivderiv_measurable_w e).comp_measurable (measurable_const.prodMk measurable_id)))
    exact (((ivselA_cell_continuous hQ hQD hχ.continuous hχc).comp_stronglyMeasurable
      (h1.prodMk h2)).measurable).const_mul _
  · simp only [ivcell_pairing, hg, ↓reduceDIte]
    exact measurable_const

omit [NeZero d] in
/-- Cauchy–Schwarz for `L²(D)`: `|∫_D h f| ≤ ‖h‖_{L²} ‖f‖_{L²}`. -/
private theorem ivselA_abs_integral_le {h : Vec d → ℝ} (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0)))
    (f : ScalarL2 (cube (0 : Vec d) 0)) :
    |∫ x in cube (0 : Vec d) 0, h x * f x| ≤ (eLpNorm h 2 (volume.restrict (cube (0 : Vec d) 0))).toReal * ‖f‖ := by
  have e : ∫ x in cube (0 : Vec d) 0, h x * f x = inner ℝ (hh.toLp h) f := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx, real_inner_eq_re_inner]
    simp [mul_comm]
  rw [e]
  exact (abs_real_inner_le_norm _ _).trans (by rw [Lp.norm_toLp])

/-- The `L¹(D)` norm of `f ∈ L²(D)` is the supremum of `|∫ g f|` over the countable family `ivderiv_family`. -/
private theorem ivselA_L1_le_iSup (f : ScalarL2 (cube (0 : Vec d) 0)) :
    ENNReal.ofReal (∫ x in cube (0 : Vec d) 0, |f x|) ≤
      ⨆ g ∈ ivderiv_family d, ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, g x * f x| := by
  set S := ⨆ g ∈ ivderiv_family d, ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, g x * f x|
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, hg, hgn, hgf⟩ := ivderiv_exists_sign f
  set I := ∫ x in cube (0 : Vec d) 0, |f x|
  have hI : S.toReal < I := by
    have := ENNReal.toReal_strict_mono (ENNReal.ofReal_ne_top) hlt
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] at this
  set ε := (I - S.toReal) / (2 * (‖f‖ + 1))
  have hε : 0 < ε := div_pos (sub_pos.2 hI) (by positivity)
  obtain ⟨g', hg', hd⟩ := ivderiv_family_dense ⟨hg, hgn⟩ hε
  have hb' := ivderiv_family_ball hg'
  have h2 (k : Vec d → ℝ) (hk : MemLp k ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
      MemLp k 2 (volume.restrict (cube (0 : Vec d) 0)) := hk.mono_exponent le_top
  have hmem : MemLp (fun x ↦ g x - g' x) 2 (volume.restrict (cube (0 : Vec d) 0)) := (h2 g hg).sub (h2 g' hb'.1)
  have hint (k : Vec d → ℝ) (hk : MemLp k 2 (volume.restrict (cube (0 : Vec d) 0))) :
      Integrable (fun x ↦ k x * f x) (volume.restrict (cube (0 : Vec d) 0)) :=
    hk.integrable_mul (Lp.memLp f)
  have e1 : ∫ x in cube (0 : Vec d) 0, (g x - g' x) * f x =
      I - ∫ x in cube (0 : Vec d) 0, g' x * f x := by
    simp only [sub_mul]
    rw [integral_sub (hint g (h2 g hg)) (hint g' (h2 g' hb'.1)), hgf]
  have h3 := ivselA_abs_integral_le hmem f
  have h4 : (eLpNorm (fun x ↦ g x - g' x) 2 (volume.restrict (cube (0 : Vec d) 0))).toReal < ε := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hd
    rwa [ENNReal.toReal_ofReal hε.le] at this
  have h5 : |∫ x in cube (0 : Vec d) 0, g' x * f x| ≤ S.toReal := by
    have : ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, g' x * f x| ≤ S :=
      le_iSup₂ (f := fun g _ ↦ ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, g x * f x|) g' hg'
    exact (ENNReal.ofReal_le_iff_le_toReal hS).1 this
  rw [e1] at h3
  have h6 : (eLpNorm (fun x ↦ g x - g' x) 2 (volume.restrict (cube (0 : Vec d) 0))).toReal * ‖f‖ ≤ ε * ‖f‖ :=
    mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)
  have h7 : ε * ‖f‖ < I - S.toReal := by
    have : ε * ‖f‖ ≤ (I - S.toReal) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg f, sub_pos.2 hI]
    linarith [sub_pos.2 hI]
  have h8 := (le_abs_self _).trans (h3.trans h6)
  linarith [(abs_le.1 h5).2]

/-- (Step 3, 07:96) `ν |∫_D g u̇^ν|` is at most the sum over the cells of the cell pairings. -/
private theorem ivselA_pointwise (hd : 2 ≤ d) (e : Vec d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (g : Vec d → ℝ) (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hcell : ∀ j : ℕ, ∀ k ∈ ivselA_index d j,
      cube (ivselA_center j k) (-((j : ℤ) + 1) + 1) ⊆ cube (0 : Vec d) 0 ∧
        tsupport (ivselA_chi j k) ⊆ cube (ivselA_center j k) (-((j : ℤ) + 1)))
    (hsum : ∀ x ∈ cube (0 : Vec d) 0, (∀ j k, 0 ≤ ivselA_chi j k x) ∧
      HasSum (fun j : ℕ ↦ ∑ k ∈ ivselA_index d j, ivselA_chi j k x) 1) :
    ENNReal.ofReal |ν.1 * ∫ x in cube (0 : Vec d) 0, g x * ZeroTraceSobolev.toL2 (ivderiv_dot e ω ν.1) x| ≤
      ∑' j : ℕ, ∑ k ∈ ivselA_index d j,
        ‖ivcell_pairing hd e ν (cube (ivselA_center j k) (-((j : ℤ) + 1))) (ivselA_chi j k) g ω‖ₑ := by
  set D := cube (0 : Vec d) 0
  have hD : MeasurableSet D := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  set a := ZeroTraceSobolev.gradient (ivpre_adj hd ν ω g hg)
  set b := ivderiv_grad e ω ν.1
  set F : Vec d → ℝ := fun x ↦ vecDot (hilbertVectorL2ToVectorL2 a x) (hilbertVectorL2ToVectorL2 b x)
  have hF : Integrable F (volume.restrict D) := by
    refine (L2.integrable_inner a b).congr ?_
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 a, coeFn_hilbertVectorL2ToVectorL2 b] with x h1 h2
    simp only [F]
    rw [h1, h2, HilbertVec.inner_def]
  have hpair := ivderiv_pairing hd e ω ν.2 g hg
  simp only [Subtype.coe_eta] at hpair
  rw [hpair, mul_neg, abs_neg]
  set S : ℕ → Vec d → ℝ := fun J x ↦ ∑ j ∈ Finset.range J, ∑ k ∈ ivselA_index d j, ivselA_chi j k x
  have hint (j : ℕ) (k : Fin d → ℕ) : Integrable (fun x ↦ ivselA_chi j k x * F x) (volume.restrict D) := by
    obtain ⟨K, hK⟩ := (ivselA_chi_contDiff j k).continuous.bounded_above_of_compact_support
      (ivselA_chi_hasCompactSupport j k)
    exact (hF.bdd_mul (ivselA_chi_contDiff j k).continuous.aestronglyMeasurable (Filter.Eventually.of_forall hK))
  have hcellInt (j : ℕ) (k : Fin d → ℕ) (hk : k ∈ ivselA_index d j) :
      ivcell_pairing hd e ν (cube (ivselA_center j k) (-((j : ℤ) + 1))) (ivselA_chi j k) g ω =
        ν.1 * ∫ x in D, ivselA_chi j k x * F x := by
    obtain ⟨h1, h2⟩ := hcell j k hk
    have hg' : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) := hg
    simp only [ivcell_pairing, hg', ↓reduceDIte]
    congr 1
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD
      ((TwoLevel.chainA_cube_subset _ (Int.le_add_one le_rfl)).trans h1) fun x hx ↦ ?_
    have : ivselA_chi j k x = 0 := by
      by_contra hne
      exact hx.2 (h2 (subset_tsupport _ hne))
    simp [this]
  have hT (J : ℕ) : ν.1 * ∫ x in D, S J x * F x =
      ∑ j ∈ Finset.range J, ∑ k ∈ ivselA_index d j,
        ivcell_pairing hd e ν (cube (ivselA_center j k) (-((j : ℤ) + 1))) (ivselA_chi j k) g ω := by
    have e1 : ∫ x in D, S J x * F x = ∑ j ∈ Finset.range J, ∑ k ∈ ivselA_index d j,
        ∫ x in D, ivselA_chi j k x * F x := by
      simp only [S, Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint j k]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ (hcellInt j k hk).symm
  have hlim : Tendsto (fun J ↦ ν.1 * ∫ x in D, S J x * F x) atTop (𝓝 (ν.1 * ∫ x in D, F x)) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖) (fun J ↦ ?_)
      hF.norm ?_ ?_)
    · refine (Continuous.aestronglyMeasurable ?_).mul hF.aestronglyMeasurable
      exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
        (ivselA_chi_contDiff j k).continuous
    · intro J
      refine (ae_restrict_iff' hD).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
      obtain ⟨hnn, hs⟩ := hsum x hx
      have h0 : 0 ≤ S J x := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnn j k
      have h1 : S J x ≤ 1 := sum_le_hasSum (Finset.range J) (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnn j k) hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    · refine (ae_restrict_iff' hD).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have := (hsum x hx).2.tendsto_sum_nat.mul_const (F x)
      simpa [S] using this
  refine le_of_tendsto' (ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp hlim)) fun J ↦ ?_
  simp only [Function.comp_apply]
  rw [hT J]
  refine (ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (ENNReal.sum_le_tsum (Finset.range J))
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _]
  simp only [Real.enorm_eq_ofReal_abs]
  exact le_rfl

/-- Tonelli in the viscosity: a bound `∫ τ L(τ) ≤ B (τ/s₀)^κ` for `τ ≤ ν` gives
`∫ ∫_0^ν L ≤ (B/κ)(ν/s₀)^κ`. -/
private theorem ivselA_tonelli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → ℝ → ℝ) (hL : Measurable fun p : {v : ℝ // 0 < v} × Ω ↦ L p.2 p.1.1)
    {κ s₀ ν B : ℝ} (hκ : 0 < κ) (hs : 0 < s₀) (hν : 0 < ν) (hB : 0 ≤ B)
    (key : ∀ τ : {v : ℝ // 0 < v}, τ.1 ≤ ν →
      ∫⁻ ω, ENNReal.ofReal (τ.1 * L ω τ.1) ∂P ≤ ENNReal.ofReal (B * (τ.1 / s₀) ^ κ)) :
    ∫⁻ ω, (∫⁻ t in Set.Ioc 0 ν, ENNReal.ofReal (L ω t)) ∂P ≤ ENNReal.ofReal (B / κ * (ν / s₀) ^ κ) := by
  classical
  set T : Set (Ω × ℝ) := {p | 0 < p.2}
  set G : Ω × ℝ → ℝ≥0∞ := fun p ↦ if hx : p ∈ T then ENNReal.ofReal (L p.1 p.2) else 0 with hG
  have hGm : Measurable G := by
    refine Measurable.dite (s := T) (f := fun q : T ↦ ENNReal.ofReal (L q.1.1 q.1.2))
      (g := fun _ ↦ 0) ?_ measurable_const (measurableSet_lt measurable_const measurable_snd)
    have hφ : Measurable fun q : T ↦ ((⟨q.1.2, q.2⟩ : {v : ℝ // 0 < v}), q.1.1) :=
      (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)).prodMk
        (measurable_fst.comp measurable_subtype_coe)
    exact (hL.comp hφ).ennreal_ofReal
  have e1 (ω : Ω) : ∫⁻ t in Set.Ioc 0 ν, ENNReal.ofReal (L ω t) = ∫⁻ t in Set.Ioc 0 ν, G (ω, t) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [hG, T, ht.1]
  simp_rw [e1]
  rw [lintegral_lintegral_swap (hGm.aemeasurable)]
  set b : ℝ → ℝ := fun t ↦ B * (s₀ ^ κ)⁻¹ * t ^ (κ - 1) with hb
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) ν, ∫⁻ ω, G (ω, t) ∂P ≤ ENNReal.ofReal (b t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hk := key ⟨t, ht0⟩ ht.2
    have e2 : ∀ ω, G (ω, t) = ENNReal.ofReal (L ω t) := fun ω ↦ by simp [hG, T, ht0]
    simp_rw [e2]
    have hm : Measurable fun ω ↦ ENNReal.ofReal (L ω t) :=
      (hL.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω ↦ ((⟨t, ht0⟩ : {v : ℝ // 0 < v}), ω))).ennreal_ofReal
    have e3 : ∫⁻ ω, ENNReal.ofReal (t * L ω t) ∂P =
        ENNReal.ofReal t * ∫⁻ ω, ENNReal.ofReal (L ω t) ∂P := by
      simp_rw [ENNReal.ofReal_mul ht0.le]
      exact lintegral_const_mul _ hm
    have e4 : t * b t = B * (t / s₀) ^ κ := by
      simp only [hb, Real.div_rpow ht0.le hs.le, Real.rpow_sub_one ht0.ne']
      field_simp
    have h5 : ENNReal.ofReal t * ∫⁻ ω, ENNReal.ofReal (L ω t) ∂P ≤ ENNReal.ofReal t * ENNReal.ofReal (b t) := by
      rw [← ENNReal.ofReal_mul ht0.le, e4]
      simpa only [e3] using hk
    exact (ENNReal.mul_le_mul_iff_right (by simpa using ht0) ENNReal.ofReal_ne_top).1 h5
  refine (setLIntegral_mono' measurableSet_Ioc hbound).trans ?_
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ (κ - 1)) (Set.Ioc 0 ν) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < κ - 1)).1
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht ↦ by
      have := ht.1; positivity))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hν.le, integral_rpow (Or.inl (by linarith))]
  simp only [sub_add_cancel, Real.zero_rpow hκ.ne', sub_zero, Real.div_rpow hν.le hs.le]
  field_simp

/-- The cells of level `j`: `3^{(d-1)j} · |Q| · 3^{2β(j+1)} ≤ 3^{-(j+1)/2}` for `β ≤ 1/4`. -/
private theorem ivselA_geom_term {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : β ≤ 1 / 4) (j : ℕ) :
    (3 : ℝ) ^ ((d - 1) * j) * (((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
      (3 : ℝ) ^ (-2 * β * (((-((j : ℤ) + 1) : ℤ) : ℝ)))) ≤ ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j + 1) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hd1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul h3.le,
    ← Real.rpow_add h3, ← Real.rpow_add h3, ← Real.rpow_natCast, ← Real.rpow_mul h3.le]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  rw [hd1]
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- (e.inv.L1): `ν E‖u̇^ν‖_{L¹(D)} ≤ C|e| η^{κ₁}` and `E ∫_0^ν ‖u̇^t‖_{L¹(D)} dt ≤ C|e| η^{κ₁}`, `η = ν/σ̄_0(0)`. -/
theorem ivselA_L1 (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
      ∃ κ₁ γA : ℝ, 0 < κ₁ ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ C : ℝ, 0 < C ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
        ∀ ν : {v : ℝ // 0 < v}, ν.1 ≤ s₀ → ∀ e : Vec d,
          (∫⁻ ω, ENNReal.ofReal (ν.1 * ivderiv_L1 e ω ν.1) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * vecNorm e * (ν.1 / s₀) ^ κ₁)) ∧
          ∫⁻ ω, (∫⁻ t in Set.Ioc 0 ν.1, ENNReal.ofReal (ivderiv_L1 e ω t)) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * vecNorm e * (ν.1 / s₀) ^ κ₁) := by
  obtain ⟨Ctail, hCt, hcell⟩ := ivcell_pairing_le d hd cstar hc
  refine ⟨Ctail, hCt, fun Creg hCreg hreg ↦ ?_⟩
  obtain ⟨κ₁, γA, hκ, hγA, hcell'⟩ := hcell Creg hCreg hreg
  have hCr : 0 < Creg := by linarith
  refine ⟨κ₁, min γA (1 / (16 * Creg ^ 2)), hκ, lt_min hγA (by positivity), fun γ hγ hγle ↦ ?_⟩
  obtain ⟨C₀, hC₀, hcellγ⟩ := hcell' γ hγ (hγle.trans (min_le_left _ _))
  obtain ⟨CI, Cχ, hCχ, hcard, hcellP, hsumP⟩ := ivselA_partition d
  have hβ : Creg * Real.sqrt γ ≤ 1 / 4 := by
    have h1 : γ ≤ 1 / (16 * Creg ^ 2) := hγle.trans (min_le_right _ _)
    have h2 : (Creg * Real.sqrt γ) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγ.le]
      calc Creg ^ 2 * γ ≤ Creg ^ 2 * (1 / (16 * Creg ^ 2)) := by gcongr
        _ = (1 / 4) ^ 2 := by field_simp; norm_num
    nlinarith [mul_pos hCr (Real.sqrt_pos.2 hγ)]
  set r : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set C₁ : ℝ := C₀ * Cχ * (CI * r * (1 - r)⁻¹) with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have : 0 < 1 - r := by linarith
    positivity
  refine ⟨(C₁ + 1) * (1 + κ₁⁻¹), by positivity, fun M hM hrot s₀ hs₀ ν hν e ↦ ?_⟩
  have hs₀0 : 0 < s₀ := ν.2.trans_le hν
  have key : ∀ τ : {v : ℝ // 0 < v}, τ.1 ≤ s₀ →
      ∫⁻ ω, ENNReal.ofReal (τ.1 * ivderiv_L1 e ω τ.1) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C₁ * vecNorm e * (τ.1 / s₀) ^ κ₁) := by
    intro τ hτ
    set 𝒢 := ivderiv_family d
    set P : ℕ → (Fin d → ℕ) → (Vec d → ℝ) → (ℤ → ShellField d) → ℝ := fun j k g ω ↦
      ivcell_pairing hd e τ (cube (ivselA_center j k) (-((j : ℤ) + 1))) (ivselA_chi j k) g ω with hP
    have hQD (j : ℕ) (k : Fin d → ℕ) (hk : k ∈ ivselA_index d j) :
        cube (ivselA_center j k) (-((j : ℤ) + 1)) ⊆ cube (0 : Vec d) 0 :=
      (TwoLevel.chainA_cube_subset _ (Int.le_add_one le_rfl)).trans (hcellP j k hk).1
    have hmeas (j : ℕ) (k : Fin d → ℕ) (hk : k ∈ ivselA_index d j) :
        Measurable fun ω ↦ ⨆ g ∈ 𝒢, ‖P j k g ω‖ₑ :=
      Measurable.biSup 𝒢 ivderiv_family_countable fun g _ ↦
        (ivselA_pairing_measurable hd e τ (cube_isDomain _ _).1.measurableSet (hQD j k hk)
          (hcellP j k hk).2.1 (hcellP j k hk).2.2.1 g).enorm
    have hpt (ω : ℤ → ShellField d) : ENNReal.ofReal (τ.1 * ivderiv_L1 e ω τ.1) ≤
        ∑' j : ℕ, ∑ k ∈ ivselA_index d j, ⨆ g ∈ 𝒢, ‖P j k g ω‖ₑ := by
      have h1 := ivselA_L1_le_iSup (ZeroTraceSobolev.toL2 (ivderiv_dot e ω τ.1))
      calc ENNReal.ofReal (τ.1 * ivderiv_L1 e ω τ.1)
          = ENNReal.ofReal τ.1 * ENNReal.ofReal (ivderiv_L1 e ω τ.1) := ENNReal.ofReal_mul τ.2.le
        _ ≤ ENNReal.ofReal τ.1 * ⨆ g ∈ 𝒢, ENNReal.ofReal |∫ x in cube (0 : Vec d) 0,
            g x * ZeroTraceSobolev.toL2 (ivderiv_dot e ω τ.1) x| := mul_le_mul_right h1 _
        _ = ⨆ g ∈ 𝒢, ENNReal.ofReal |τ.1 * ∫ x in cube (0 : Vec d) 0,
            g x * ZeroTraceSobolev.toL2 (ivderiv_dot e ω τ.1) x| := by
          simp only [ENNReal.mul_iSup, ← ENNReal.ofReal_mul τ.2.le, abs_mul, abs_of_pos τ.2]
        _ ≤ _ := iSup₂_le fun g hg ↦ (ivselA_pointwise hd e τ ω g (ivderiv_family_ball hg).1
            (fun j k hk ↦ ⟨(hcellP j k hk).1, (hcellP j k hk).2.2.2.1⟩) hsumP).trans
          (ENNReal.tsum_le_tsum fun j ↦ Finset.sum_le_sum fun k _ ↦ le_iSup₂ (f := fun g _ ↦ ‖P j k g ω‖ₑ) g hg)
    set A : ℕ → (Fin d → ℕ) → ℝ := fun j k ↦ C₀ * Cχ * vecNorm e *
      (volume (cube (ivselA_center j k) (-((j : ℤ) + 1)))).toReal *
      (3 : ℝ) ^ (-2 * (1 - ivpre_alpha Creg γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ)) * (τ.1 / s₀) ^ κ₁ with hA
    have hcellb (j : ℕ) (k : Fin d → ℕ) (hk : k ∈ ivselA_index d j) :
        ∫⁻ ω, ⨆ g ∈ 𝒢, ‖P j k g ω‖ₑ ∂M.P.toMeasure ≤ ENNReal.ofReal (A j k) := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcellP j k hk
      exact (lintegral_mono fun ω ↦ biSup_mono fun g hg ↦ ivderiv_family_ball hg).trans
        (hcellγ M hM hrot s₀ hs₀ τ hτ (-((j : ℤ) + 1)) (by omega) (ivselA_center j k) h1 e
          (ivselA_chi j k) Cχ hCχ h2 h3 h4 h5)
    calc ∫⁻ ω, ENNReal.ofReal (τ.1 * ivderiv_L1 e ω τ.1) ∂M.P.toMeasure
        ≤ ∫⁻ ω, ∑' j : ℕ, ∑ k ∈ ivselA_index d j, ⨆ g ∈ 𝒢, ‖P j k g ω‖ₑ ∂M.P.toMeasure := lintegral_mono hpt
      _ = ∑' j : ℕ, ∑ k ∈ ivselA_index d j, ∫⁻ ω, ⨆ g ∈ 𝒢, ‖P j k g ω‖ₑ ∂M.P.toMeasure := by
        rw [lintegral_tsum fun j ↦ (Finset.measurable_sum _ fun k hk ↦ hmeas j k hk).aemeasurable]
        exact tsum_congr fun j ↦ lintegral_finsetSum _ fun k hk ↦ hmeas j k hk
      _ ≤ ∑' j : ℕ, ∑ k ∈ ivselA_index d j, ENNReal.ofReal (A j k) :=
        ENNReal.tsum_le_tsum fun j ↦ Finset.sum_le_sum fun k hk ↦ hcellb j k hk
      _ ≤ ENNReal.ofReal (C₁ * vecNorm e * (τ.1 / s₀) ^ κ₁) := by
        have hn : 0 ≤ vecNorm e := vecNorm_nonneg e
        have hα : 1 - ivpre_alpha Creg γ = Creg * Real.sqrt γ := by unfold ivpre_alpha; ring
        set a0 := C₀ * Cχ * vecNorm e * (τ.1 / s₀) ^ κ₁ with ha0def
        have ha0 : 0 ≤ a0 := by
          have : 0 ≤ (τ.1 / s₀) ^ κ₁ := Real.rpow_nonneg (div_nonneg τ.2.le hs₀0.le) _
          positivity
        have hAk (j : ℕ) (k : Fin d → ℕ) : A j k = a0 * (((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
            (3 : ℝ) ^ (-2 * (Creg * Real.sqrt γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ))) := by
          simp only [hA, TwoLevel.chain_volume_cube, hα, ha0def]; ring
        have hterm (j : ℕ) : ∑ k ∈ ivselA_index d j, ENNReal.ofReal (A j k) ≤
            ENNReal.ofReal ((a0 * CI * r) * r ^ j) := by
          simp only [hAk, Finset.sum_const, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hVW : 0 ≤ ((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
              (3 : ℝ) ^ (-2 * (Creg * Real.sqrt γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ)) := by positivity
          calc ((ivselA_index d j).card : ℝ) * (a0 * (((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
                (3 : ℝ) ^ (-2 * (Creg * Real.sqrt γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ))))
              = a0 * (((ivselA_index d j).card : ℝ) * (((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
                (3 : ℝ) ^ (-2 * (Creg * Real.sqrt γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ)))) := by ring
            _ ≤ a0 * (((CI : ℝ) * 3 ^ ((d - 1) * j)) * (((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
                (3 : ℝ) ^ (-2 * (Creg * Real.sqrt γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ)))) := by
              gcongr
              exact_mod_cast hcard j
            _ = a0 * CI * ((3 : ℝ) ^ ((d - 1) * j) * (((3 : ℝ) ^ (-((j : ℤ) + 1))) ^ d *
                (3 : ℝ) ^ (-2 * (Creg * Real.sqrt γ) * (((-((j : ℤ) + 1) : ℤ)) : ℝ)))) := by ring
            _ ≤ a0 * CI * r ^ (j + 1) := by
              gcongr
              exact ivselA_geom_term (NeZero.pos d) hβ j
            _ = _ := by ring
        refine (ENNReal.tsum_le_tsum hterm).trans ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
          ((summable_geometric_of_lt_one hr0.le hr1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hr0.le hr1]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        simp only [hC₁, ha0def]; ring
  have hη : 0 ≤ (ν.1 / s₀) ^ κ₁ := Real.rpow_nonneg (div_nonneg ν.2.le hs₀0.le) _
  have hn : 0 ≤ vecNorm e := vecNorm_nonneg e
  refine ⟨(key ν hν).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · gcongr
    nlinarith [inv_nonneg.2 hκ.le]
  · refine (ivselA_tonelli M.P.toMeasure (fun ω t ↦ ivderiv_L1 e ω t) (ivderiv_measurable_L1 e) hκ hs₀0 ν.2
      (by positivity) fun τ hτ ↦ key τ (hτ.trans hν)).trans (ENNReal.ofReal_le_ofReal ?_)
    have : C₁ * vecNorm e / κ₁ * (ν.1 / s₀) ^ κ₁ = (C₁ * κ₁⁻¹) * vecNorm e * (ν.1 / s₀) ^ κ₁ := by ring
    rw [this]
    gcongr
    all_goals linarith

end IntermittentField
