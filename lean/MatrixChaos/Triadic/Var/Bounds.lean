module

public import MatrixChaos.Triadic.Mart.Mass
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import MatrixChaos.Common.Law.NullSets

/-! # Variance comparison for the triadic martingale -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal BigOperators

namespace MatrixChaos.Triadic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {u : ℕ → Ω → ℝ}

private theorem variance_eq_centeredLpNorm_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    variance f P = (eLpNorm (fun ω => f ω - ∫ z, f z ∂P) 2 P).toReal ^ 2 := by
  let g := fun ω => f ω - ∫ z, f z ∂P
  have hg : MemLp g 2 P := hf.sub (memLp_const _)
  rw [variance_eq_integral hf.aemeasurable]
  change (∫ ω, g ω ^ 2 ∂P) = _
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [Real.norm_eq_abs, Real.rpow_natCast, sq_abs, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (g ω))]

private theorem triadic_martingale_variance_mono (hu : Martingale u 𝒢 P)
    (hLp : ∀ n, MemLp (u n) 2 P) {n m : ℕ} (hnm : n ≤ m) :
    variance (u n) P ≤ variance (u m) P := by
  let c := ∫ ω, u m ω ∂P
  have he : (∫ ω, u n ω ∂P) = c := by
    simpa only [Measure.restrict_univ, c] using hu.setIntegral_eq hnm MeasurableSet.univ
  have hconst : MemLp (fun _ : Ω => c) 2 P := memLp_const _
  have hcenter : P[(fun ω => u m ω - c) | 𝒢 n] =ᵐ[P] fun ω => u n ω - c := by
    have hc := condExp_of_stronglyMeasurable (𝒢.le n)
      (show StronglyMeasurable[𝒢 n] (fun _ : Ω => c) from stronglyMeasurable_const) (hconst.integrable one_le_two)
    exact (condExp_sub (hu.integrable m) (hconst.integrable one_le_two) (𝒢 n)).trans
      ((hu.condExp_ae_eq hnm).sub (Filter.EventuallyEq.of_eq hc))
  have hle := eLpNorm_condExp_le_eLpNorm (μ := P) (m := 𝒢 n)
    (fun ω => u m ω - c) one_le_two
  rw [eLpNorm_congr_ae hcenter] at hle
  rw [variance_eq_centeredLpNorm_sq (hLp n), variance_eq_centeredLpNorm_sq (hLp m), he]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ((hLp m).sub hconst).eLpNorm_ne_top hle) 2

private theorem triadic_variance_tendsto {Z : Ω → ℝ} (hLp : ∀ n, MemLp (u n) 2 P)
    (hZ : MemLp Z 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => u n ω - Z ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => variance (u n) P) atTop (𝓝 (variance Z P)) := by
  have hmean := tendsto_integral_of_L1 Z hZ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun n => (hLp n).integrable one_le_two)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun n => by
        change (∫⁻ ω, ‖(u n - Z) ω‖ₑ ∂P) ≤ eLpNorm (u n - Z) 2 P
        rw [← eLpNorm_one_eq_lintegral_enorm ((hLp n).sub hZ).aestronglyMeasurable]
        exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
  have hU := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hLp Z hZ).2 hlim
  have hsq := hU.inner (𝕜 := ℝ) hU
  have hinner {f : Ω → ℝ} (hf : MemLp f 2 P) :
      inner ℝ (hf.toLp f) (hf.toLp f) = ∫ ω, f ω ^ 2 ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, pow_two]
  simp only [hinner] at hsq
  simpa only [variance_eq_sub, hLp, hZ, Pi.pow_apply] using hsq.sub (hmean.pow 2)

/-- A square-integrable martingale dominates its initial variance at every finite index
and at any square-integrable limit. -/
theorem triadic_martingale_variance_bounds (hu : Martingale u 𝒢 P)
    (hLp : ∀ n, MemLp (u n) 2 P) :
    (∀ n, variance (u 0) P ≤ variance (u n) P) ∧
    ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun n => eLpNorm (fun ω => u n ω - Z ω) 2 P) atTop (𝓝 0) →
      variance (u 0) P ≤ variance Z P := by
  have h n := triadic_martingale_variance_mono hu hLp (Nat.zero_le n)
  exact ⟨h, fun Z hZ hlim => le_of_tendsto_of_tendsto' tendsto_const_nhds
    (triadic_variance_tendsto hLp hZ hlim) h⟩

private theorem triadic_martingale_finsetSum {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → Ω → ℝ} (hf : ∀ i ∈ s, Martingale (f i) 𝒢 P) :
    Martingale (∑ i ∈ s, f i) 𝒢 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact martingale_const 𝒢 P (0 : ℝ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

/-- The pairing with a compactly supported continuous vector field is a square-integrable
martingale. -/
theorem martingale_triadic_pairing (hd : 2 ≤ d) (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0)
    (hv : Continuous v) (hvc : HasCompactSupport v) (e : Fin d → ℝ) :
    let Z := fun n ω => ∫ x, v x ⬝ᵥ (triadicE P X β n ω x *ᵥ e)
    Martingale Z (fieldFiltration P X fun k => measurable_pi_iff.2 fun _ =>
      (hXm k).of_uncurry_right) P ∧ ∀ n, MemLp (Z n) 2 P := by
  let f (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) := v x i
  have hfc i : Continuous (f i) := (continuous_apply i).comp hv
  have hfs i : HasCompactSupport (f i) := by
    exact hvc.comp_left (g := fun w : Fin d → ℝ => w i) (Pi.zero_apply i)
  have hfb (i : Fin d) : ∃ C, ∀ x, |f i x| ≤ C := (hfs i).exists_bound_of_continuous (hfc i)
  let K := tsupport v
  let μ := volume.restrict K
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hvc.measure_lt_top.ne
  let q (ij : Fin d × Fin d) (n : ℕ) (ω : Ω) :=
    e ij.2 * triadicM P X β n (f ij.1) ω ij.1 ij.2
  let Q : ℕ → Ω → ℝ := ∑ ij, q ij
  have hqLp n (ij : Fin d × Fin d) : MemLp (q ij n) 2 P :=
    (memLp_triadicM hX hXm hm (hfc ij.1).measurable (hfb ij.1)
      ((hfs ij.1).isBounded.subset subset_closure) n ij.1 ij.2).const_mul _
  have hQLp n : MemLp (Q n) 2 P := by
    have hh : Q n = fun ω => ∑ ij, q ij n ω := by
      funext ω
      simp only [Q, Finset.sum_apply]
    rw [hh]
    exact memLp_finsetSum Finset.univ (fun ij _ => hqLp n ij)
  have heq n : (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β n ω x *ᵥ e)) =ᵐ[P] Q n := by
    have hi (ij : Fin d × Fin d) : Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        f ij.1 p.2 * triadicE P X β n p.1 p.2 ij.1 ij.2) (P.prod μ) := by
      obtain ⟨C, hC⟩ := hfb ij.1
      have hw : MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => f ij.1 p.2) ∞ (P.prod μ) :=
        MemLp.of_bound ((hfc ij.1).measurable.comp measurable_snd).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun p => hC p.2)
      exact (hw.fun_mul (memLp_triadicE_joint hX hXm hm n ij.1 ij.2
        (p := 2) (by norm_num))).integrable one_le_two
    have hs : ∀ᵐ ω ∂P, ∀ ij : Fin d × Fin d, Integrable
        (fun x => f ij.1 x * triadicE P X β n ω x ij.1 ij.2) volume := by
      rw [ae_all_iff]
      intro ij
      filter_upwards [(hi ij).prod_right_ae] with ω hω
      change IntegrableOn (fun x => f ij.1 x * triadicE P X β n ω x ij.1 ij.2) K at hω
      exact hω.integrable_of_forall_notMem_eq_zero (fun x hx => by
        have hxv := image_eq_zero_of_notMem_tsupport hx
        simp [f, hxv])
    filter_upwards [hs] with ω hω
    simp only [Q, q, Finset.sum_apply]
    change (∫ x, v x ⬝ᵥ (triadicE P X β n ω x *ᵥ e)) =
      ∑ ij : Fin d × Fin d, e ij.2 * ∫ x, f ij.1 x * triadicE P X β n ω x ij.1 ij.2
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun ij _ => (hω ij).const_mul _)]
    congr 1
    funext x
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hmeas n : Measurable (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β n ω x *ᵥ e)) := by
    have hj : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        v p.2 ⬝ᵥ (triadicE P X β n p.1 p.2 *ᵥ e)) := by
      simp only [dotProduct, mulVec]
      exact Finset.measurable_sum _ fun i _ =>
        ((hfc i).measurable.comp measurable_snd).mul (Finset.measurable_sum _ fun j _ =>
          (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
            (measurable_triadicE (P := P) (β := β) hXm n)).mul_const (e j))
    exact (hj.stronglyMeasurable.integral_prod_right').measurable
  let F := fieldFiltration P X fun k => measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right
  have hmar : Martingale Q F P := triadic_martingale_finsetSum _ fun ij _ =>
    ((martingale_and_mean_triadicM hd hX hXm hm (hfc ij.1).measurable (hfb ij.1)
      ((hfs ij.1).isBounded.subset subset_closure)).1 ij.1 ij.2).smul (e ij.2)
  have had n : StronglyMeasurable[F n]
      (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β n ω x *ᵥ e)) := by
    have h := measurable_sup_nullSets_of_ae_eq (F.le n) (hmeas n)
      (hmar.stronglyMeasurable n).measurable (heq n)
    have hle : MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0} ≤ F n := le_sup_right
    rw [sup_eq_left.mpr hle] at h
    exact h.stronglyMeasurable
  exact ⟨hmar.congr had
    (fun n => (heq n).symm), fun n => (hQLp n).ae_eq (heq n).symm⟩

end MatrixChaos.Triadic
