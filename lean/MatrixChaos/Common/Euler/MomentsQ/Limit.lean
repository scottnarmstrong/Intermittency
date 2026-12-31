module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import Mathlib.Analysis.SpecialFunctions.Exp
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Product
import MatrixChaos.Common.Law.Convergence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! # Higher moments and convergence of dyadic Euler limits -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {L : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- An almost-everywhere limit of nonnegative integrable functions inherits a convergent
upper bound on their integrals. -/
theorem integrable_integral_le_of_ae_tendsto {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    {b : ℕ → ℝ} {c : ℝ} (hf : ∀ n, Integrable (f n) P)
    (hfn : ∀ n, 0 ≤ᵐ[P] f n) (hg : AEStronglyMeasurable g P) (hgn : 0 ≤ᵐ[P] g)
    (hfg : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hb : ∀ n, (∫ ω, f n ω ∂P) ≤ b n) (ht : Tendsto b atTop (𝓝 c)) :
    Integrable g P ∧ (∫ ω, g ω ∂P) ≤ c := by
  have hc : 0 ≤ c := ge_of_tendsto' ht fun n => (integral_nonneg_of_ae (hfn n)).trans (hb n)
  have he : (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤ ENNReal.ofReal c := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂P :=
        lintegral_congr_ae (hfg.mono fun ω hω => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop :=
        lintegral_liminf_le' fun n => (hf n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
        apply liminf_le_liminf (.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hfn n)]
        exact ENNReal.ofReal_le_ofReal (hb n)
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).liminf_eq
  have hgi := (lintegral_ofReal_ne_top_iff_integrable hg hgn).1 (he.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hgn, ENNReal.ofReal_le_ofReal_iff hc] at he
  exact ⟨hgi, he⟩

private theorem frob_le_sum_abs (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A ≤ ∑ p : Fin d × Fin d, |A p.1 p.2| := by
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
  rw [frobNorm_sq_eq_sum_entries, Fintype.sum_prod_type]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun p : Fin d × Fin d => |A p.1 p.2|) (fun _ _ => abs_nonneg _)
  simp_rw [Fintype.sum_prod_type] at h
  simpa only [sq_abs] using h

private theorem eLpNorm_bound_of_integral {f : Ω → ℝ} {r b : ℝ} (hr : 0 < r)
    (hi : Integrable (fun ω => ‖f ω‖ ^ r) P) (hm : AEStronglyMeasurable f P)
    (hb : (∫ ω, ‖f ω‖ ^ r ∂P) ≤ b) :
    eLpNorm f (ENNReal.ofReal r) P ≤ ENNReal.ofReal b ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hr.le]
  have he (ω : Ω) : ‖f ω‖ₑ ^ r = ENNReal.ofReal (‖f ω‖ ^ r) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  simp_rw [he, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hb) (by positivity)

private theorem unifIntegrable_of_eLpNorm_bound {f : ℕ → Ω → ℝ} {p r M : ℝ≥0∞} (hp : 0 < p)
    (hpr : p < r) (hr : r ≠ ∞) (hM : M ≠ ∞)
    (hm : ∀ n, AEStronglyMeasurable (f n) P) (hb : ∀ n, eLpNorm (f n) r P ≤ M) :
    UnifIntegrable f p P := by
  have hp' : p ≠ ∞ := (hpr.trans (lt_top_iff_ne_top.mpr hr)).ne
  let e := 1 / p.toReal - 1 / r.toReal
  have he : 0 < e := sub_pos.mpr (one_div_lt_one_div_of_lt
    (ENNReal.toReal_pos hp.ne' hp') (ENNReal.toReal_strict_mono hr hpr))
  have hzero : Tendsto (fun δ : ℝ≥0∞ => M * δ ^ e) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ≥0∞ => δ ^ e) 0 :=
      ENNReal.continuous_rpow_const.continuousAt
    simpa only [ENNReal.zero_rpow_of_pos he, mul_zero] using
      ENNReal.Tendsto.const_mul hc.tendsto (Or.inr hM)
  refine unifIntegrable_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp (hzero.eventually (gt_mem_nhds hε))
  refine ⟨δ, hδ, fun n s hs => ?_⟩
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) hpr.le
    ((hm n).mono_measure Measure.restrict_le_self)
  rw [Measure.restrict_apply_univ] at hle
  exact hle.trans ((mul_le_mul' ((eLpNorm_mono_measure (f := f n) Measure.restrict_le_self).trans (hb n))
    (ENNReal.rpow_le_rpow hs he.le)).trans ((hδε (Set.mem_Iic.mpr le_rfl)).le))

namespace IsEulerDriver

private theorem dyadic_bound (h : IsEulerDriver P Λ C₀ B Sig) {q κ : ℝ} (hq : 2 ≤ q) (hκ : 0 ≤ κ)
    (hsq : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ Z : Matrix (Fin d) (Fin d) ℝ,
      (∫ ω, frobNorm ((B b ω - B a ω) * Z) ^ 2 ∂P) ≤
        κ * ((b : ℝ) - a) * frobNorm Z ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun ω => frobNorm (eulerProd B (uniformPartition Λ (2 ^ n)) ω) ^ q) P ∧
        (∫ ω, frobNorm (eulerProd B (uniformPartition Λ (2 ^ n)) ω) ^ q ∂P) ≤
          (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) / 2 * κ * Λ) *
            (1 + C * Real.sqrt ((Λ : ℝ) / (2 : ℝ) ^ n)) := by
  have := h.isProbabilityMeasure
  obtain ⟨C, hC, HC⟩ :=
    integral_frobNorm_rpow_eulerProd_le (d := d) (Ω := Ω) q hq C₀ Λ
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hΛ : Λ = 0
  · subst Λ
    simp only [eulerProd_uniformPartition_zero, frobNorm_one_eq, ← Real.rpow_div_two_eq_sqrt q (Nat.cast_nonneg d)]
    simp
  · have hN : 0 < (2 : ℕ) ^ n := by positivity
    simpa only [mesh_uniformPartition Λ hN, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      using HC le_rfl h hκ hsq _ (isPartition_uniformPartition (lt_of_le_of_ne zero_le (Ne.symm hΛ)) hN)

/-- The Step 1 moment bound passes to every entrywise `L²` limit of the dyadic products. -/
theorem integral_frobNorm_rpow_limit_le (h : IsEulerDriver P Λ C₀ B Sig) {q κ : ℝ}
    (hq : 2 ≤ q) (hκ : 0 ≤ κ)
    (hsq : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ Z : Matrix (Fin d) (Fin d) ℝ,
      (∫ ω, frobNorm ((B b ω - B a ω) * Z) ^ 2 ∂P) ≤
        κ * ((b : ℝ) - a) * frobNorm Z ^ 2)
    (hL : TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition Λ (2 ^ n))) atTop L) :
    Integrable (fun ω => frobNorm (L ω) ^ q) P ∧
      (∫ ω, frobNorm (L ω) ^ q ∂P) ≤ (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) / 2 * κ * Λ) := by
  have := h.isProbabilityMeasure
  obtain ⟨C, _, hC⟩ := h.dyadic_bound hq hκ hsq
  obtain ⟨φ, hφ, hconv⟩ := hL.exists_seq_ae_tendsto
  let D := (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) / 2 * κ * Λ)
  have hcont := continuous_frobNorm_rpow (d := d) (by linarith : 0 ≤ q)
  have ht : Tendsto (fun n : ℕ => (Λ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hbt : Tendsto (fun n => D * (1 + C * Real.sqrt ((Λ : ℝ) / (2 : ℝ) ^ φ n))) atTop (𝓝 D) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero, mul_one] using
      ((((ht.comp hφ.tendsto_atTop).sqrt.const_mul C).const_add 1).const_mul D)
  exact integrable_integral_le_of_ae_tendsto
    (fun n => (hC (φ n)).1) (fun _ => .of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hcont.measurable.aestronglyMeasurable.comp_aemeasurable hL.aemeasurable)
    (.of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hconv.mono fun _ hw => hcont.continuousAt.tendsto.comp hw) (fun n => (hC (φ n)).2) hbt

/-- The dyadic Euler products converge in every finite `Lᵖ` in Frobenius norm. -/
theorem tendsto_eLpNorm_limit (h : IsEulerDriver P Λ C₀ B Sig)
    (hL : TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition Λ (2 ^ n))) atTop L)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => frobNorm (L ω)) p P ∧
      Tendsto (fun n : ℕ => eLpNorm
        (fun ω => frobNorm (eulerProd B (uniformPartition Λ (2 ^ n)) ω - L ω)) p P) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  let X := fun n : ℕ => eulerProd B (uniformPartition Λ (2 ^ n))
  let p' : ℝ≥0∞ := max p 1
  let r := p'.toReal + 2
  let ρ := ENNReal.ofReal r
  let κ := (d : ℝ) ^ 2 * max C₀ 0
  have hpr : p' < ρ := by
    have hpt : p' ≠ ∞ := max_lt (lt_top_iff_ne_top.mpr hp) ENNReal.one_lt_top |>.ne
    rw [← ENNReal.ofReal_toReal hpt]
    change ENNReal.ofReal (max p 1).toReal < ENNReal.ofReal r
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r) |>.mpr (by dsimp [r, p']; linarith)
  have hr : 2 ≤ r := by dsimp [r]; linarith [ENNReal.toReal_nonneg (a := p')]
  have hκ : 0 ≤ κ := by positivity
  have hsq (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ Λ) (Z : Matrix (Fin d) (Fin d) ℝ) :=
    (h.integral_frobNorm_sq_increment_mul_le hab hb Z).2.trans
      (show _ ≤ κ * ((b : ℝ) - a) * frobNorm Z ^ 2 from
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left C₀ 0) (sq_nonneg _))
             (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))) (sq_nonneg _))
  obtain ⟨C, hC, HC⟩ := h.dyadic_bound hr hκ hsq
  have hcm : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => frobNorm A) := by
    simpa only [Real.rpow_one] using continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hX (n : ℕ) : Measurable (X n) :=
    measurable_eulerProd B fun u _ => (h.measurable u.2).sub (h.measurable u.1)
  have hXM (n : ℕ) := (hcm.measurable.comp (hX n)).aestronglyMeasurable (μ := P)
  have hLM := hcm.measurable.aestronglyMeasurable.comp_aemeasurable hL.aemeasurable
  have hLr : MemLp (fun ω => frobNorm (L ω)) ρ P := by
    refine (integrable_norm_rpow_iff hLM (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top).mp ?_
    have hI := (h.integral_frobNorm_rpow_limit_le hr hκ hsq hL).1
    change Integrable (fun ω => ‖frobNorm (L ω)‖ ^ (ENNReal.ofReal r).toReal) P
    simp_rw [ENNReal.toReal_ofReal (show 0 ≤ r by linarith), Real.norm_of_nonneg (frobNorm_nonneg _)]
    exact hI
  refine ⟨hLr.mono_exponent ((le_max_left _ _).trans hpr.le), ?_⟩
  let M := (d : ℝ) ^ (r / 2) * Real.exp (r * (r - 1) / 2 * κ * Λ) *
    (1 + C * Real.sqrt (Λ : ℝ))
  let N := ENNReal.ofReal M ^ (1 / r)
  have hN : N ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hbound (n : ℕ) : eLpNorm (fun ω => frobNorm (X n ω)) ρ P ≤ N := by
    have hib : (∫ ω, frobNorm (X n ω) ^ r ∂P) ≤ M := by
      refine (HC n).2.trans ?_
      dsimp only [M]
      gcongr
      exact div_le_self Λ.coe_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    refine eLpNorm_bound_of_integral (show 0 < r by linarith) ?_ (hXM n) ?_
    · simpa only [Real.norm_of_nonneg (frobNorm_nonneg _)] using (HC n).1
    · simpa only [Real.norm_of_nonneg (frobNorm_nonneg _)] using hib
  have hentry (i j : Fin d) : Tendsto (fun n => eLpNorm (fun ω => X n ω i j - L ω i j) p' P)
      atTop (𝓝 0) := by
    have hm (n : ℕ) := (hX n).eval_matrix (i := i) (j := j) |>.aestronglyMeasurable (μ := P)
    have hLe : MemLp (fun ω => L ω i j) p' P :=
      (hLr.mono' (hL.1 i j).aestronglyMeasurable
        (.of_forall fun ω => abs_apply_le_frobNorm (L ω) i j)).mono_exponent hpr.le
    have hui := unifIntegrable_of_eLpNorm_bound (zero_lt_one.trans_le (le_max_right p 1)) hpr
      ENNReal.ofReal_ne_top hN hm fun n => (eLpNorm_mono (hm n)
        (fun ω => (abs_apply_le_frobNorm (X n ω) i j).trans_eq (Real.norm_of_nonneg (frobNorm_nonneg _)).symm)).trans
        (hbound n)
    exact tendsto_Lp_finite_of_tendstoInMeasure (le_max_right p 1)
      (hpr.trans (ENNReal.ofReal_lt_top)).ne hm hLe hui
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hL.2 i j))
  have hsum : Tendsto (fun n => ∑ k : Fin d × Fin d,
      eLpNorm (fun ω => X n ω k.1 k.2 - L ω k.1 k.2) p' P) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun (k : Fin d × Fin d) _ => hentry k.1 k.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (eLpNorm_le_eLpNorm_of_exponent_le (le_max_left p 1)).trans ?_
  have hdiff : AEStronglyMeasurable (fun ω => frobNorm (X n ω - L ω)) P :=
    hcm.measurable.aestronglyMeasurable.comp_aemeasurable ((hX n).aemeasurable.sub hL.aemeasurable)
  refine (eLpNorm_mono (g := fun ω => ∑ k : Fin d × Fin d, |X n ω k.1 k.2 - L ω k.1 k.2|) hdiff ?_).trans ?_
  · intro ω
    rw [Real.norm_of_nonneg (frobNorm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact frob_le_sum_abs (X n ω - L ω)
  · have hb := eLpNorm_sum_le (μ := P)
      (f := fun k : Fin d × Fin d => fun ω => |X n ω k.1 k.2 - L ω k.1 k.2|)
      (s := Finset.univ) (show 1 ≤ p' from le_max_right p 1)
    have he (k : Fin d × Fin d) : eLpNorm
        (fun ω => |X n ω k.1 k.2 - L ω k.1 k.2|) p' P =
        eLpNorm (fun ω => X n ω k.1 k.2 - L ω k.1 k.2) p' P := by
      exact eLpNorm_norm _ (((hX n).eval_matrix (i := k.1) (j := k.2)).aestronglyMeasurable.sub
        (hL.1 k.1 k.2).aestronglyMeasurable)
    have hfun : (∑ k : Fin d × Fin d, fun ω => |X n ω k.1 k.2 - L ω k.1 k.2|) =
        (fun ω => ∑ k : Fin d × Fin d, |X n ω k.1 k.2 - L ω k.1 k.2|) := by
      funext ω
      rw [Finset.sum_apply]
    rw [hfun] at hb
    simpa only [he] using hb

end IsEulerDriver
end MatrixChaos
