module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Probability.Distributions.Gaussian.Real
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Exponents.Dimension.Cells
import LagrangianIntermittency.Peclet.Upper.Cover
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Gaussian smoothing of functions with mean zero on cells (Proposition 4.8, Step 5)

`sections/12-decay.tex:78-79`. If `|g| ≤ B` has mean zero on each cell of side `3^l` of `□_k` and `G
= g 1_{□_k}`, then `|(p_ς * G)(x)| ≤ B 2^d d 3^l / ς` for the Gaussian density `p_ς` with covariance
`ς² Id` (`lldec3_gaussian_cells`). The paper uses Poincaré's inequality in `L¹` of a cell and
`‖∇p_ς‖_{L¹} ≤ C/ς`; here the mean zero condition replaces `p_ς(x − ·)` by its differences on the
cell, which are controlled by the `L¹` modulus of translation of `p_ς`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- `‖φ_v(· + a) − φ_v‖_{L¹} ≤ |a| / √v` for the centred Gaussian density `φ_v`. -/
private theorem lldec3_translate_one {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ t, |gaussianPDFReal 0 v (t + a) - gaussianPDFReal 0 v t| ≤ |a| / Real.sqrt v := by
  set φ := gaussianPDFReal 0 v with hφ
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_of_ne_zero hv
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv0
  have hφi : Integrable φ := integrable_gaussianPDFReal 0 v
  have hle (t : ℝ) : φ t ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    simp only [hφ, gaussianPDFReal, sub_zero]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
  have hmono (s t : ℝ) (h : s ^ 2 ≤ t ^ 2) : φ t ≤ φ s := by
    simp only [hφ, gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)
  have key (b : ℝ) (hb : 0 ≤ b) : ∫ t, |φ (t + b) - φ t| ≤ b / Real.sqrt v := by
    have hb' : Integrable (fun t ↦ φ (t + b)) := hφi.comp_add_right b
    have hshift (c : Set ℝ) :
        ∫ t in (fun t ↦ t + b) ⁻¹' c, φ (t + b) = ∫ t in c, φ t :=
      (measurePreserving_add_right volume b).setIntegral_preimage_emb
        (MeasurableEquiv.addRight b).measurableEmbedding φ c
    have e1 : (fun t : ℝ ↦ t + b) ⁻¹' Set.Ici (b / 2) = Set.Ici (-(b / 2)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ici]; constructor <;> intro h <;> linarith
    have e2 : (fun t : ℝ ↦ t + b) ⁻¹' Set.Iio (b / 2) = Set.Iio (-(b / 2)) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Iio]; constructor <;> intro h <;> linarith
    have h1 : ∫ t in Set.Ici (-(b / 2)), |φ (t + b) - φ t| =
        (∫ t in Set.Ici (-(b / 2)), φ t) - ∫ t in Set.Ici (b / 2), φ t := by
      rw [← hshift (Set.Ici (b / 2)), e1, ← integral_sub hφi.integrableOn hb'.integrableOn]
      refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      have : φ (t + b) ≤ φ t := hmono _ _ (by
        have ht' : -(b / 2) ≤ t := ht
        nlinarith)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 this)]
    have h2 : ∫ t in Set.Iio (-(b / 2)), |φ (t + b) - φ t| =
        (∫ t in Set.Iio (b / 2), φ t) - ∫ t in Set.Iio (-(b / 2)), φ t := by
      rw [← hshift (Set.Iio (b / 2)), e2, ← integral_sub hb'.integrableOn hφi.integrableOn]
      refine setIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
      have : φ t ≤ φ (t + b) := hmono _ _ (by
        have ht' : t < -(b / 2) := ht
        nlinarith)
      rw [abs_of_nonneg (sub_nonneg.2 this)]
    have hab : Integrable (fun t ↦ |φ (t + b) - φ t|) := (hb'.sub hφi).abs
    have hsplit := integral_add_compl (measurableSet_Ici (a := -(b / 2))) hab
    rw [Set.compl_Ici, h1, h2] at hsplit
    have d1 : (∫ t in Set.Ici (-(b / 2)), φ t) - ∫ t in Set.Iio (-(b / 2)), φ t =
        (∫ t, φ t) - 2 * ∫ t in Set.Iio (-(b / 2)), φ t := by
      have := integral_add_compl (measurableSet_Ici (a := -(b / 2))) hφi
      rw [Set.compl_Ici] at this
      linarith
    have d2 : (∫ t in Set.Iio (b / 2), φ t) - ∫ t in Set.Ici (b / 2), φ t =
        2 * (∫ t in Set.Iio (b / 2), φ t) - ∫ t, φ t := by
      have := integral_add_compl (measurableSet_Ici (a := b / 2)) hφi
      rw [Set.compl_Ici] at this
      linarith
    have d3 : (∫ t in Set.Iio (b / 2), φ t) - ∫ t in Set.Iio (-(b / 2)), φ t =
        ∫ t in Set.Ico (-(b / 2)) (b / 2), φ t := by
      have hu : Set.Iio (b / 2) = Set.Iio (-(b / 2)) ∪ Set.Ico (-(b / 2)) (b / 2) :=
        (Set.Iio_union_Ico_eq_Iio (by linarith)).symm
      have hdis : Disjoint (Set.Iio (-(b / 2))) (Set.Ico (-(b / 2)) (b / 2)) :=
        Set.disjoint_left.2 fun t (h1 : t < -(b / 2)) h2 ↦ absurd h2.1 (not_le.2 h1)
      rw [hu, setIntegral_union hdis measurableSet_Ico hφi.integrableOn hφi.integrableOn]
      ring
    have e : ∫ t, |φ (t + b) - φ t| = 2 * ∫ t in Set.Ico (-(b / 2)) (b / 2), φ t := by
      rw [← hsplit, ← d3]
      linarith
    have hI : ∫ t in Set.Ico (-(b / 2)) (b / 2), φ t ≤ b * (Real.sqrt (2 * Real.pi * v))⁻¹ := by
      refine (setIntegral_mono_on hφi.integrableOn (integrableOn_const measure_Ico_lt_top.ne)
        measurableSet_Ico fun t _ ↦ hle t).trans_eq ?_
      rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
      ring
    have h2pi : 2 * Real.sqrt v ≤ Real.sqrt (2 * Real.pi * v) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hv0.le]
      nlinarith [Real.two_le_pi]
    have h2pi0 : 0 < Real.sqrt (2 * Real.pi * v) := lt_of_lt_of_le (by positivity) h2pi
    rw [e]
    refine (mul_le_mul_of_nonneg_left hI zero_le_two).trans ?_
    rw [le_div_iff₀ hsv, show 2 * (b * (Real.sqrt (2 * Real.pi * v))⁻¹) * Real.sqrt v =
      b * (2 * Real.sqrt v / Real.sqrt (2 * Real.pi * v)) by ring]
    exact mul_le_of_le_one_right hb ((div_le_one h2pi0).2 h2pi)
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact key a ha
  · rw [abs_of_nonpos ha]
    refine le_of_eq_of_le ?_ (key (-a) (neg_nonneg.2 ha))
    rw [← integral_add_right_eq_self (fun t ↦ |φ (t + -a) - φ t|) a]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [add_neg_cancel_right]
    exact abs_sub_comm _ _

/-- The `L¹` modulus of translation of the product Gaussian density:
`‖p(· + h) − p‖_{L¹} ≤ d ‖h‖_∞ / √v`. -/
private theorem lldec3_translate_pi {v : ℝ≥0} (hv : v ≠ 0) (h : Vec d) :
    ∫ y : Vec d, |(∏ i, gaussianPDFReal 0 v (y i + h i)) - ∏ i, gaussianPDFReal 0 v (y i)| ≤
      d * (‖h‖ / Real.sqrt v) := by
  set φ := gaussianPDFReal 0 v with hφ
  have hφi : Integrable φ := integrable_gaussianPDFReal 0 v
  have hφ0 (t : ℝ) : 0 ≤ φ t := gaussianPDFReal_nonneg _ _ _
  have hφ1 : ∫ t, φ t = 1 := integral_gaussianPDFReal_eq_one 0 hv
  have hsv : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  -- the hybrid products
  let f (k : ℕ) (i : Fin d) (t : ℝ) : ℝ := if (i : ℕ) < k then φ (t + h i) else φ t
  let H (k : ℕ) (y : Vec d) : ℝ := ∏ i, f k i (y i)
  have hfi (k : ℕ) (i : Fin d) : Integrable (f k i) := by
    by_cases hi : (i : ℕ) < k
    · simpa only [f, ite_eq_left hi] using hφi.comp_add_right (h i)
    · simpa only [f, ite_eq_right hi] using hφi
  have hHi (k : ℕ) : Integrable (H k) := Integrable.fintype_prod (hfi k)
  have hstep (k : Fin d) : ∫ y, |H (k + 1) y - H k y| ≤ ‖h‖ / Real.sqrt v := by
    set u : Fin d → ℝ → ℝ := fun i t ↦
      if i = k then |φ (t + h k) - φ t| else f k i t with hu
    have e (y : Vec d) : |H (k + 1) y - H k y| = ∏ i, u i (y i) := by
      have hk1 : f (k + 1) k (y k) = φ (y k + h k) := ite_eq_left (Nat.lt_succ_self _)
      have hk0 : f k k (y k) = φ (y k) := ite_eq_right (lt_irrefl _)
      have hrest (i : Fin d) (hi : i ≠ k) : f (k + 1) i (y i) = f k i (y i) := by
        have : (i : ℕ) ≠ k := fun h' ↦ hi (Fin.ext h')
        have hiff : ((i : ℕ) < k + 1) ↔ (i : ℕ) < k := by omega
        simp only [f, hiff]
      have h1 : H (k + 1) y = φ (y k + h k) * ∏ i ∈ Finset.univ.erase k, f k i (y i) := by
        rw [← hk1]
        refine ((Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm).trans ?_
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ hrest i (Finset.ne_of_mem_erase hi))
      have h2 : H k y = φ (y k) * ∏ i ∈ Finset.univ.erase k, f k i (y i) := by
        rw [← hk0]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      have h3 : ∏ i, u i (y i) =
          |φ (y k + h k) - φ (y k)| * ∏ i ∈ Finset.univ.erase k, f k i (y i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        refine congrArg₂ _ (ite_eq_left rfl) (Finset.prod_congr rfl fun i hi ↦ ?_)
        exact ite_eq_right (Finset.ne_of_mem_erase hi)
      have h4 : 0 ≤ ∏ i ∈ Finset.univ.erase k, f k i (y i) :=
        Finset.prod_nonneg fun i _ ↦ by simp only [f]; split_ifs <;> exact hφ0 _
      rw [h1, h2, h3, ← sub_mul, abs_mul, abs_of_nonneg h4]
    simp only [e]
    rw [integral_fintype_prod_volume_eq_prod]
    have h1 (i : Fin d) (hi : i ≠ k) : ∫ t, u i t = 1 := by
      simp only [hu, ite_eq_right hi, f]
      split_ifs
      · rw [integral_add_right_eq_self φ (h i), hφ1]
      · exact hφ1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      Finset.prod_eq_one fun i hi ↦ h1 i (Finset.ne_of_mem_erase hi), mul_one]
    simp only [hu, ite_eq_left rfl]
    refine (lldec3_translate_one hv (h k)).trans (div_le_div_of_nonneg_right ?_ hsv)
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm h k
  have htel (y : Vec d) : |H d y - H 0 y| ≤ ∑ k : Fin d, |H (k + 1) y - H k y| := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ |H (k + 1) y - H k y|) d,
      ← Finset.sum_range_sub (fun k ↦ H k y) d]
    exact Finset.abs_sum_le_sum_abs _ _
  have hd (y : Vec d) : H d y = ∏ i, φ (y i + h i) :=
    Finset.prod_congr rfl fun i _ ↦ ite_eq_left i.2
  have h0 (y : Vec d) : H 0 y = ∏ i, φ (y i) :=
    Finset.prod_congr rfl fun i _ ↦ ite_eq_right (Nat.not_lt_zero _)
  have hab (k : Fin d) : Integrable (fun y ↦ |H (k + 1) y - H k y|) := ((hHi _).sub (hHi _)).abs
  have hsum : Integrable (fun y ↦ ∑ k : Fin d, |H (k + 1) y - H k y|) :=
    integrable_finsetSum _ fun k _ ↦ hab k
  simp only [← hd, ← h0]
  refine (integral_mono ((hHi d).sub (hHi 0)).abs hsum htel).trans ?_
  rw [integral_finsetSum _ fun k _ ↦ hab k]
  refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The product Gaussian measure has the product density. -/
private theorem lldec3_pi_gaussian (x : Vec d) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun i ↦ gaussianReal (x i) v) =
      volume.withDensity (fun y : Vec d ↦
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (y i - x i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have e (i : Fin d) (t : ℝ) : gaussianPDFReal 0 v (t - x i) = gaussianPDFReal (x i) v t := by
    rw [gaussianPDFReal_sub, zero_add]
  simp only [e]
  have hi : Integrable (fun y : Vec d ↦ ∏ i, gaussianPDFReal (x i) v (y i)) :=
    Integrable.fintype_prod fun i ↦ integrable_gaussianPDFReal (x i) v
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ fun y ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _),
    volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun t ↦ gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ ↦ (gaussianReal_apply_eq_integral (x i) hv (s i)).symm

/-- On one cell, mean zero replaces the weight `q` by its differences:
`‖∫_Q g q‖ |Q| ≤ B ∫_Q ∫_{|h| < r} |q(w + h) − q(w)| dh dw`, when `Q` has diameter `< r`. -/
private theorem lldec3_cell_le {Q : Set (Vec d)} (hQm : MeasurableSet Q)
    (hQt : volume Q ≠ ⊤) {r : ℝ} (hdiam : ∀ w ∈ Q, ∀ w' ∈ Q, ‖w' - w‖ < r) {g q : Vec d → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ w, |g w| ≤ B) (hq : Integrable q) (hqm : Measurable q)
    (h0 : ∫ w in Q, g w = 0) :
    volume Q * ENNReal.ofReal |∫ w in Q, g w * q w| ≤
      ENNReal.ofReal B * ∫⁻ w in Q,
        ∫⁻ h in Metric.ball (0 : Vec d) r, ENNReal.ofReal |q (w + h) - q w| := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQt
  have hgi : IntegrableOn g Q :=
    Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun w ↦ by simpa using hB w)
  have hgq : IntegrableOn (fun w ↦ g w * q w) Q :=
    hq.integrableOn.bdd_mul (c := B) hg.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by simpa using hB w)
  set A := ∫ w in Q, g w * q w with hA
  have hpt (w' : Vec d) (hw' : w' ∈ Q) : ENNReal.ofReal |A| ≤
      ENNReal.ofReal B * ∫⁻ w in Q, ENNReal.ofReal |q w' - q w| := by
    have e : A = ∫ w in Q, g w * (q w - q w') := by
      simp only [mul_sub]
      rw [integral_sub hgq (hgi.mul_const _), integral_mul_const, h0, zero_mul, sub_zero]
    rw [← lintegral_const_mul _ (by fun_prop), ← Real.norm_eq_abs, ofReal_norm, e]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w ↦ ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_sub_comm (q w)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB w)) _
  have h1 : volume Q * ENNReal.ofReal |A| ≤
      ∫⁻ w' in Q, ENNReal.ofReal B * ∫⁻ w in Q, ENNReal.ofReal |q w' - q w| := by
    rw [mul_comm, ← setLIntegral_const]
    exact setLIntegral_mono' hQm fun w' hw' ↦ hpt w' hw'
  refine h1.trans_eq (lintegral_const_mul _ ?_) |>.trans ?_
  · exact Measurable.lintegral_prod_right' (ν := volume.restrict Q)
      (f := fun p : Vec d × Vec d ↦ ENNReal.ofReal |q p.1 - q p.2|) (by fun_prop)
  refine mul_le_mul_right ?_ _
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_mono' hQm fun w hw ↦ ?_
  have e : ∫⁻ h in Metric.ball (0 : Vec d) r, ENNReal.ofReal |q (w + h) - q w| =
      ∫⁻ w' in Metric.ball w r, ENNReal.ofReal |q w' - q w| := by
    have h := (measurePreserving_add_left volume w).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft w).measurableEmbedding
      (fun w' ↦ ENNReal.ofReal |q w' - q w|) (Metric.ball w r)
    rwa [show (fun h ↦ w + h) ⁻¹' Metric.ball w r = Metric.ball (0 : Vec d) r by
      ext h; simp [dist_eq_norm]] at h
  rw [e]
  refine lintegral_mono_set fun w' hw' ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact hdiam w hw w' hw'

/-- **Gaussian smoothing of a function with mean zero on cells** (12:78-79). If `|g| ≤ B` has mean
zero on each cell of side `3^l` of `□_k`, then the expectation of `g 1_{□_k}` under the Gaussian
with mean `x` and covariance `v Id` is at most `B 2^d d 3^l / √v`. -/
theorem lldec3_gaussian_cells (x : Vec d) {v : ℝ≥0} (hv : v ≠ 0) {l k : ℤ} (hlk : l ≤ k)
    {g : Vec d → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ w, |g w| ≤ B)
    (h0 : ∀ y ∈ cellIndex d l k, ∫ w in cube (latticePt l y) l, g w = 0) :
    |∫ w, (cube (0 : Vec d) k).indicator g w ∂Measure.pi (fun i ↦ gaussianReal (x i) v)| ≤
      B * (2 ^ d * d * (3 : ℝ) ^ l / Real.sqrt v) := by
  have : Fintype (cellIndex d l k) :=
    (AnomalousScaling.Weighted.finite_cellIndex_window hlk).fintype
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 (by exact_mod_cast pos_of_ne_zero hv)
  have h3 : (0 : ℝ) < 3 ^ l := zpow_pos (by norm_num) _
  set q : Vec d → ℝ := fun w ↦ ∏ i, gaussianPDFReal 0 v (w i - x i) with hq
  have hq0 (w : Vec d) : 0 ≤ q w := Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _
  have hqm : Measurable q := by fun_prop
  have hqi : Integrable q :=
    Integrable.fintype_prod fun i ↦ (integrable_gaussianPDFReal 0 v).comp_sub_right (x i)
  set Q : cellIndex d l k → Set (Vec d) := fun y ↦ cube (latticePt l y.1) l with hQ
  have hball (c : Vec d) : cube c l = Metric.ball c ((3 : ℝ) ^ l / 2) :=
    IntermittentField.Dimension.cube_eq_ball c l
  have hQm (y) : MeasurableSet (Q y) := by rw [hQ]; simp only [hball]; exact measurableSet_ball
  have hQvol (y) : volume (Q y) = ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) := by
    simp only [hQ, hball]
    rw [Real.volume_pi_ball _ (by positivity), Fintype.card_fin, mul_div_cancel₀ _ two_ne_zero]
  have hcell (y : Fin d → ℤ) :
      (0 : Vec d) + (3 : ℝ) ^ l • (fun i ↦ (y i : ℝ)) = latticePt l y := by
    rw [zero_add, latticePt]
  obtain ⟨hdisj, -, hae⟩ := cube_cellPartition hlk (0 : Vec d)
  simp only [hcell] at hdisj hae
  have hdisj' : Pairwise (Function.onFun Disjoint Q) := fun y z hyz ↦
    hdisj y.2 z.2 (fun h ↦ hyz (Subtype.ext h))
  have hU : cube (0 : Vec d) k =ᵐ[volume] ⋃ y, Q y := by
    rw [Set.iUnion_subtype]; exact hae
  have hUm : MeasurableSet (cube (0 : Vec d) k) := by
    rw [IntermittentField.Dimension.cube_eq_ball]; exact measurableSet_ball
  -- the expectation as a sum over the cells
  have hgq : Integrable (fun w ↦ g w * q w) :=
    hqi.bdd_mul (c := B) hg.aestronglyMeasurable (ae_of_all _ fun w ↦ by simpa using hB w)
  have e : ∫ w, (cube (0 : Vec d) k).indicator g w ∂Measure.pi (fun i ↦ gaussianReal (x i) v) =
      ∑ y, ∫ w in Q y, g w * q w := by
    rw [lldec3_pi_gaussian x hv, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have e1 : (fun w ↦ (ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (w i - x i))).toReal •
        (cube (0 : Vec d) k).indicator g w) =
        (cube (0 : Vec d) k).indicator fun w ↦ g w * q w := by
      funext w
      rw [ENNReal.toReal_ofReal (hq0 w), smul_eq_mul]
      by_cases hw : w ∈ cube (0 : Vec d) k
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, mul_comm]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]
    rw [e1, integral_indicator hUm, setIntegral_congr_set hU]
    exact (integral_iUnion_fintype hQm hdisj' fun _ ↦ hgq.integrableOn)
  set Φ : Vec d → ℝ≥0∞ := fun w ↦
    ∫⁻ h in Metric.ball (0 : Vec d) ((3 : ℝ) ^ l), ENNReal.ofReal |q (w + h) - q w| with hΦ
  have hΦint : ∫⁻ w, Φ w ≤
      ENNReal.ofReal ((2 * (3 : ℝ) ^ l) ^ d * (d * ((3 : ℝ) ^ l / Real.sqrt v))) := by
    rw [hΦ, lintegral_lintegral_swap (by fun_prop)]
    have hin : ∀ h ∈ Metric.ball (0 : Vec d) ((3 : ℝ) ^ l),
        ∫⁻ w, ENNReal.ofReal |q (w + h) - q w| ≤
          ENNReal.ofReal (d * ((3 : ℝ) ^ l / Real.sqrt v)) := by
      intro h hh
      rw [mem_ball_zero_iff] at hh
      have hqh : Integrable (fun w ↦ |q (w + h) - q w|) := ((hqi.comp_add_right h).sub hqi).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hqh (ae_of_all _ fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2 : ∫ w, |q (w + h) - q w| = ∫ y : Vec d,
          |(∏ i, gaussianPDFReal 0 v (y i + h i)) - ∏ i, gaussianPDFReal 0 v (y i)| := by
        rw [← integral_add_right_eq_self (fun w ↦ |q (w + h) - q w|) x]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [hq, Pi.add_apply, add_sub_cancel_right]
        congr 2
        exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
      rw [e2]
      refine (lldec3_translate_pi hv h).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact div_le_div_of_nonneg_right hh.le hsv.le
    refine (setLIntegral_mono' measurableSet_ball hin).trans_eq ?_
    rw [setLIntegral_const, Real.volume_pi_ball _ h3, Fintype.card_fin,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hsum : ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) *
      ENNReal.ofReal (∑ y, |∫ w in Q y, g w * q w|) ≤
      ENNReal.ofReal B *
        ENNReal.ofReal ((2 * (3 : ℝ) ^ l) ^ d * (d * ((3 : ℝ) ^ l / Real.sqrt v))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, Finset.mul_sum]
    have hc (y : cellIndex d l k) : ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) *
        ENNReal.ofReal |∫ w in Q y, g w * q w| ≤ ENNReal.ofReal B * ∫⁻ w in Q y, Φ w := by
      rw [← hQvol y]
      refine lldec3_cell_le (hQm y) (by rw [hQvol]; simp)
        (fun w hw w' hw' ↦ ?_) hg hB hqi hqm (h0 y.1 y.2)
      simp only [hQ, hball, Metric.mem_ball] at hw hw'
      rw [← dist_eq_norm]
      linarith [dist_triangle_right w' w (latticePt l y.1)]
    refine (Finset.sum_le_sum fun y _ ↦ hc y).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right (le_trans ?_ hΦint) _
    rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion hQm hdisj']
    exact setLIntegral_le_lintegral _ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (pow_pos h3 d))
  exact hsum.trans_eq (by rw [mul_pow]; ring)

end LagrangianIntermittency.Decay
