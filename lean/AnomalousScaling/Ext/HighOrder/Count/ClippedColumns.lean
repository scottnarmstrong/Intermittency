module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Ext.HighOrder.Count.ResidueMoments
import AnomalousScaling.Ext.HighOrder.Count.ClippedMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Clipped columns for *Quenched intermittency*, Step 5f(e) -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling

/-- The contribution of column `i` to the weighted clipped row sum. -/
@[expose] noncomputable def clippedCountColumn (I : Finset ℤ) (w : ℤ → ℝ)
    (a : ℝ) (i : ℤ) (z : ℝ) : ℝ :=
  ∑ r ∈ I.filter (i ≤ ·), w r * min 1 ((3 : ℝ) ^ (-a * ((r : ℝ) - i)) * z)

private noncomputable def clippedMass (I : Finset ℤ) (w : ℤ → ℝ) (a : ℝ) (i : ℤ) : ℝ :=
  ∑ r ∈ I.filter (i ≤ ·), w r * (3 : ℝ) ^ (-a * ((r : ℝ) - i))

private theorem clippedMass_nonneg {I : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ r ∈ I, 0 ≤ w r)
    (a : ℝ) (i : ℤ) : 0 ≤ clippedMass I w a i :=
  Finset.sum_nonneg fun r hr ↦ mul_nonneg (hw r (Finset.mem_filter.mp hr).1)
    (Real.rpow_nonneg (by norm_num) _)

private theorem clippedMass_summable {I : Finset ℤ} {w : ℤ → ℝ}
    (hw : ∀ r ∈ I, w r ∈ Set.Icc 0 1) {a : ℝ} (ha : 0 < a) :
    let G := (1 - (3 : ℝ) ^ (-a))⁻¹
    (∀ i, clippedMass I w a i ≤ G) ∧ Summable (clippedMass I w a) ∧
      (∑' i : ℤ, clippedMass I w a i) ≤ G * ∑ r ∈ I, w r := by
  let ρ := (3 : ℝ) ^ (-a)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ha)
  have hgeo (S : Finset ℤ) (r : ℤ) :
      ∑ i ∈ S.filter (· ≤ r), (3 : ℝ) ^ (-a * ((r : ℝ) - i)) ≤ (1 - ρ)⁻¹ := by
    let T := S.filter (· ≤ r)
    let f (i : ℤ) := (r - i).toNat
    have hex (i : ℤ) (hi : i ∈ T) : (3 : ℝ) ^ (-a * ((r : ℝ) - i)) = ρ ^ f i := by
      have hh := (Finset.mem_filter.mp hi).2
      rw [show ρ = (3 : ℝ) ^ (-a) from rfl, ← Real.rpow_mul_natCast (by norm_num)]
      congr 2
      exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hh)).symm.trans (by rfl)
    rw [Finset.sum_congr rfl hex, ← Finset.sum_image (g := f) (by
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp (show i ∈ T from hi)).2
      have hj' := (Finset.mem_filter.mp (show j ∈ T from hj)).2
      dsimp only [f] at hij
      omega)]
    have h := hasSum_geometric_of_lt_one hρ hρ₁
    exact (h.summable.sum_le_tsum _ (fun n _ ↦ pow_nonneg hρ n)).trans_eq h.tsum_eq
  have hfin (S : Finset ℤ) : (∑ i ∈ S, clippedMass I w a i) ≤ (1 - ρ)⁻¹ * ∑ r ∈ I, w r := by
    have heq : (∑ i ∈ S, clippedMass I w a i) =
        ∑ r ∈ I, w r * ∑ i ∈ S.filter (· ≤ r), (3 : ℝ) ^ (-a * ((r : ℝ) - i)) := by
      simp only [clippedMass, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero]
    rw [heq, Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦ (mul_le_mul_of_nonneg_left (hgeo S r) (hw r hr).1).trans_eq
      (mul_comm ..)
  have hsum : Summable (clippedMass I w a) :=
    summable_of_sum_le (clippedMass_nonneg (fun r hr ↦ (hw r hr).1) a) hfin
  refine ⟨?_, hsum, hsum.tsum_le_of_sum_le hfin⟩
  intro i
  calc
    _ ≤ ∑ r ∈ I.filter (i ≤ ·), (3 : ℝ) ^ (-a * ((r : ℝ) - i)) := by
      exact Finset.sum_le_sum fun r hr ↦ mul_le_of_le_one_left
        (Real.rpow_nonneg (by norm_num) _) (hw r (Finset.mem_filter.mp hr).1).2
    _ ≤ _ := by
      have h := hgeo ((I.filter (i ≤ ·)).image (fun r ↦ -r)) (-i)
      have hset : ((I.filter (i ≤ ·)).image (fun r ↦ -r)).filter (· ≤ -i) =
          (I.filter (i ≤ ·)).image (fun r ↦ -r) := by
        apply Finset.filter_eq_self.mpr
        intro j hj
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        exact neg_le_neg (Finset.mem_filter.mp hr).2
      rw [hset, Finset.sum_image (g := fun r : ℤ ↦ -r) (by intro j _ k _ hjk; exact neg_injective hjk)] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)) h
      push_cast
      congr 2
      ring

private theorem clipped_column_le {I : Finset ℤ} {w : ℤ → ℝ} (hw : ∀ r ∈ I, 0 ≤ w r)
    (a : ℝ) (i : ℤ) {u v z δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z ≤ u + v)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    clippedCountColumn I w a i z ≤ clippedMass I w a i * u +
      clippedMass I w (a * δ) i * v ^ δ := by
  unfold clippedCountColumn clippedMass
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  let k := (3 : ℝ) ^ (-a * ((r : ℝ) - i))
  have hk : 0 ≤ k := Real.rpow_nonneg (by norm_num) _
  have hku : 0 ≤ k * u := mul_nonneg hk hu
  have hkv : 0 ≤ k * v := mul_nonneg hk hv
  have hmin : min 1 (k * v) ≤ (k * v) ^ δ := by
    by_cases h : k * v ≤ 1
    · rw [min_eq_right h]
      exact Real.self_le_rpow_of_le_one hkv h hδ₁
    · exact (min_le_left ..).trans (Real.one_le_rpow (le_of_not_ge h) hδ.le)
  have hh : min 1 (k * z) ≤ k * u + min 1 (k * v) := by
    have h := mul_le_mul_of_nonneg_left hz hk
    rw [mul_add] at h
    rcases le_total (k * v) 1 with hv' | hv'
    · rw [min_eq_right hv']
      exact (min_le_right ..).trans h
    · rw [min_eq_left hv']
      exact (min_le_left ..).trans (le_add_of_nonneg_left hku)
  have he : k ^ δ = (3 : ℝ) ^ (-(a * δ) * ((r : ℝ) - i)) := by
    dsimp only [k]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have h := hh.trans (add_le_add_right hmin _)
  rw [Real.mul_rpow hk hv, he] at h
  exact (mul_le_mul_of_nonneg_left h (hw r (Finset.mem_filter.mp hr).1)).trans_eq (by ring)

private theorem clipped_decay_le {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hγc : γ ≤ c ^ 3 / 6) :
    Real.exp (-c / γ) ≤ γ ^ 2 := by
  have hex := Real.pow_div_factorial_le_exp (c / γ) (by positivity) 3
  norm_num at hex
  have hp : γ ^ 2 * ((c / γ) ^ 3 / 6) = c ^ 3 / (6 * γ) := by
    field_simp
  have h := mul_le_mul_of_nonneg_left hex (sq_nonneg γ)
  rw [hp] at h
  have h₁ : 1 ≤ c ^ 3 / (6 * γ) := (le_div_iff₀ (by positivity)).2 (by linarith only [hγc])
  rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h₁.trans h

/-- The weighted clipped-column exponential moment in *Quenched intermittency*, Step 5f(e). The
moment constant depends on the decay exponent and tail parameters. The smallness threshold for the
shell exponent can also depend on the bound for the charge. -/
theorem pre_count_interval_clipped_moment (a β C₁ c₁ : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 < K → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (γ t σ : ℝ) (j : ℕ) (lo hi : ℤ)
        (I : Finset ℤ) (w : ℤ → ℝ) (Y U V : ℤ → Ω → ℝ),
        0 < γ → γ ≤ γ₀ → 0 ≤ t → t ≤ K * γ ^ (-(3 / 4) : ℝ) → 0 < σ →
        (j = 2 ∨ j = 1 ∧ C * t * σ ≤ 1) →
        lo ≤ hi → I ⊆ Finset.Icc lo hi → (∀ r ∈ I, w r ∈ Set.Icc 0 1) →
        (∀ i, Measurable (Y i)) → (∀ i, Measurable (U i)) → (∀ i, Measurable (V i)) →
        (∀ i ω, 0 ≤ Y i ω) → (∀ i ω, 0 ≤ U i ω) → (∀ i ω, 0 ≤ V i ω) →
        (∀ i ω, Y i ω ≤ U i ω + V i ω) →
        (∀ b : ℤ, iIndepFun (fun (i : ℤ) ↦ Y (i * 3 + b)) μ) →
        (∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp ((U i ω / σ) ^ j)) ∂μ) ≤ 2) →
        (∀ i (z : ℝ), 0 ≤ z → μ {ω | z < V i ω} ≤
          ENNReal.ofReal (C₁ * Real.exp (-((z * Real.exp (c₁ / γ)) ^ β)))) →
        (∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑' i : ℤ, clippedCountColumn I w a i (Y i ω))) ∂μ) ≤
          ENNReal.ofReal (Real.exp (C * ((t * σ + (if j = 2 then (t * σ) ^ 2 else 0)) *
            (∑ r ∈ I, w r) + (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1))) := by
  let δ := min 1 β
  have hδ : 0 < δ := lt_min one_pos hβ
  let G := (1 - (3 : ℝ) ^ (-a))⁻¹
  let H := (1 - (3 : ℝ) ^ (-(a * δ)))⁻¹
  have hG : 0 < G := inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (neg_neg_of_pos ha)))
  have hH : 0 < H := inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (neg_neg_of_pos (mul_pos ha hδ))))
  let B := max 36 (216 * G)
  let R := 6 * (1 + 2 * C₁)
  let C := max 1 (max (6 * G) (max (B * G) (R * H)))
  have hB : 0 ≤ B := (show (0 : ℝ) ≤ 36 by norm_num).trans (le_max_left ..)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 1 ≤ C := le_max_left ..
  have hCG : 6 * G ≤ C := (le_max_left ..).trans (le_max_right 1 _)
  have hCB : B * G ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right 1 _))
  have hCR : R * H ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right 1 _))
  refine ⟨C, hC, fun K hK ↦ ?_⟩
  let γ₀ := min 1 (min ((c₁ * δ) ^ 3 / 6) (12 * K * H)⁻¹)
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  refine ⟨γ₀, hγ₀, ?_⟩
  intro Ω _ μ _ γ t σ j lo hi I w Y U V hγ hγ₀' ht htK hσ hj hlo hI hw hYm hUm hVm hY hU hV hYUV
    hInd hUexp hVtail
  let α := clippedMass I w a
  let v := clippedMass I w (a * δ)
  let rate := t * σ + if j = 2 then (t * σ) ^ 2 else 0
  let D (i : ℤ) := (B * rate) * α i + (R * t * γ ^ 2) * v i
  have hrate : 0 ≤ rate := by dsimp [rate]; split_ifs <;> positivity
  have hw₀ (r : ℤ) (hr : r ∈ I) : 0 ≤ w r := (hw r hr).1
  obtain ⟨hα, hαs, hαsum⟩ := clippedMass_summable hw ha
  obtain ⟨hv, hvs, hvsum⟩ := clippedMass_summable hw (mul_pos ha hδ)
  have hα₀ := clippedMass_nonneg hw₀ a
  have hv₀ := clippedMass_nonneg hw₀ (a * δ)
  have hγ₁ : γ ≤ 1 := hγ₀'.trans (min_le_left ..)
  have hγc : γ ≤ (c₁ * δ) ^ 3 / 6 := hγ₀'.trans
    ((min_le_right ..).trans (min_le_left ..))
  have hγK : γ ≤ (12 * K * H)⁻¹ := hγ₀'.trans
    ((min_le_right ..).trans (min_le_right ..))
  have hdecay := clipped_decay_le (mul_pos hc₁ hδ) hγ hγc
  have hcharge : t * γ ^ 2 ≤ K * γ := by
    calc
      _ ≤ (K * γ ^ (-(3 / 4) : ℝ)) * γ ^ 2 :=
        mul_le_mul_of_nonneg_right htK (sq_nonneg γ)
      _ = K * γ ^ (5 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hγ]
        norm_num
      _ ≤ K * γ ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (by norm_num)) hK.le
      _ = _ := by rw [Real.rpow_one]
  let Z (i : ℤ) (ω : Ω) := clippedCountColumn I w a i (Y i ω)
  have hz (i : ℤ) : Measurable (clippedCountColumn I w a i) := by
    apply Finset.measurable_sum
    intro r _
    exact (measurable_const.min (measurable_id.const_mul _)).const_mul _
  have hZ (i : ℤ) : Measurable (Z i) := (hz i).comp (hYm i)
  have hZ₀ (i : ℤ) (ω : Ω) : 0 ≤ Z i ω :=
    Finset.sum_nonneg fun r hr ↦ mul_nonneg (hw₀ r (Finset.mem_filter.mp hr).1)
      (le_min zero_le_one (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hY i ω)))
  have hZi (b : ℤ) : iIndepFun (fun (i : ℤ) ↦ Z (i * 3 + b)) μ :=
    (hInd b).comp (fun i ↦ clippedCountColumn I w a (i * 3 + b)) (fun _ ↦ hz _)
  have hDm (i : ℤ) : 0 ≤ D i := by
    dsimp only [D]
    exact add_nonneg (mul_nonneg (mul_nonneg hB hrate) (hα₀ i))
      (mul_nonneg (by positivity) (hv₀ i))
  have hDs : Summable D := (hαs.mul_left _).add (hvs.mul_left _)
  have hcol (i : ℤ) : (∫⁻ ω, ENNReal.ofReal (Real.exp (3 * t * Z i ω)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (D i)) := by
    let x := 6 * t * α i * σ
    let q := 6 * t * v i
    have hx : 0 ≤ x := by dsimp [x]; have := hα₀ i; positivity
    have hq : 0 ≤ q := by dsimp [q]; have := hv₀ i; positivity
    have hx₁ (h : C * t * σ ≤ 1) : x ≤ 1 := by
      refine le_trans ?_ h
      calc
        x = (6 * α i) * t * σ := by dsimp [x]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hα i) (by norm_num)).trans hCG) ht) hσ.le
    have hq₁ : q * Real.exp (-(c₁ * δ) / γ) ≤ 1 / 2 := by
      calc
        _ ≤ q * γ ^ 2 := mul_le_mul_of_nonneg_left hdecay hq
        _ = 6 * v i * (t * γ ^ 2) := by dsimp [q]; ring
        _ ≤ 6 * H * (K * γ) := mul_le_mul
          (mul_le_mul_of_nonneg_left (hv i) (by norm_num)) hcharge
          (by positivity) (by positivity)
        _ ≤ 1 / 2 := by
          have h := (le_div_iff₀ (show 0 < 12 * K * H by positivity)).1
            (by simpa only [one_div] using hγK : γ ≤ 1 / (12 * K * H))
          linarith only [show 6 * H * (K * γ) = γ * (12 * K * H) / 2 by ring, h]
    have hbulk := clipped_bulk_moment ((hUm i).div_const σ) hx
      (hj.imp id (fun ⟨h, hg⟩ ↦ ⟨h, hx₁ hg⟩)) (hUexp i)
    have hrare := clipped_rare_moment hβ hδ (min_le_right ..) hC₁ hq hq₁ (hVm i) (hV i) (hVtail i)
    let A (ω : Ω) := ENNReal.ofReal (Real.exp (x * (U i ω / σ)))
    let E (ω : Ω) := ENNReal.ofReal (Real.exp (q * V i ω ^ δ))
    have hAe : AEMeasurable A μ :=
      (((hUm i).div_const σ).const_mul x).exp.ennreal_ofReal.aemeasurable
    have hEe : AEMeasurable E μ :=
      (((hVm i).pow_const δ).const_mul q).exp.ennreal_ofReal.aemeasurable
    have hpoint (ω : Ω) : ENNReal.ofReal (Real.exp (3 * t * Z i ω)) ≤
        A ω ^ (1 / 2 : ℝ) * E ω ^ (1 / 2 : ℝ) := by
      simp only [A, E, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hh := mul_le_mul_of_nonneg_left
        (clipped_column_le hw₀ a i (hU i ω) (hV i ω) (hYUV i ω) hδ (min_le_left ..))
        (show 0 ≤ 3 * t by positivity)
      refine hh.trans_eq ?_
      dsimp only [x, q, α, v]
      field_simp
      ring
    have hlinear : 6 * x ≤ (B * (t * σ)) * α i := by
      calc
        _ = (36 * (t * σ)) * α i := by dsimp [x]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) (hα₀ i)
    have hquad : 6 * x ^ 2 ≤ (B * (t * σ) ^ 2) * α i := by
      have hh : α i ^ 2 ≤ G * α i := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hα i) (hα₀ i)
      calc
        _ = 216 * (t * σ) ^ 2 * α i ^ 2 := by dsimp [x]; ring
        _ ≤ 216 * (t * σ) ^ 2 * (G * α i) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = (216 * G * (t * σ) ^ 2) * α i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (hα₀ i)
    have hbulk' : 6 * (x + if j = 2 then x ^ 2 else 0) ≤ (B * rate) * α i := by
      dsimp only [rate]
      split_ifs <;> linarith only [hlinear, hquad, show
        (B * (t * σ + (t * σ) ^ 2)) * α i =
          (B * (t * σ)) * α i + (B * (t * σ) ^ 2) * α i by ring]
    have hrare' : (1 + 2 * C₁) * q * Real.exp (-(c₁ * δ) / γ) ≤
        (R * t * γ ^ 2) * v i := by
      exact (mul_le_mul_of_nonneg_left hdecay (by positivity)).trans_eq (by dsimp [q, R]; ring)
    calc
      _ ≤ ∫⁻ ω, A ω ^ (1 / 2 : ℝ) * E ω ^ (1 / 2 : ℝ) ∂μ := lintegral_mono hpoint
      _ ≤ (∫⁻ ω, A ω ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ ω, E ω ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_norm_pow_le hAe hEe (by norm_num) (by norm_num) (by norm_num)
      _ ≤ ENNReal.ofReal (Real.exp ((B * rate) * α i)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Real.exp ((R * t * γ ^ 2) * v i)) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (hbulk.trans (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr hbulk'))) (by norm_num))
          (ENNReal.rpow_le_rpow (hrare.trans (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr hrare'))) (by norm_num))
      _ ≤ _ := by
        simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          dsimp only [D] at hDm ⊢
          linarith only [hDm i]))
  refine (count_residue_exp_moment hZ hZ₀ hZi ht hDm hDs hcol).2.trans ?_
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hW : 0 ≤ ∑ r ∈ I, w r := Finset.sum_nonneg hw₀
  have hlen : (∑ r ∈ I, w r) ≤ (hi : ℝ) - lo + 1 := by
    calc
      _ ≤ ∑ r ∈ I, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦ (hw r hr).2
      _ = (I.card : ℝ) := by simp
      _ ≤ ((Finset.Icc lo hi).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hI)
      _ = _ := by
        rw [Int.card_Icc]
        have he : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
          rw [Int.toNat_of_nonneg (by omega)]
        rw [← Int.cast_natCast, he]
        push_cast
        ring
  have hDsum : (∑' i, D i) ≤ C * (rate * ∑ r ∈ I, w r) +
      C * (t * γ ^ 2 * ((hi : ℝ) - lo + 1)) := by
    rw [show (∑' i, D i) = (B * rate) * (∑' i, α i) + (R * t * γ ^ 2) * (∑' i, v i) by
      exact ((hαs.mul_left _).tsum_add (hvs.mul_left _)).trans (by rw [tsum_mul_left, tsum_mul_left])]
    apply add_le_add
    · calc
        _ ≤ (B * rate) * (G * ∑ r ∈ I, w r) :=
          mul_le_mul_of_nonneg_left hαsum (by positivity)
        _ = (B * G) * (rate * ∑ r ∈ I, w r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCB (by positivity)
    · calc
        _ ≤ (R * t * γ ^ 2) * (H * ∑ r ∈ I, w r) :=
          mul_le_mul_of_nonneg_left hvsum (by positivity)
        _ = (R * H) * (t * γ ^ 2 * ∑ r ∈ I, w r) := by ring
        _ ≤ _ := mul_le_mul hCR (mul_le_mul_of_nonneg_left hlen (by positivity))
          (by positivity) (zero_le_one.trans hC)
  have hD₀ : 0 ≤ ∑' i, D i := tsum_nonneg hDm
  have hlast : 0 ≤ C * (γ ^ 10 * ((hi : ℝ) - lo + 1) + 1) :=
    mul_nonneg (zero_le_one.trans hC) (by
      have h := hW.trans hlen
      positivity)
  linarith only [hDsum, hD₀, hlast, show
    C * (rate * (∑ r ∈ I, w r) + (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1) =
      C * (rate * ∑ r ∈ I, w r) + C * (t * γ ^ 2 * ((hi : ℝ) - lo + 1)) +
      C * (γ ^ 10 * ((hi : ℝ) - lo + 1) + 1) by ring]

end AnomalousScaling
