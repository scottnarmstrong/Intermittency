module

public import Homogenization.Sobolev.L2Ambient
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The extended Hölder seminorm on the forcing space
-/

public section

open MeasureTheory Homogenization Filter Topology
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section5.Support (vecNorm_le_sqrt_dim_mul_norm)
open scoped ENNReal NNReal Topology

namespace AZCondensed.Model

variable {d : ℕ} {U : Set (Vec d)}

/-- The Hölder-1/2 seminorm of the almost-everywhere forcing class, with value
∞ if no Hölder representative exists (Section 3.5). -/
@[expose] noncomputable def holderHalfSeminorm (g : HilbertVectorL2 U) : ℝ≥0∞ :=
  ⨅ (C : ℝ≥0) (_ : ∃ v : Vec d → HilbertVec d,
      v =ᵐ[volume.restrict U] g ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ (C : ℝ) * Real.sqrt (vecNorm (x - y))),
    (C : ℝ≥0∞)

private theorem continuous_vecNorm : Continuous (vecNorm : Vec d → ℝ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm

private theorem uniformContinuous_of_halfHolder {A : Set U} {f : A → HilbertVec d} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x y : A, ‖f x - f y‖ ≤ C * Real.sqrt (vecNorm (x.val.val - y.val.val))) :
    UniformContinuous f := by
    refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
    have hc : Continuous (fun t : ℝ ↦ C * Real.sqrt (Real.sqrt d * t)) := by fun_prop
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
    have h := hsmall (x := dist x y) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
    simp only [mul_zero, Real.sqrt_zero, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))] at h
    rw [dist_eq_norm]
    refine (hbound x y).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC).trans_lt h
    change vecNorm (x.val.val - y.val.val) ≤ Real.sqrt d * ‖x.val.val - y.val.val‖
    exact vecNorm_le_sqrt_dim_mul_norm _

private theorem halfHolder_of_dense {A : Set U} (hd : Dense A) {v : U → HilbertVec d}
    (hv : Continuous v) {C : ℝ}
    (hbound : ∀ x ∈ A, ∀ y ∈ A, ‖v x - v y‖ ≤ C * Real.sqrt (vecNorm (x.val - y.val))) :
    ∀ x y, ‖v x - v y‖ ≤ C * Real.sqrt (vecNorm (x.val - y.val)) := by
  intro x y
  obtain ⟨xs, hxs, hxt⟩ := mem_closure_iff_seq_limit.1 (hd x)
  obtain ⟨ys, hys, hyt⟩ := mem_closure_iff_seq_limit.1 (hd y)
  have he : Tendsto (fun n ↦ ‖v (xs n) - v (ys n)‖) atTop (𝓝 ‖v x - v y‖) :=
    (((hv.tendsto x).comp hxt).sub ((hv.tendsto y).comp hyt)).norm
  have hxv := (continuous_subtype_val.tendsto x).comp hxt
  have hyv := (continuous_subtype_val.tendsto y).comp hyt
  have hn : Tendsto (fun n ↦ C * Real.sqrt (vecNorm ((xs n).val - (ys n).val))) atTop
      (𝓝 (C * Real.sqrt (vecNorm (x.val - y.val)))) :=
    ((Real.continuous_sqrt.tendsto _).comp
      ((continuous_vecNorm.tendsto _).comp (hxv.sub hyv))).const_mul C
  exact le_of_tendsto_of_tendsto he hn (Eventually.of_forall fun n ↦
    hbound (xs n) (hxs n) (ys n) (hys n))

private theorem exists_holder_extension (hU : IsOpen U) {g : HilbertVectorL2 U} {C : ℝ}
    (hC : 0 ≤ C) {A : Set U}
    (ha : ∀ᵐ x : U ∂Measure.comap Subtype.val volume, x ∈ A)
    (hbound : ∀ x ∈ A, ∀ y ∈ A, ‖g x.val - g y.val‖ ≤ C * Real.sqrt (vecNorm (x.val - y.val))) :
    ∃ v : Vec d → HilbertVec d, v =ᵐ[volume.restrict U] g ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ C * Real.sqrt (vecNorm (x - y)) := by
  let μ : Measure U := Measure.comap Subtype.val volume
  have : μ.IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap volume hU.isOpenEmbedding_subtypeVal
  have hd : Dense A := Measure.dense_of_ae (μ := μ) ha
  let f (x : A) := g x.val.val
  have huc : UniformContinuous f := uniformContinuous_of_halfHolder hC
    (fun x y ↦ hbound x.val x.property y.val y.property)
  let v := hd.extend f
  have hv : Continuous v := (hd.uniformContinuous_extend huc).continuous
  have heq (x : A) : v x.val = g x.val.val := hd.extend_of_ind huc x
  have hall := halfHolder_of_dense hd hv (C := C) fun x hx y hy ↦ by
    rw [heq ⟨x, hx⟩, heq ⟨y, hy⟩]
    exact hbound x hx y hy
  classical
  let V (x : Vec d) := if hx : x ∈ U then v ⟨x, hx⟩ else 0
  refine ⟨V, (ae_restrict_iff_subtype hU.measurableSet).2 ?_, fun x hx y hy ↦ ?_⟩
  · filter_upwards [ha] with x hx
    simpa only [V, x.property, dite_true] using heq ⟨x, hx⟩
  · simp only [V, hx, hy, dite_true]
    exact hall ⟨x, hx⟩ ⟨y, hy⟩

private theorem exists_holder_of_tendsto (hU : IsOpen U)
    {g : ℕ → HilbertVectorL2 U} {G : HilbertVectorL2 U}
    {C : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hg : Tendsto g atTop (𝓝 G))
    (hC : Tendsto C atTop (𝓝 K))
    (h : ∀ n, ∃ v : Vec d → HilbertVec d, v =ᵐ[volume.restrict U] g n ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ C n * Real.sqrt (vecNorm (x - y))) :
    ∃ v : Vec d → HilbertVec d, v =ᵐ[volume.restrict U] G ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ K * Real.sqrt (vecNorm (x - y)) := by
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  choose v hv hbound using h
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ n, v n x = g n x :=
    ae_all_iff.2 hv
  let A : Set U := {x | (∀ n, v n x.val = g n x.val) ∧
    Tendsto (fun n ↦ g (s n) x.val) atTop (𝓝 (G x.val))}
  have hA : ∀ᵐ x : U ∂Measure.comap Subtype.val volume, x ∈ A :=
    (ae_restrict_iff_subtype hU.measurableSet).1 (hall.and hlim)
  refine exists_holder_extension hU hK hA fun x hx y hy ↦ ?_
  have hxy := (hx.2.sub hy.2).norm
  refine le_of_tendsto_of_tendsto hxy ((hC.comp hs.tendsto_atTop).mul_const _) ?_
  exact Eventually.of_forall fun n ↦ by
    change ‖g (s n) x.val - g (s n) y.val‖ ≤ C (s n) * Real.sqrt (vecNorm (x.val - y.val))
    rw [← hx.1 (s n), ← hy.1 (s n)]
    exact hbound (s n) x.val x.property y.val y.property

/-- Finite sublevels of the extended seminorm are exactly the classes having a representative
with the specified Hölder bound. -/
theorem holderHalfSeminorm_le_iff (hU : IsOpen U) (g : HilbertVectorL2 U) (C : ℝ≥0) :
    holderHalfSeminorm g ≤ C ↔ ∃ v : Vec d → HilbertVec d,
      v =ᵐ[volume.restrict U] g ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ (C : ℝ) * Real.sqrt (vecNorm (x - y)) := by
  refine ⟨fun hle ↦ ?_, fun h ↦ iInf₂_le C h⟩
  let c (n : ℕ) : ℝ≥0 := C + 1 / ((n : ℝ≥0) + 1)
  have hc : ∀ n, (C : ℝ≥0∞) < c n := fun n ↦ by
    dsimp [c]
    exact_mod_cast lt_add_of_pos_right C (show (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) by positivity)
  have hct : Tendsto (fun n ↦ ((c n : ℝ≥0) : ℝ)) atTop (𝓝 (C : ℝ)) := by
    simpa only [c, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, add_zero]
      using tendsto_const_nhds (x := (C : ℝ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine exists_holder_of_tendsto hU C.coe_nonneg tendsto_const_nhds hct fun n ↦ ?_
  have hlt : holderHalfSeminorm g < (c n : ℝ≥0∞) := hle.trans_lt (hc n)
  simp only [holderHalfSeminorm, iInf_lt_iff] at hlt
  obtain ⟨a, ⟨v, hva, hv⟩, ha⟩ := hlt
  exact ⟨v, hva, fun x hx y hy ↦ (hv x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha.le) (Real.sqrt_nonneg _))⟩

/-- The forcing seminorm has closed finite sublevels for the strong L² topology. -/
theorem isClosed_holderHalfSeminorm_le (hU : IsOpen U) (C : ℝ≥0) :
    IsClosed {g : HilbertVectorL2 U | holderHalfSeminorm g ≤ C} := by
  refine IsSeqClosed.isClosed fun g G hg hlim ↦ ?_
  exact (holderHalfSeminorm_le_iff hU G C).2
    (exists_holder_of_tendsto hU C.coe_nonneg hlim tendsto_const_nhds
      fun n ↦ (holderHalfSeminorm_le_iff hU (g n) C).1 (hg n))

/-- The extended seminorm is Borel measurable on the forcing space. -/
theorem measurable_holderHalfSeminorm (hU : IsOpen U) :
    Measurable (holderHalfSeminorm (U := U)) := by
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha : a = ∞
  · simp [ha]
  · lift a to ℝ≥0 using ha
    exact (isClosed_holderHalfSeminorm_le hU a).measurableSet

/-- Finite Hölder seminorm on a bounded open set implies bounded forcing. -/
theorem memLp_top_of_holderHalfSeminorm_lt_top (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hne : U.Nonempty) {g : HilbertVectorL2 U}
    (hg : holderHalfSeminorm g < ∞) : MemLp g ⊤ (volume.restrict U) := by
  let C := (holderHalfSeminorm g).toNNReal
  have hc : holderHalfSeminorm g = (C : ℝ≥0∞) := (ENNReal.coe_toNNReal hg.ne).symm
  obtain ⟨v, hv, hhold⟩ := (holderHalfSeminorm_le_iff hU g C).1 hc.le
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨D, hD⟩ := hb.exists_norm_le
  refine memLp_top_of_bound (Lp.aestronglyMeasurable g)
    (‖v x₀‖ + (C : ℝ) * Real.sqrt (Real.sqrt d * (D + D))) ?_
  filter_upwards [hv, ae_restrict_mem hU.measurableSet] with x hx hxU
  rw [← hx]
  calc
    ‖v x‖ ≤ ‖v x₀‖ + ‖v x - v x₀‖ := by
      simpa only [sub_add_cancel, add_comm ‖v x - v x₀‖ ‖v x₀‖] using norm_add_le (v x - v x₀) (v x₀)
    _ ≤ _ := add_le_add le_rfl ((hhold x hxU x₀ hx₀).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((vecNorm_le_sqrt_dim_mul_norm _).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hD x hxU)
          (hD x₀ hx₀))) (Real.sqrt_nonneg _)))) C.coe_nonneg))

/-- A nonnegative multiple of a finite-seminorm forcing has at most the scaled seminorm. -/
theorem holderHalfSeminorm_smul_le (hU : IsOpen U) {g : HilbertVectorL2 U}
    (hg : holderHalfSeminorm g < ∞) {c : ℝ} (hc : 0 ≤ c) :
    holderHalfSeminorm (c • g) ≤ ENNReal.ofReal c * holderHalfSeminorm g := by
  let C := (holderHalfSeminorm g).toNNReal
  have hC : holderHalfSeminorm g = (C : ℝ≥0∞) := (ENNReal.coe_toNNReal hg.ne).symm
  obtain ⟨v, hv, hb⟩ := (holderHalfSeminorm_le_iff hU g C).1 hC.le
  rw [hC, ← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r := c)),
    ← ENNReal.coe_mul]
  refine (holderHalfSeminorm_le_iff hU _ _).2 ⟨c • v, ?_, ?_⟩
  · filter_upwards [hv, Lp.coeFn_smul c g] with x hx hy
    rw [Pi.smul_apply, hy, hx]
    rfl
  · intro x hx y hy
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
      NNReal.coe_mul, mul_assoc]
    rw [show ((ENNReal.ofReal c).toNNReal : ℝ) = c from ENNReal.toReal_ofReal hc]
    exact mul_le_mul_of_nonneg_left (hb x hx y hy) hc

end AZCondensed.Model
