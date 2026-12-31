module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Existence.Cells
import IntermittentField.Exponents.Existence.Holder
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Ext.Scale.FaceZero
import QuenchedIntermittency.Ext.UpdB.Extended.Exponent

/-!
# The dependence of the exponent on the order

`sections/12-order.tex:67-115`. At every depth `p ↦ log₃ 𝒮⁰_p(N) / N` is convex, its quotient by `p` is
nondecreasing, and by the face bound it grows at most like `p` up to an error of rate `0`. The limit in `N` is
therefore convex and Lipschitz continuous on a closed interval of orders.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒮⁰_q(N) ≤ (C 3 ^ N) ^ (q - p) 𝒮⁰_p(N)` for `p ≤ q`, by the face bound. -/
theorem order_inviscid_le_face (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p q : ℝ, 0 < p → p ≤ q → ∀ (N : ℤ) (hN : 2 ≤ N),
        inviscidStructureFn M e' q N hN ≤
          ENNReal.ofReal ((C * (3 : ℝ) ^ N) ^ (q - p)) * inviscidStructureFn M e' p N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, γA, hγA, H⟩ := scale_face_zero_le d hd cstar hcstar
  refine ⟨C, hC, γA, hγA, fun γ hγ hle M hM hrot e' he p q hp hpq N hN ↦ ?_⟩
  have hfin : (cellIndex d (-N) (-2)).Finite := finite_cellIndex d (-N) (-2)
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cellIndex d (-N) (-2),
      MatrixChaos.frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ≤ C * (3 : ℝ) ^ N := by
    refine (ae_ball_iff hfin.countable).2 fun y hy ↦ ?_
    filter_upwards [H γ hγ hle M hM hrot (n := -N) (m := 0) (by omega) (by simpa using hy)] with ω hω
    simpa using hω.2
  unfold inviscidStructureFn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (quenched_cellAvg_mono hfin fun y ↦ ?_)
  have h₀ := vecNorm_nonneg
    (matVecMul (matTranspose (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e')
  have h₁ := (exconv_vecNorm_transpose_le_frobNorm _ he).trans (hω y y.2)
  rcases h₀.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans_le hpq).ne', mul_zero]
  · calc _ = _ ^ (q - p) * _ ^ p := by rw [← Real.rpow_add h, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h₀ h₁ (sub_nonneg.2 hpq))
        (Real.rpow_nonneg h₀ _)

/-- Hölder's and Lyapunov's inequalities for `log₃ 𝒮⁰_p(N)` at one depth. -/
theorem order_logb_convex_mono (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (e' : Vec d) (P : ℝ),
      ∀ (N : ℤ) (hN : 2 ≤ N), (∀ p ∈ Set.Icc 2 P, 0 < inviscidStructureFn M e' p N hN ∧
        inviscidStructureFn M e' p N hN < ⊤) →
      ConvexOn ℝ (Set.Icc 2 P) (fun p ↦ Real.logb 3 (inviscidStructureFn M e' p N hN).toReal) ∧
      MonotoneOn (fun p ↦ Real.logb 3 (inviscidStructureFn M e' p N hN).toReal / p)
        (Set.Icc 2 P) := by
  obtain ⟨γA, hγA, H⟩ := exexist_cells d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' P N hN hfin ↦ ?_⟩
  obtain ⟨ι, _, _, g, hg₀, hgm, hS⟩ := H γ hγ hle M hM hrot e' N hN
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨⟨convex_Icc 2 P, fun p hp q hq a b ha hb hab ↦ ?_⟩, fun p hp q hq hpq ↦ ?_⟩
  · obtain rfl : b = 1 - a := by linarith only [hab]
    have hr := convex_Icc 2 P hp hq ha hb hab
    simp only [smul_eq_mul] at hr ⊢
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rcases hb.eq_or_lt with h | hb
    · obtain rfl : a = 1 := by linarith only [h]
      simp
    have h := exexistMom_convex (μ := M.P.toMeasure) g hg₀ hgm (two_pos.trans_le hp.1)
      (two_pos.trans_le hq.1) ha (by linarith only [hb])
    rw [← hS, ← hS, ← hS] at h
    have := div_le_div_of_nonneg_right (exexist_log_convex ha (by linarith only [hb]) (hfin p hp)
      (hfin q hq) (hfin _ hr) h) hlog.le
    simpa only [Real.logb, add_div, mul_div_assoc] using this
  · have hp₀ : 0 < p := two_pos.trans_le hp.1
    have hq₀ : 0 < q := two_pos.trans_le hq.1
    have h := exexistMom_mono (μ := M.P.toMeasure) g hg₀ hgm hp₀ hpq
    rw [← hS, ← hS] at h
    have := div_le_div_of_nonneg_right (exexist_log_mono (div_pos hp₀ hq₀) (hfin q hq) (hfin p hp) h)
      (mul_pos hlog hp₀).le
    simp only [Real.logb, div_div]
    refine this.trans (le_of_eq ?_)
    field_simp

/-- The limit in the depth of `log₃ 𝒮⁰_p(N) / N` is convex in `p`, its quotient by `p` is
nondecreasing, and it is continuous on the closed interval of orders. -/
theorem order_exponent_regular (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (P : ℝ) (ξ : ℝ → ℝ),
      (∀ p ∈ Set.Icc 2 P, 0 ≤ ξ p) →
      (∀ p ∈ Set.Icc 2 P, ∀ (N : ℤ) (hN : 2 ≤ N), 0 < inviscidStructureFn M e' p N hN ∧
        inviscidStructureFn M e' p N hN < ⊤) →
      (∀ p ∈ Set.Icc 2 P, Tendsto (fun k : ℕ ↦
        Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop
        (𝓝 (ξ p))) →
      ConvexOn ℝ (Set.Icc 2 P) ξ ∧ MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 P) ∧
        ContinuousOn ξ (Set.Icc 2 P) := by
  obtain ⟨γ₁, hγ₁, H⟩ := order_logb_convex_mono d hd cstar hcstar
  obtain ⟨C, hC, γ₂, hγ₂, HF⟩ := order_inviscid_le_face d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot e' he P ξ hξ hfin hlim ↦ ?_⟩
  have H (k : ℕ) := H γ hγ (hle.trans (min_le_left ..)) M hM hrot e' P (k + 2) (by omega)
    fun p hp ↦ hfin p hp _ _
  have hk (k : ℕ) : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hmono : MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 P) := fun p hp q hq hpq ↦ by
    refine le_of_tendsto_of_tendsto' ((hlim p hp).div_const p) ((hlim q hq).div_const q) fun k ↦ ?_
    rw [div_right_comm, div_right_comm _ _ q]
    exact div_le_div_of_nonneg_right ((H k).2 hp hq hpq) (hk k).le
  refine ⟨⟨convex_Icc 2 P, fun p hp q hq a b ha hb hab ↦ ?_⟩, hmono, ?_⟩
  · refine le_of_tendsto_of_tendsto' (hlim _ (convex_Icc 2 P hp hq ha hb hab))
      (((hlim p hp).const_smul a).add ((hlim q hq).const_smul b)) fun k ↦ ?_
    have := div_le_div_of_nonneg_right ((H k).1.2 hp hq ha hb hab) (hk k).le
    simpa only [smul_eq_mul, add_div, mul_div_assoc] using this
  · have hle₁ {p q : ℝ} (hp : p ∈ Set.Icc 2 P) (hq : q ∈ Set.Icc 2 P) (hpq : p ≤ q) :
        ξ p ≤ ξ q ∧ ξ q ≤ ξ p + (q - p) := by
      have hp₀ : 0 < p := two_pos.trans_le hp.1
      constructor
      · have h := hmono hp hq hpq
        simp only at h
        rw [div_le_div_iff₀ hp₀ (hp₀.trans_le hpq)] at h
        exact le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left hpq (hξ q hq))) (hp₀.trans_le hpq)
      · have hpos {r : ℝ} (hr : r ∈ Set.Icc 2 P) (k : ℕ) :
            0 < (inviscidStructureFn M e' r (k + 2) (by omega)).toReal :=
          ENNReal.toReal_pos (hfin r hr _ _).1.ne' (hfin r hr _ _).2.ne
        have hexp := (order_tendsto_logb_exp (q - p)).add (hlim p hp)
        rw [add_comm (ξ p)]
        refine order_rate_le_of_mul (b := fun _ ↦ C ^ (q - p))
          (v := fun k ↦ (3 : ℝ) ^ ((q - p) * ((k : ℝ) + 2)) *
            (inviscidStructureFn M e' p (k + 2) (by omega)).toReal) (hpos hq)
          (fun k ↦ mul_pos (by positivity) (hpos hp k)) (fun _ ↦ by positivity)
          (Eventually.of_forall fun k ↦ ?_) (hlim q hq) (hexp.congr fun k ↦ ?_)
          (order_tendsto_logb_const _)
        · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin p hp _ _).2.ne)
            (HF γ hγ (hle.trans (min_le_right ..)) M hM hrot e' he p q hp₀ hpq (k + 2) (by omega))
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
            Real.mul_rpow hC.le (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
            mul_assoc, mul_comm _ (q - p)] at h
          simpa using h
        · rw [← add_div, ← Real.logb_mul (by positivity) (hpos hp k).ne']
    have hlip : LipschitzOnWith 1 ξ (Set.Icc 2 P) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total p q with h | h
      · obtain ⟨h₁, h₂⟩ := hle₁ hp hq h
        rw [abs_sub_comm, abs_sub_comm p, abs_of_nonneg (sub_nonneg.2 h₁), abs_of_nonneg (sub_nonneg.2 h)]
        linarith only [h₂]
      · obtain ⟨h₁, h₂⟩ := hle₁ hq hp h
        rw [abs_of_nonneg (sub_nonneg.2 h₁), abs_of_nonneg (sub_nonneg.2 h)]
        linarith only [h₂]
    exact hlip.continuousOn

end QuenchedIntermittency
