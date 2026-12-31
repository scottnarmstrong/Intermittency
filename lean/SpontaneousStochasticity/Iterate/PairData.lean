module

public import SpontaneousStochasticity.Pairing.HolderBounds
public import SpontaneousStochasticity.Iterate.HalfOrder
public import Homogenization.Book.Ch03.Definitions
public import Homogenization.Besov.Basic
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Homogenization.Sobolev.Foundations.PoincareLpIntegral

/-! # Bounds for the potential oscillation and half-order load -/

public section

namespace SpontaneousStochasticity.Iterate

open Homogenization Homogenization.Book.Ch03 MeasureTheory Set
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

/-- Identify the origin cube with the paper's open cube at the same scale. -/
theorem rate_originCube_open {d : ℕ} (m : ℤ) :
    openCube (0 : Vec d) ((3 : ℝ) ^ m) = openCubeSet (originCube d m) := by
  rw [← openCubeAtScale_zero_eq_openCubeSet_originCube, openCubeAtScale_eq_pi_Ioo,
    show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from Real.rpow_intCast 3 m]
  rfl

private theorem rate_rpow_unit_le {x alpha : ℝ} (hx : 0 ≤ x) (hα₀ : 0 ≤ alpha)
    (hα₁ : alpha ≤ 1) {D : ℝ} (hD : 1 ≤ D) (hxD : x ≤ D) : x ^ alpha ≤ D :=
  (Real.rpow_le_rpow hx hxD hα₀).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD hα₁)

private theorem rate_holderData {d : ℕ} [NeZero d] (r : ℤ) {β ν S : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) (hS : 0 < S)
    {k : Pairing.PairingSkewField (openCubeSet (originCube d (r + 1)))}
    {u : H1Function (openCubeSet (originCube d (r + 1)))} {F : Vec d → Vec d}
    (h : Pairing.IsLocalPairingSolution r β ν S k u F) :
    let U := openCubeSet (originCube d (r + 1))
    let R : ℝ := (3 : ℝ) ^ (r + 1)
    let D : ℝ := 3 * d
    (∀ x ∈ U, ∀ y ∈ U, ‖u.toFun x - u.toFun y‖ ≤ D * R) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (F x - F y)‖ ≤
      S * D * R ^ (-(3 / 4 : ℝ)) * euclideanDist x y ^ (3 / 4 : ℝ)) := by
  intro U R D
  let A : ℝ := (3 : ℝ) ^ r
  let α : ℝ := 1 - β
  have hA : 0 < A := zpow_pos (by norm_num) _
  have hR : 0 < R := zpow_pos (by norm_num) _
  have hRA : R = 3 * A := by dsimp only [R, A]; rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hd]
  have hα₀ : 0 ≤ α := by dsimp only [α]; linarith only [hβ]
  have hα₁ : α ≤ 1 := sub_le_self _ hβ₀
  have hα₂ : 0 ≤ α - 3 / 4 := by dsimp only [α]; linarith only [hβ]
  obtain ⟨hu, hF⟩ := Pairing.localPairingSolution_holderBounds (by linarith only [hβ]) hS h
  have hdist (x y : Vec d) (hx : x ∈ U) (hy : y ∈ U) : euclideanDist x y ≤ (d : ℝ) * R := by
    have he : euclideanDist x y ≤ (d : ℝ) * ‖x - y‖ := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      exact HilbertVec.norm_ofVec_le_mul_norm _
    have hs : dist x y ≤ R := by
      rw [show U = openCube (0 : Vec d) R from (rate_originCube_open (r + 1)).symm,
        Classical.openCube_eq_supBall 0 hR] at hx hy
      have hxy := dist_triangle x 0 y
      rw [dist_comm (0 : Vec d) y] at hxy
      linarith only [hxy, Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
    exact he.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hs) (by positivity))
  have hratio (x y : Vec d) (hx : x ∈ U) (hy : y ∈ U) : euclideanDist x y / A ≤ D := by
    apply (div_le_iff₀ hA).mpr
    calc
      _ ≤ (d : ℝ) * R := hdist x y hx hy
      _ = D * A := by rw [hRA]; dsimp only [D]; ring
  have hrpow (x y : Vec d) : (euclideanDist x y / A) ^ α =
      (A ^ α)⁻¹ * euclideanDist x y ^ α := by
    rw [Real.div_rpow (euclideanDist_nonneg _ _) hA.le, div_eq_inv_mul]
  have hpot : ((3 : ℝ) ^ (-β * (r : ℝ)))⁻¹ = A * (A ^ α)⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    dsimp only [A]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    dsimp only [α]
    ring
  have hload : (S⁻¹ * (3 : ℝ) ^ ((1 - β) * (r : ℝ)))⁻¹ = S * (A ^ α)⁻¹ := by
    dsimp only [A, α]
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (↑r : ℝ),
      mul_inv, inv_inv]
  constructor
  · intro x hx y hy
    calc
      _ ≤ _ := hu x (subset_closure hx) y (subset_closure hy)
      _ = A * (euclideanDist x y / A) ^ α := by rw [hpot, hrpow, mul_assoc]
      _ ≤ A * D := mul_le_mul_of_nonneg_left
        (rate_rpow_unit_le (div_nonneg (euclideanDist_nonneg _ _) hA.le) hα₀ hα₁ hD
          (hratio x y hx hy)) hA.le
      _ ≤ D * R := by rw [hRA]; nlinarith only [hD, hA]
  · intro x hx y hy
    let δ := euclideanDist x y
    have hδ : 0 ≤ δ := euclideanDist_nonneg _ _
    by_cases hz : x = y
    · subst y
      simp only [sub_self]
      simp
    have hδ' : 0 < δ := lt_of_le_of_ne hδ (Ne.symm (mt euclideanDist_eq_zero_iff.mp hz))
    have hD' : (δ / R) ^ (α - 3 / 4) ≤ d :=
      rate_rpow_unit_le (div_nonneg hδ hR.le) hα₂ (by linarith only [hα₁]) hd
        ((div_le_iff₀ hR).mpr (hdist x y hx hy))
    have h3 : (3 : ℝ) ^ α ≤ 3 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁
    have hmul : (δ / A) ^ α ≤ D * (R ^ (-(3 / 4 : ℝ)) * δ ^ (3 / 4 : ℝ)) := by
      have he : δ / A = 3 * (δ / R) := by rw [hRA]; field_simp
      have hsplit : (δ / R) ^ α = (δ / R) ^ (α - 3 / 4) *
          (R ^ (-(3 / 4 : ℝ)) * δ ^ (3 / 4 : ℝ)) := by
        calc
          _ = (δ / R) ^ ((α - 3 / 4) + 3 / 4) := by rw [sub_add_cancel]
          _ = _ := by
            rw [Real.rpow_add (div_pos hδ' hR),
              show (δ / R) ^ (3 / 4 : ℝ) = R ^ (-(3 / 4 : ℝ)) * δ ^ (3 / 4 : ℝ) by
                rw [Real.div_rpow hδ hR.le, div_eq_inv_mul, Real.rpow_neg hR.le]]
      rw [he, Real.mul_rpow (by norm_num) (div_nonneg hδ hR.le), hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h3 hD' (Real.rpow_nonneg (div_nonneg hδ hR.le) _) (by norm_num))
        (by positivity)
    change ‖HilbertVec.ofVec (F x) - HilbertVec.ofVec (F y)‖ ≤ S * D * _ * _
    calc
      _ ≤ _ := hF x (subset_closure hx) y (subset_closure hy)
      _ = S * (δ / A) ^ α := by rw [hload, hrpow, mul_assoc]
      _ ≤ S * (D * (R ^ (-(3 / 4 : ℝ)) * δ ^ (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmul hS.le
      _ = _ := by ring

private theorem rate_average_le_const {d : ℕ} {U : Set (Vec d)} (hU : MeasurableSet U)
    (hvol : 0 < (volume U).toReal) {f : Vec d → ℝ} (hf : IntegrableOn f U)
    {B : ℝ} (hB : ∀ x ∈ U, f x ≤ B) :
    volumeAverage U f ≤ B := by
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ]; exact ENNReal.toReal_pos_iff.mp hvol |>.2.lt_top⟩
  have hc : IntegrableOn (fun _ : Vec d => B) U := integrable_const B
  have hm := setIntegral_mono_on hf hc hU hB
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hm
  unfold volumeAverage
  rw [inv_mul_le_iff₀ hvol]
  exact hm

/-- Pair admissibility supplies the two scale-normalized data bounds for
Caccioppoli, with a single constant depending on dimension. -/
theorem rate_pairData {d : ℕ} [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (r : ℤ) {β ν S : ℝ}, 0 ≤ β → β ≤ 1 / 4 → 0 < S →
      let Q := originCube d (r + 1)
      ∀ {k : Pairing.PairingSkewField (openCubeSet Q)}
        {u : H1Function (openCubeSet Q)} {F : Vec d → Vec d},
        Pairing.IsLocalPairingSolution r β ν S k u F →
        MemLp (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) ∧
        MemCubeEuclideanWsp Q ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two F ∧
        Real.rpow 3 (-2 * ((r + 1 : ℤ) : ℝ)) * normalizedL2SqOnSet (openCubeSet Q)
          (fun x => u.toFun x - integralAverage (openCubeSet Q) u.toFun) ≤ B ^ 2 ∧
        cubeBesovScaleWeight (-(1 / 2)) Q *
            (cubeEuclideanWspESeminorm Q ⟨1 / 2, by norm_num⟩ FiniteLpExponent.two F).toReal ≤
          S * B := by
  let D : ℝ := 3 * d
  let J := Real.sqrt (radialKernelConst d ((d : ℝ) - 1 / 2))
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hD : 0 < D := by dsimp only [D]; positivity
  let B := D * (1 + J)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hB : 0 < B := mul_pos hD (by positivity)
  have hDB : D ≤ B := by dsimp only [B]; nlinarith only [mul_nonneg hD.le hJ]
  have hDJB : D * J ≤ B := by dsimp only [B]; nlinarith only [hD]
  refine ⟨B, hB, ?_⟩
  intro r β ν S hβ₀ hβ hS Q k u F hu
  let U := openCubeSet Q
  let R : ℝ := (3 : ℝ) ^ (r + 1)
  have hR : 0 < R := zpow_pos (by norm_num) _
  have hU : MeasurableSet U := (isOpen_openCubeSet Q).measurableSet
  have heU : openCube (0 : Vec d) R = U := rate_originCube_open (r + 1)
  have hc : IsCompact (closure U) := by
    rw [← heU, Classical.closure_openCube_eq_supClosedBall 0 hR]
    exact isCompact_closedBall _ _
  have hvol : 0 < (volume U).toReal := by
    rw [← heU, Classical.volume_openCube_side 0 hR, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hfin : volume U ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hvol).2.ne
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    ⟨by rw [volumeMeasureOn, Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hnf : ContinuousOn (fun x => HilbertVec.ofVec (F x)) (closure U) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp_continuousOn hu.2.1
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hnf
  have hMem : MemLp (fun x => HilbertVec.ofVec (F x)) 2 (normalizedCubeMeasure Q) := by
    rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q]
    apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
    have hm : MemLp (fun x => HilbertVec.ofVec (F x)) ⊤ (volumeMeasureOn U) :=
      memLp_top_of_bound ((hnf.mono subset_closure).aestronglyMeasurable hU) M (by
        filter_upwards [ae_restrict_mem hU] with x hx
        exact hM x (subset_closure hx))
    exact hm.mono_exponent le_top
  obtain ⟨hpot, hld⟩ := rate_holderData r hβ₀ hβ hS hu
  have hosc (x : Vec d) (hx : x ∈ U) : ‖u.toFun x - integralAverage U u.toFun‖ ≤ D * R := by
    have hi := hu.1.integrableOn_of_subset_isCompact hc hU subset_closure hfin
    have hn : IntegrableOn (fun y => ‖u.toFun x - u.toFun y‖) U :=
      (continuousOn_const.sub hu.1).norm.integrableOn_of_subset_isCompact hc hU subset_closure hfin
    exact (norm_sub_integralAverage_le_volumeAverage_integral_norm_sub hi x hvol).trans
      (rate_average_le_const hU hvol hn (hpot x hx))
  have hsq : normalizedL2SqOnSet U (fun x => u.toFun x - integralAverage U u.toFun) ≤
      (D * R) ^ 2 := by
    apply rate_average_le_const hU hvol
    · have hcont : ContinuousOn (fun x => (u.toFun x - integralAverage U u.toFun) ^ 2)
          (closure U) := (hu.1.sub continuousOn_const).pow 2
      exact hcont.integrableOn_of_subset_isCompact hc hU subset_closure hfin
    · intro x hx
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hosc x hx) 2
  obtain ⟨hF, hFbound⟩ := rate_halfOrder_load hd (r + 1) F
    (show 0 ≤ S * D * R ^ (-(3 / 4 : ℝ)) by positivity) (hu.2.1.mono subset_closure) hld
  refine ⟨hMem, hF, ?_, ?_⟩
  · have hr : Real.rpow 3 (-2 * ((r + 1 : ℤ) : ℝ)) = (R ^ 2)⁻¹ := by
      dsimp only [R]
      rw [← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      push_cast
      ring
    rw [hr]
    calc
      _ ≤ (R ^ 2)⁻¹ * (D * R) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = D ^ 2 := by field_simp
      _ ≤ _ := pow_le_pow_left₀ hD.le hDB 2
  · have hF' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFbound
    have hpow : (3 : ℝ) ^ (((r + 1 : ℤ) : ℝ) / 4) = R ^ (1 / 4 : ℝ) := by
      dsimp only [R]
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, one_div]
    rw [hpow, ENNReal.toReal_ofReal (by positivity)] at hF'
    unfold cubeBesovScaleWeight
    rw [neg_neg]
    change R ^ (1 / 2 : ℝ) * _ ≤ _
    calc
      _ ≤ R ^ (1 / 2 : ℝ) * (S * D * R ^ (-(3 / 4 : ℝ)) * J * R ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hF' (by positivity)
      _ = S * (D * J) := by
        calc
          _ = S * (D * J) * (R ^ (1 / 2 : ℝ) * R ^ (-(3 / 4 : ℝ)) * R ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hR, ← Real.rpow_add hR]
            norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hDJB hS.le

end SpontaneousStochasticity.Iterate
