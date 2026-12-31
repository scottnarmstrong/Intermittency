module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Limit.Dict
import LagrangianIntermittency.Floor.Exponents.Max

/-!
# The growth of the structure function at all orders

`sections/12-order.tex:71-79` (`e.ord1.apriori`): for every `b < 1` larger than `Creg √γ` and
`Creg (log 3) γ p / 2`, the structure function of order `p` is at most `K 3 ^ (b p (m - n))`, for
every viscosity, and the same holds at `ν = 0`. The proof is the maximal bound of *Lagrangian
intermittency* for the cell gradients, whose random scale has an exponential moment of order
`p b (log 3) / 2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- If every column of `B` has norm at most `D`, then `|B|_F ≤ √d D`. -/
theorem order_frobenius_le_of_columns (B : Mat d) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a : Fin d, vecNorm (matVecMul B (Pi.single a 1)) ≤ D) :
    matrixFrobeniusNorm B ≤ Real.sqrt d * D := by
  have hcol (a : Fin d) : ∑ i, B i a ^ 2 ≤ D ^ 2 := by
    have h₁ : vecNorm (matVecMul B (Pi.single a 1)) ^ 2 = ∑ i, B i a ^ 2 := by
      simp [vecNorm, EuclideanSpace.norm_sq_eq, matVecMul, Pi.single_apply]
    rw [← h₁]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) (h a) 2
  have hsum : matrixFrobeniusNormSq B ≤ d * D ^ 2 := by
    unfold matrixFrobeniusNormSq
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ ↦ hcol a).trans_eq ?_
    simp
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hD]

/-- An exponential moment of an `ℕ`-valued variable with an exponential tail. -/
theorem order_lintegral_exp_nat_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℕ}
    (hZ : Measurable Z) {A a θ : ℝ} (hA : 0 ≤ A) (haθ : θ < a)
    (htail : ∀ N : ℕ, μ {ω | N ≤ Z ω} ≤ ENNReal.ofReal (A * Real.exp (-(a * N)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Z ω)) ∂μ ≤
      ENNReal.ofReal (A * (1 - Real.exp (θ - a))⁻¹) := by
  have hr₀ : 0 < Real.exp (θ - a) := Real.exp_pos _
  have hr : Real.exp (θ - a) < 1 := Real.exp_lt_one_iff.2 (by linarith only [haθ])
  have hset (N : ℕ) : MeasurableSet {ω | N ≤ Z ω} := measurableSet_le measurable_const hZ
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (θ * Z ω)) ≤
      ∑' N : ℕ, {ω | N ≤ Z ω}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (θ * N))) ω := by
    refine le_trans ?_ (ENNReal.le_tsum (Z ω))
    rw [Set.indicator_of_mem (show ω ∈ {ω' | Z ω ≤ Z ω'} from le_refl (Z ω))]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun N ↦ (measurable_const.indicator (hset N)).aemeasurable]
  have hterm (N : ℕ) : ∫⁻ ω, {ω | N ≤ Z ω}.indicator
      (fun _ ↦ ENNReal.ofReal (Real.exp (θ * N))) ω ∂μ ≤
        ENNReal.ofReal (A * Real.exp (θ - a) ^ N) := by
    rw [lintegral_indicator_const (hset N)]
    refine (mul_le_mul' le_rfl (htail N)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 3
    ring
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity)
    ((summable_geometric_of_lt_one hr₀.le hr).mul_left A), tsum_mul_left,
    tsum_geometric_of_lt_one hr₀.le hr]

/-- **(e.ord1.apriori), upper bound.** The constant `Creg` depends on `d` and `cstar`; the constant
`K` depends also on `γ`, `p` and `b`, and it is common to all laws, viscosities and scales. -/
theorem order_structureFn_growth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ p : ℝ, 2 ≤ p → ∀ b : ℝ, max (Creg * Real.sqrt γ) (Creg * Real.log 3 * γ * p / 2) < b →
      b < 1 → ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 →
        (∀ (m n : ℤ) (hl : n + 2 ≤ m),
          structureFn M e' p m n hl ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (b * p * ((m : ℝ) - n)))) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (b * p * (N : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, γS, hCreg, hγS, -, -, H⟩ := lifloor_holder d cstar hcstar.1
  obtain ⟨γL, hγL, HL⟩ := scale_limit d hd cstar hcstar
  refine ⟨Creg, hCreg, min γS γL, lt_min hγS hγL, fun γ hγ hle p hp b hb hb₁ ↦ ?_⟩
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hCreg
  have hp₀ : 0 < p := by linarith only [hp]
  have hb₂ := (le_max_left ..).trans_lt hb
  have hb₃ := (le_max_right ..).trans_lt hb
  have hb₀ : 0 < b := (by positivity : (0 : ℝ) ≤ Creg * Real.sqrt γ).trans_lt hb₂
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let a : ℝ := b ^ 2 / (Creg * γ)
  let θ : ℝ := p * b * Real.log 3 / 2
  let A : ℝ := Creg * Real.exp (b ^ 2 / γ)
  let D : ℝ := Real.sqrt d * (d / 2 * Creg)
  have haθ : θ < a := by
    rw [lt_div_iff₀ (by positivity)]
    change p * b * Real.log 3 / 2 * (Creg * γ) < b ^ 2
    have := mul_lt_mul_of_pos_left hb₃ hb₀
    linarith only [this]
  have hr : 0 < 1 - Real.exp (θ - a) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [haθ]))
  have hA₀ : 0 < A := by positivity
  let K : ℝ := max 1 (D ^ p * (A * (1 - Real.exp (θ - a))⁻¹))
  have hν : ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        structureFn M e' p m n hl ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (b * p * ((m : ℝ) - n))) := by
    intro M hM hrot e' he m n hl
    obtain ⟨Z, hZ, htail, hmax⟩ := H γ (hle.trans (min_le_left ..)) M hM m (1 - b)
      (sub_pos.2 hb₁) (by linarith only [hb₂])
    refine (columns_signedPerm_moment_bounds hd hcstar M hM hrot hl hp e' he).2.2.2.trans ?_
    let G : ℝ := D ^ p * (3 : ℝ) ^ (b * p * ((m : ℝ) - n))
    have hG₀ : 0 ≤ G := by positivity
    -- the pointwise bound of the cells
    have hpt : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        matrixFrobeniusNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ p) ≤
          ENNReal.ofReal G * ENNReal.ofReal (Real.exp (θ * Z ω)) := by
      filter_upwards [hmax] with ω hω
      rw [← ENNReal.ofReal_mul hG₀]
      refine ENNReal.ofReal_le_ofReal ?_
      let U : ℝ := d / 2 * Creg * (3 : ℝ) ^ (b * (Z ω : ℝ) / 2) * (3 : ℝ) ^ (b * ((m : ℝ) - n))
      have hU₀ : 0 ≤ U := by positivity
      have hcell (y : cellIndex d n (m - 2)) :
          matrixFrobeniusNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ≤
            Real.sqrt d * U := by
        have hcube := cubeMatrix_eq_cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω
        rw [TwoLevel.latticePt_zero] at hcube
        rw [← hcube]
        refine order_frobenius_le_of_columns _ hU₀ fun i ↦ ?_
        have hfin : Finite (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).to_subtype
        have h₁ := (le_ciSup (f := fun y : cellIndex d n (m - 2) ↦ (3 : ℝ) ^ (-(m - n)) * vecNorm
          (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) (Pi.single i 1)))
          (Set.finite_range _).bddAbove y).trans (hω (Pi.single i 1) n hl)
        have h₂ : vecNorm (Pi.single i 1 : Vec d) = 1 := by simp [vecNorm]
        rw [h₂, mul_one, zpow_neg, inv_mul_le_iff₀ (by positivity)] at h₁
        refine h₁.trans_eq ?_
        have h₃ : (3 : ℝ) ^ (m - n) = (3 : ℝ) ^ ((m : ℝ) - n) := by
          rw [← Real.rpow_intCast]
          push_cast
          rfl
        have h₄ : (3 : ℝ) ^ ((m : ℝ) - n) * (3 : ℝ) ^ (-(1 - b) * ((m : ℝ) - n)) =
            (3 : ℝ) ^ (b * ((m : ℝ) - n)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
        rw [h₃, mul_left_comm, h₄, sub_sub_cancel]
      have havg : (cellAvg (cellIndex d n (m - 2)) fun y ↦
          matrixFrobeniusNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ p) ≤
            (Real.sqrt d * U) ^ p := by
        have hfin : Finite (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).to_subtype
        have := Fintype.ofFinite (cellIndex d n (m - 2))
        have hF₀ (y : cellIndex d n (m - 2)) := Real.rpow_nonneg (Real.sqrt_nonneg
          (matrixFrobeniusNormSq (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω))) p
        rw [cellAvg, finsum_eq_sum_of_fintype]
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
        refine (Finset.sum_le_sum fun y _ ↦ Real.rpow_le_rpow (Real.sqrt_nonneg _) (hcell y)
          hp₀.le).trans_eq ?_
        simp [mul_comm]
      refine havg.trans_eq ?_
      have h₃ : Real.sqrt d * U = D * (3 : ℝ) ^ (b * (Z ω : ℝ) / 2) *
          (3 : ℝ) ^ (b * ((m : ℝ) - n)) := by
        change Real.sqrt d * (_ * _) = Real.sqrt d * _ * _ * _
        ring
      have h₄ : ((3 : ℝ) ^ (b * (Z ω : ℝ) / 2)) ^ p = Real.exp (θ * Z ω) := by
        rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
        congr 1
        change _ = p * b * Real.log 3 / 2 * _
        ring
      have h₅ : ((3 : ℝ) ^ (b * ((m : ℝ) - n))) ^ p = (3 : ℝ) ^ (b * p * ((m : ℝ) - n)) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [h₃, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), h₄, h₅]
      ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hexp := order_lintegral_exp_nat_le hZ hA₀.le haθ fun N ↦ (htail N).trans_eq (by
      congr 1
      change _ = Creg * Real.exp (b ^ 2 / γ) * Real.exp (-(b ^ 2 / (Creg * γ) * N))
      rw [mul_assoc, ← Real.exp_add, sub_sub_cancel]
      congr 2
      field_simp
      ring)
    refine (mul_le_mul' le_rfl hexp).trans ?_
    rw [← ENNReal.ofReal_mul hG₀]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show G * (A * (1 - Real.exp (θ - a))⁻¹) = D ^ p * (A * (1 - Real.exp (θ - a))⁻¹) *
      (3 : ℝ) ^ (b * p * ((m : ℝ) - n)) by change D ^ p * _ * _ = _; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  refine ⟨K, le_max_left .., fun M hM hrot e' he ↦ ⟨hν M hM hrot e' he, fun N hN ↦ ?_⟩⟩
  have := ivlim_neBot
  refine le_of_tendsto (HL γ hγ (hle.trans (min_le_right ..)) M hM hrot e' he p hp₀ N hN)
    (Eventually.of_forall fun ν ↦ ?_)
  refine (hν { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he 0 (-N) (by omega)).trans_eq ?_
  push_cast
  rw [zero_sub, neg_neg]

end QuenchedIntermittency
