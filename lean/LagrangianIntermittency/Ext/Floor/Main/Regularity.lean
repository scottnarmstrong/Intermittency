module

public import LagrangianIntermittency.Ext.Floor.Main.InviscidCell
import LagrangianIntermittency.Floor.Exponents.Max
import LagrangianIntermittency.Floor.Exponents.Moment
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Variance.Main.Middle
import IntermittentField.Zero.Corollaries.Average
import Mathlib.MeasureTheory.Function.Floor

/-! # Finite-depth inviscid regularity moments

Transfer the Hölder tail at a fixed cell before integrating it. The resulting
moment constant is uniform in depth, including at the plateau order. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

private theorem floorMain_log_tail_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : AEMeasurable g μ)
    (h₀ : ∀ ω, 0 ≤ g ω) {B p lam a R : ℝ} (hB : 0 < B) (hp : 0 < p) (hlam : 0 < lam)
    (hR : 1 ≤ R) (ha : lam * p < a)
    (htail : ∀ k : ℕ, μ {ω | B * Real.exp (lam * k) < g ω} ≤
      ENNReal.ofReal (R * Real.exp (-(a * k)))) :
    ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂μ ≤
      ENNReal.ofReal (B ^ p * (R * Real.exp a / (1 - Real.exp (-(a - lam * p))))) := by
  let f := hg.mk g
  let X (ω : Ω) := Real.log (max 1 (f ω / B)) / lam
  let Z (ω : Ω) := ⌈X ω⌉₊
  have hZm : Measurable Z :=
    ((Real.measurable_log.comp (measurable_const.max (hg.measurable_mk.div_const B))).div_const lam).nat_ceil
  have ha₀ : 0 < a := (mul_pos hlam hp).trans ha
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have ht (k : ℕ) : μ {ω | k ≤ Z ω} ≤ ENNReal.ofReal (R * Real.exp a * Real.exp (-(a * k))) := by
    obtain _ | k := k
    · simp only [Nat.zero_le, ofPred_true, measure_univ, Nat.cast_zero, mul_zero, neg_zero,
        Real.exp_zero, mul_one]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp ha₀.le))
    · have hset : {ω | k + 1 ≤ Z ω} ≤ᵐ[μ] {ω | B * Real.exp (lam * k) < g ω} := by
        filter_upwards [hg.ae_eq_mk] with ω hω h
        have h' : (k : ℝ) < X ω := Nat.lt_ceil.1 (Nat.lt_of_succ_le h)
        have hlog : lam * k < Real.log (max 1 (g ω / B)) := by
          exact (mul_comm _ _).le.trans_lt ((lt_div_iff₀ hlam).mp (by simpa only [X, f, ← hω] using h'))
        have hexp : Real.exp (lam * k) < max 1 (g ω / B) := by
          rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact Real.exp_lt_exp.mpr hlog
        have hdiv : Real.exp (lam * k) < g ω / B :=
          (lt_max_iff.mp hexp).resolve_left (not_lt_of_ge (Real.one_le_exp (by positivity)))
        exact (mul_comm _ _).le.trans_lt ((lt_div_iff₀ hB).mp hdiv)
      refine (measure_mono_ae hset).trans ((htail k).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
      exact le_of_eq (by congr 2; ring)
  have hpw : ∀ᵐ ω ∂μ, ENNReal.ofReal (g ω ^ p) ≤
      ENNReal.ofReal (B ^ p) * ENNReal.ofReal (Real.exp ((lam * p) * Z ω)) := by
    filter_upwards [hg.ae_eq_mk] with ω hω
    have hX : X ω ≤ (Z ω : ℝ) := Nat.le_ceil _
    have hlog : Real.log (max 1 (g ω / B)) ≤ lam * Z ω := by
      have h := (div_le_iff₀ hlam).mp (by simpa only [X, f, ← hω] using hX)
      simpa only [mul_comm] using h
    have hdiv : g ω / B ≤ Real.exp (lam * Z ω) := by
      refine (le_max_right 1 (g ω / B)).trans ?_
      rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
      exact Real.exp_le_exp.mpr hlog
    have hle : g ω ≤ B * Real.exp (lam * Z ω) :=
      ((div_le_iff₀ hB).mp hdiv).trans_eq (mul_comm _ _)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (h₀ _) hle hp.le).trans_eq ?_)
    rw [Real.mul_rpow hB.le (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (B ^ p) * ENNReal.ofReal (Real.exp ((lam * p) * Z ω)) ∂μ :=
      lintegral_mono_ae hpw
    _ = ENNReal.ofReal (B ^ p) * ∫⁻ ω, ENNReal.ofReal (Real.exp ((lam * p) * Z ω)) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B ^ p) * ENNReal.ofReal (R * Real.exp a / (1 - Real.exp (-(a - lam * p)))) :=
      mul_le_mul' le_rfl (lifloor_expMoment μ hZm (mul_nonneg hR₀ (Real.exp_nonneg _)) ha ht)
    _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg hB.le _) ).symm

/-- The Hölder estimate and the maximum principle give finite-depth inviscid
regularity bounds, including the comparison to any smaller positive order. -/
theorem floorMain_inviscid_regular_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS γA : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ 0 < γA ∧
      Creg * Real.sqrt γSS ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γSS → γ ≤ γA →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (ξ : Vec d), vecNorm ξ = 1 →
    ∀ q δ : ℝ, 0 < q → Creg * Real.sqrt γ ≤ δ → δ < 1 → Creg * Real.log 3 * γ * q / 2 < δ →
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℝ, q ≤ p → ∀ N : ℕ, 2 ≤ N →
      haveI := neZero_of_model M
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
        ((3 : ℝ) ^ (-(N : ℤ)) * vecNorm
          (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ)) ^ p)
        ∂M.P.toMeasure) ≤
        ENNReal.ofReal (((d : ℝ) ^ (p - q) * K) * Real.exp (-((1 - δ) * q) * N * Real.log 3)) := by
  let : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨Creg, γSS, hC, hγSS, hγ32, hcap, H⟩ := lifloor_holder d cstar hcstar.1
  obtain ⟨γA, hγA, Hcell⟩ := floorMain_inviscid_cell d hd cstar hcstar
  refine ⟨Creg, γSS, γA, hC, hγSS, hγ32, hγA, hcap, ?_⟩
  intro γ hγ hγle hγAle M hM hrot ξ hξ q δ hq hδ hδ₁ hδq
  have hC₀ : 0 < Creg := zero_lt_one.trans_le hC
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ₀ : 0 < δ := (mul_pos hC₀ (Real.sqrt_pos.2 hγ)).trans_le hδ
  let a := δ ^ 2 / (Creg * γ)
  let lam := δ * Real.log 3 / 2
  let R := Creg * Real.exp (a * Creg)
  let C := (d : ℝ) / 2 * Creg
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by dsimp [a]; positivity))

  have ha : lam * q < a := by
    dsimp only [lam, a]
    rw [lt_div_iff₀ (mul_pos hC₀ hγ)]
    nlinarith only [mul_lt_mul_of_pos_left hδq hδ₀]
  let K := C ^ q * (R * Real.exp a / (1 - Real.exp (-(a - lam * q))))
  have hK : 0 < K := by
    have hden : 0 < 1 - Real.exp (-(a - lam * q)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr ha)))
    dsimp only [K, C]
    positivity
  refine ⟨K, hK, ?_⟩
  intro p hqp N hN
  let n := -(N : ℤ)
  let S := cellIndex d n (-2)
  have hn : n + 2 ≤ 0 := by dsimp [n]; omega
  let B := C * Real.exp (-(1 - δ) * N * Real.log 3)
  have hB : 0 < B := by dsimp [B, C]; positivity
  let g (y : S) (ω : ℤ → ShellField d) :=
    (3 : ℝ) ^ n * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)
  have hg₀ (y : S) (ω : ℤ → ShellField d) : 0 ≤ g y ω :=
    mul_nonneg (by positivity) (vecNorm_nonneg _)
  have hdata (y : S) := Hcell γ hγ hγAle M hM hrot ξ hξ n hn y y.2
  change (∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ g y ω ^ p) ∂M.P.toMeasure) ≤ _
  refine crvar2_lintegral_avg_le (finite_cellIndex d _ _) (zcor_cellIndex_nonempty (by omega))
    (fun y ↦ (hdata y).1.pow_const _) (fun y ω ↦ Real.rpow_nonneg (hg₀ y ω) _) fun y ↦ ?_
  have htail (k : ℕ) : M.P.toMeasure {ω | B * Real.exp (lam * k) < g y ω} ≤
      ENNReal.ofReal (R * Real.exp (-(a * k))) := by
    refine (hdata y).2.2 _ _ fun ν ↦ ?_
    let Mν := { M with nu := ν.1, nu_pos := ν.2 }
    obtain ⟨Z, _, htail, hZ⟩ := H γ hγle Mν hM 0 (1 - δ) (by linarith) (by linarith)
    refine (measure_mono_ae ?_).trans ((htail k).trans (ENNReal.ofReal_le_ofReal ?_))
    · filter_upwards [hZ] with ω hω ht
      have hz := hω ξ n hn
      have : Finite S := (finite_cellIndex d n (-2)).to_subtype
      have hle : (3 : ℝ) ^ n *
          vecNorm (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω) ξ) ≤
          lifaceGradMax Mν 0 n ξ ω := by
        unfold lifaceGradMax
        simp only [zero_sub, neg_neg]
        exact le_ciSup (f := fun z : S ↦ (3 : ℝ) ^ n *
          vecNorm (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt n z) n) ω) ξ))
          (Set.finite_range _).bddAbove y
      have hpower : (d : ℝ) / 2 * Creg * (3 : ℝ) ^ ((1 - (1 - δ)) * (Z ω : ℝ) / 2) *
          (3 : ℝ) ^ (-(1 - δ) * ((0 : ℝ) - n)) * vecNorm ξ = B * Real.exp (lam * Z ω) := by
        rw [hξ, mul_one, sub_sub_cancel, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        simp only [n, Int.cast_neg, Int.cast_natCast, zero_sub, neg_neg]
        rw [show Real.log 3 * (δ * (Z ω : ℝ) / 2) = lam * Z ω by dsimp [lam]; ring,
          show Real.log 3 * (-(1 - δ) * (N : ℝ)) = -(1 - δ) * N * Real.log 3 by ring]
        dsimp only [B, C]
        exact mul_right_comm _ _ _
      rw [Int.cast_zero, hpower] at hz
      have hstrict : B * Real.exp (lam * k) < B * Real.exp (lam * Z ω) := ht.trans_le (hle.trans hz)
      have hlog := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hstrict hB.le)
      have hkZ : (k : ℝ) < Z ω := lt_of_mul_lt_mul_left hlog hlam.le
      exact (Nat.cast_lt.mp hkZ).le
    · dsimp only [R, a]
      rw [sub_sub_cancel, mul_assoc, ← Real.exp_add]
      exact le_of_eq (by congr 2; ring)
  have hqmom := floorMain_log_tail_moment (hdata y).1 (hg₀ y) hB hq hlam hR ha htail
  have hcmp : ∀ᵐ ω ∂M.P.toMeasure, g y ω ^ p ≤ (d : ℝ) ^ (p - q) * g y ω ^ q := by
    filter_upwards [(hdata y).2.1] with ω hω
    calc
      g y ω ^ p = g y ω ^ (p - q) * g y ω ^ q := by
        rw [← Real.rpow_add' (hg₀ y ω) (by linarith), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hg₀ y ω) hω (sub_nonneg.mpr hqp)) (Real.rpow_nonneg (hg₀ y ω) _)

  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p - q)) * ENNReal.ofReal (g y ω ^ q) ∂M.P.toMeasure := by
      refine lintegral_mono_ae (hcmp.mono fun ω h ↦ ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h
    _ = ENNReal.ofReal ((d : ℝ) ^ (p - q)) * ∫⁻ ω, ENNReal.ofReal (g y ω ^ q) ∂M.P.toMeasure :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p - q)) *
        ENNReal.ofReal (B ^ q * (R * Real.exp a / (1 - Real.exp (-(a - lam * q))))) :=
      mul_le_mul' le_rfl hqmom
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [B, K]
      rw [Real.mul_rpow (by dsimp [C]; positivity) (Real.exp_nonneg _), ← Real.exp_mul]
      rw [show (-(1 - δ) * N * Real.log 3) * q = -((1 - δ) * q) * N * Real.log 3 by ring]
      ring

end LagrangianIntermittency
