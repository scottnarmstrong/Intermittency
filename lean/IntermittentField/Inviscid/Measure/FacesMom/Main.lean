module

public import IntermittentField.Inviscid.Measure.Faces
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.MeanInequalities
import IntermittentField.Inviscid.Measure.Total
import IntermittentField.Inviscid.PreA.Moments
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The moments of the face neighbourhoods (Step 2 of Theorem 3.1(d), (e.inv.faces.moments), 07:262-267)

For `p < ∞` and `c_p = 1/(2p log 3)`, `sup_{ν>0} sup_Q ‖τ^ν(N_δ(∂Q))‖_{L^p(ℙ)} ≤ C_p (δ^{2α-1} + δ^{c_p})`. On
`{X_ν ≤ j}`, `3^{-j-1} < δ ≤ 3^{-j}`, use `ivmeasA_faces_pathwise`; on `{X_ν > j}` use `τ^ν(D̄) ≤ d R_ν²`, Cauchy–Schwarz,
the moments of `R_ν` and the tail of `X_ν`. The `L^p` bound for `τ ≤ A R² + 1_E d R²` (`ivmeasF_lintegral_le`) and the
constant `C_p` (`ivmeasF_arith`) are the arithmetic steps.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- The elementary comparison `K₁ x^p + K₂ y^p ≤ ((K₁ + K₂ + 1)^{1/p} (x + y))^p`. -/
private lemma ivmeasF_real_le {p K₁ K₂ x y : ℝ} (hp : 1 ≤ p) (h1 : 0 ≤ K₁) (h2 : 0 ≤ K₂) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : K₁ * x ^ p + K₂ * y ^ p ≤ ((K₁ + K₂ + 1) ^ (1 / p) * (x + y)) ^ p := by
  have hp0 : 0 < p := by linarith
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h := Real.add_rpow_le_rpow_add hx hy hp
  have hx' := Real.rpow_nonneg hx p
  have hy' := Real.rpow_nonneg hy p
  nlinarith [mul_nonneg h1 hy', mul_nonneg h2 hx']

/-- The constant `C_p` of (e.inv.faces.moments), in `ℝ≥0∞`. -/
theorem ivmeasF_arith {p K d Q : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K) (hd : 0 ≤ d) (hQ : 0 ≤ Q) {B : ℝ≥0∞}
    (hB : B < ⊤) : ∃ Cp : ℝ, 0 < Cp ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ m : ℝ≥0∞, m ≤ ENNReal.ofReal (Q * (y ^ p) ^ 2) →
      2 ^ (p - 1) * (ENNReal.ofReal (K * x) ^ p * B + ENNReal.ofReal d ^ p * (B ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ))) ≤
        ENNReal.ofReal (Cp * (x + y)) ^ p := by
  have hp0 : 0 < p := by linarith
  set b := B.toReal with hb
  have hB' : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hB.ne).symm
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  set K₁ := 2 ^ (p - 1) * K ^ p * b with hK₁
  set K₂ := 2 ^ (p - 1) * d ^ p * b ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) with hK₂
  have h1 : 0 ≤ K₁ := by positivity
  have h2 : 0 ≤ K₂ := by positivity
  refine ⟨(K₁ + K₂ + 1) ^ (1 / p), by positivity, fun x y hx hy m hm ↦ ?_⟩
  have hm' : m ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Q ^ (1 / 2 : ℝ) * y ^ p) := by
    refine (ENNReal.rpow_le_rpow hm (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.mul_rpow hQ (by positivity),
      ← Real.rpow_natCast (y ^ p) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  calc _ ≤ 2 ^ (p - 1) * (ENNReal.ofReal (K * x) ^ p * ENNReal.ofReal b + ENNReal.ofReal d ^ p *
          (ENNReal.ofReal b ^ (1 / 2 : ℝ) * ENNReal.ofReal (Q ^ (1 / 2 : ℝ) * y ^ p))) := by
        rw [← hB']; gcongr
    _ = ENNReal.ofReal (K₁ * x ^ p + K₂ * y ^ p) := by
        have h2' : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        have hKx : 0 ≤ (K * x) ^ p * b := by positivity
        rw [h2', ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ENNReal.ofReal_rpow_of_nonneg hd hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hb0 (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hKx (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hK hx, hK₁, hK₂]
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        exact ENNReal.ofReal_le_ofReal (ivmeasF_real_le hp h1 h2 hx hy)

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `L^p` estimate behind (e.inv.faces.moments): `τ ≤ A R² + 1_E d R²` a.e. gives
`∫⁻ τ^p ≤ 2^{p-1}(A^p M + d^p M^{1/2} μ(E)^{1/2})` for `M ≥ ∫⁻ R^{4p}`, `R ≥ 1`. -/
theorem ivmeasF_lintegral_le (μ : Measure Ω) {R : Ω → ℝ} (hR : Measurable R) (hR1 : ∀ ω, 1 ≤ R ω)
    {E : Set Ω} (hE : MeasurableSet E) {p A d : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hd : 0 ≤ d)
    {τ : Ω → ℝ≥0∞}
    (hτ : ∀ᵐ ω ∂μ, τ ω ≤ ENNReal.ofReal (A * R ω ^ 2) + E.indicator (fun ω ↦ ENNReal.ofReal (d * R ω ^ 2)) ω)
    {M : ℝ≥0∞} (hM : ∫⁻ ω, ENNReal.ofReal (R ω) ^ (4 * p) ∂μ ≤ M) :
    ∫⁻ ω, τ ω ^ p ∂μ ≤
      2 ^ (p - 1) * (ENNReal.ofReal A ^ p * M + ENNReal.ofReal d ^ p * (M ^ (1 / 2 : ℝ) * μ E ^ (1 / 2 : ℝ))) := by
  have hp0 : 0 < p := by linarith
  have hRm : Measurable fun ω ↦ ENNReal.ofReal (R ω) ^ (2 * p) :=
    (ENNReal.measurable_ofReal.comp hR).pow_const _
  have e2 (ω : Ω) : ENNReal.ofReal (R ω ^ 2) ^ p = ENNReal.ofReal (R ω) ^ (2 * p) := by
    rw [ENNReal.ofReal_pow (by linarith [hR1 ω]), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 : ∫⁻ ω, ENNReal.ofReal (R ω) ^ (2 * p) ∂μ ≤ M := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) hM
    exact ENNReal.rpow_le_rpow_of_exponent_le
      (by simpa using ENNReal.ofReal_le_ofReal (hR1 ω)) (by linarith)
  have hF (ω : Ω) : ENNReal.ofReal (A * R ω ^ 2) ^ p = ENNReal.ofReal A ^ p * ENNReal.ofReal (R ω) ^ (2 * p) := by
    rw [ENNReal.ofReal_mul hA, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, e2]
  have hG (ω : Ω) : E.indicator (fun ω ↦ ENNReal.ofReal (d * R ω ^ 2)) ω ^ p =
      ENNReal.ofReal d ^ p * (E.indicator 1 ω * ENNReal.ofReal (R ω) ^ (2 * p)) := by
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]
      rw [ENNReal.ofReal_mul hd, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, e2]
    · simp [Set.indicator_of_notMem h, ENNReal.zero_rpow_of_pos hp0]
  have hGm : Measurable fun ω ↦ E.indicator (fun ω ↦ ENNReal.ofReal (d * R ω ^ 2)) ω ^ p :=
    (((ENNReal.measurable_ofReal.comp ((measurable_const.mul (hR.pow_const 2))))).indicator hE).pow_const _
  calc ∫⁻ ω, τ ω ^ p ∂μ
      ≤ ∫⁻ ω, 2 ^ (p - 1) * (ENNReal.ofReal (A * R ω ^ 2) ^ p +
          E.indicator (fun ω ↦ ENNReal.ofReal (d * R ω ^ 2)) ω ^ p) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hτ] with ω hω
        exact (ENNReal.rpow_le_rpow hω hp0.le).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    _ = 2 ^ (p - 1) * (ENNReal.ofReal A ^ p * ∫⁻ ω, ENNReal.ofReal (R ω) ^ (2 * p) ∂μ +
          ENNReal.ofReal d ^ p * ∫⁻ ω, E.indicator 1 ω * ENNReal.ofReal (R ω) ^ (2 * p) ∂μ) := by
        simp_rw [hF, hG]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)),
          lintegral_add_left (hRm.const_mul _), lintegral_const_mul _ hRm,
          lintegral_const_mul (r := ENNReal.ofReal d ^ p) (f := fun ω ↦ E.indicator 1 ω * ENNReal.ofReal (R ω) ^ (2 * p))
            ((measurable_one.indicator hE).mul hRm)]
    _ ≤ _ := by
        gcongr
        have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
          (f := E.indicator 1) (g := fun ω ↦ ENNReal.ofReal (R ω) ^ (2 * p))
          (measurable_one.indicator hE).aemeasurable hRm.aemeasurable
        rw [mul_comm (M ^ _)]
        refine hH.trans (mul_le_mul' ?_ ?_)
        · refine ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)
          rw [← lintegral_indicator_one hE]
          refine lintegral_congr fun ω ↦ ?_
          by_cases h : ω ∈ E <;> simp [h]
        · refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) hM) (by norm_num)
          refine lintegral_congr fun ω ↦ ?_
          rw [← ENNReal.rpow_mul]
          ring_nf

end

/-- `e^{-j} ≤ e · (δ^{c})^{p·2}` where `c p = 1/(2 log 3)`, when `δ⁻¹ < 3^{j+1}`. -/
private lemma ivmeasF_exp_le {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) {j : ℕ} (hj : δ⁻¹ < (3 : ℝ) ^ (j + 1)) :
    Real.exp (-(j : ℝ)) ≤ Real.exp 1 * ((δ ^ (1 / (2 * p * Real.log 3))) ^ p) ^ 2 := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : -Real.log δ < ((j : ℝ) + 1) * Real.log 3 := by
    have := Real.log_lt_log (inv_pos.2 hδ) hj
    rwa [Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have h2 : ((δ ^ (1 / (2 * p * Real.log 3))) ^ p) ^ 2 = Real.exp (Real.log δ / Real.log 3) := by
    rw [← Real.rpow_mul hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_def_of_pos hδ]
    congr 1
    push_cast
    field_simp
  rw [h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : -((j : ℝ) + 1) < Real.log δ / Real.log 3 := by
    rw [lt_div_iff₀ hl]; linarith
  linarith

/-- `3^{-βj} ≤ 3 δ^β` for `0 < β ≤ 1` when `δ⁻¹ < 3^{j+1}`. -/
private lemma ivmeasF_pow_le {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1) {j : ℕ}
    (hj : δ⁻¹ < (3 : ℝ) ^ (j + 1)) : (3 : ℝ) ^ (-β * (j : ℝ)) ≤ 3 * δ ^ β := by
  have h3 : ((3 : ℝ) ^ (j + 1))⁻¹ < δ := (inv_lt_comm₀ hδ (by positivity)).1 hj
  have hu : ((3 : ℝ) ^ j)⁻¹ ≤ 3 * δ := by
    rw [pow_succ, mul_inv] at h3
    linarith
  have e : (3 : ℝ) ^ (-β * (j : ℝ)) = (((3 : ℝ) ^ j)⁻¹) ^ β := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.inv_rpow (by positivity)]
  rw [e]
  calc (((3 : ℝ) ^ j)⁻¹) ^ β ≤ (3 * δ) ^ β := Real.rpow_le_rpow (by positivity) hu hβ.le
    _ = 3 ^ β * δ ^ β := Real.mul_rpow (by norm_num) hδ.le
    _ ≤ 3 * δ ^ β := by
        gcongr
        calc (3 : ℝ) ^ β ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
          _ = 3 := Real.rpow_one 3

/-- **(e.inv.faces.moments)**: for `p ≥ 1` and `c_p = 1/(2p log 3)`, uniformly in `ν > 0` and the cubes `Q = B(c, r)`,
`‖τ^ν(N_δ(∂Q))‖_{L^p(ℙ)} ≤ C_p (δ^{2α-1} + δ^{c_p})`. -/
theorem ivmeasA_faces_moments (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (C1 Ctail : ℝ), 2 ≤ C1 ∧ 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → Creg * Real.sqrt γ ≤ 1 / 4 ∧
        ∀ p : ℝ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v},
            ∀ (c : Vec d) (r : ℝ), 0 < r → ∀ δ : ℝ, 0 < δ →
              (∫⁻ ω, ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
                ENNReal.ofReal (Cp * (δ ^ (2 * ivpre_alpha Creg γ - 1) + δ ^ (1 / (2 * p * Real.log 3)))) := by
  obtain ⟨C1, Ctail1, C, hC1, hCt1, hC, hpath⟩ := ivmeasA_faces_pathwise d cstar hc
  obtain ⟨Ctail2, hCt2, hmom⟩ := ivpre_moments d cstar hc C1 hC1 11 le_rfl
  refine ⟨C1, max Ctail1 Ctail2, hC1, le_max_of_le_left hCt1, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γ1, hγ1, hpath⟩ := hpath Creg ((le_max_left _ _).trans hCreg)
  obtain ⟨γ2, hγ2, -, -, hmom⟩ := hmom Creg ((le_max_right _ _).trans hCreg)
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hγ' ↦ ⟨(hpath γ hγ (hγ'.trans (min_le_left _ _))).1, fun p hp ↦ ?_⟩⟩
  obtain ⟨hα, hmom⟩ := hmom γ hγ (hγ'.trans (min_le_right _ _))
  obtain ⟨B, Ct, hB, hCt, hmom⟩ := hmom (4 * p)
  have hp0 : 0 < p := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨Cp, hCp, hCp'⟩ := ivmeasF_arith (K := 6 * C + d) (d := d) (Q := Ct * Real.exp 1) hp (by positivity) hd
    (by positivity) hB
  refine ⟨Cp, hCp, fun M hM hrot ν c r hr δ hδ ↦ ?_⟩
  obtain ⟨hsum, htail⟩ := hmom M hM hrot ν
  have hpa := (hpath γ hγ (hγ'.trans (min_le_left _ _))).2 M hM ν
  set α := ivpre_alpha Creg γ with hαdef
  have hβ0 : 0 < 2 * α - 1 := by linarith [hα.1]
  have hβ1 : 2 * α - 1 ≤ 1 := by linarith [hα.2]
  set X := ivpre_X M (ivbridge_shellLaw M hM hc) ν C1 α 11 with hX
  set R := ivpre_R M ν with hRdef
  have hxy : 0 ≤ δ ^ (2 * α - 1) := Real.rpow_nonneg hδ.le _
  have hRle (ω : ℤ → ShellField d) := ivpre_one_le_R M ν ω
  have key : ∃ E : Set (ℤ → ShellField d), MeasurableSet E ∧
      M.P.toMeasure E ≤ ENNReal.ofReal (Ct * Real.exp 1 * ((δ ^ (1 / (2 * p * Real.log 3))) ^ p) ^ 2) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ) ≤
        ENNReal.ofReal ((6 * C + d) * δ ^ (2 * α - 1) * R ω ^ 2) +
          E.indicator (fun ω ↦ ENNReal.ofReal (d * R ω ^ 2)) ω := by
    by_cases hδ1 : δ ≤ 1
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := δ⁻¹) (one_le_inv₀ hδ |>.2 hδ1) (by norm_num : (1 : ℝ) < 3)
      have hδj : δ ≤ (3 : ℝ) ^ (-(j : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact (le_inv_comm₀ hδ (by positivity : (0 : ℝ) < 3 ^ j)).2 hj1
      refine ⟨{ω | j < X ω}, measurableSet_lt measurable_const (ivpre_measurable_X _ _ _ _ _ _), ?_, ?_⟩
      · refine (htail j).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ivmeasF_exp_le hδ hp0 hj2) hCt.le
      · filter_upwards [hpa] with ω hω
        by_cases hXj : X ω ≤ j
        · refine (hω j hXj c r hr δ hδj).trans (le_add_right (ENNReal.ofReal_le_ofReal ?_))
          have h1 := hRle ω
          have hT := ivmeasF_pow_le hδ hβ0 hβ1 hj2
          calc C * (1 + R ω ^ 2) * (3 : ℝ) ^ (-(2 * α - 1) * (j : ℝ))
              ≤ C * (2 * R ω ^ 2) * (3 * δ ^ (2 * α - 1)) := by gcongr; nlinarith
            _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hd hxy) (sq_nonneg (R ω))]
        · have hmem : ω ∈ {ω | j < X ω} := not_le.1 hXj
          rw [Set.indicator_of_mem hmem]
          exact (ivmeasA_tau_le M ν ω _).trans le_add_self
    · refine ⟨∅, MeasurableSet.empty, by simp, ae_of_all _ fun ω ↦ ?_⟩
      rw [Set.indicator_empty, add_zero]
      refine (ivmeasA_tau_le M ν ω _).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 1 ≤ δ ^ (2 * α - 1) := Real.one_le_rpow (not_le.1 hδ1).le hβ0.le
      nlinarith [mul_nonneg (sq_nonneg (R ω)) hC.le, mul_nonneg (sq_nonneg (R ω)) hd,
        mul_nonneg (mul_nonneg (sq_nonneg (R ω)) hd) (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg (sq_nonneg (R ω)) hC.le) (sub_nonneg.2 h1)]
  obtain ⟨E, hE, hμE, hae⟩ := key
  have hy : 0 ≤ δ ^ (1 / (2 * p * Real.log 3)) := Real.rpow_nonneg hδ.le _
  have h1 := ivmeasF_lintegral_le M.P.toMeasure (ivpre_measurable_R M ν) (hRle) hE hp
    (A := (6 * C + d) * δ ^ (2 * α - 1)) (d := d) (by positivity) hd hae
    (M := B) ((le_self_add.trans le_self_add).trans hsum)
  calc _ ≤ (ENNReal.ofReal (Cp * (δ ^ (2 * α - 1) + δ ^ (1 / (2 * p * Real.log 3)))) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (h1.trans (hCp' _ _ hxy hy _ hμE)) (by positivity)
    _ = _ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end IntermittentField
