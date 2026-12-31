module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.CountGeo.Variables
public import QuenchedIntermittency.Window.Descent.Errors.Rows
import AnomalousScaling.Prelim.Count.AnnularColumns
import AnomalousScaling.Prelim.Count.AnnularMoments
import AnomalousScaling.Prelim.Count.IntervalTail
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import QuenchedIntermittency.Common.Tail.Main

/-! # The tail of `∑_r (Ξ_r + Ψ_r)` along a descent

`04-window.tex`, proof of Lemma 6.2 (a).

`Ξ_r`, `Ψ_r` are the two weighted sums of local variables of AZ's count (`countXi`, `countPsi`, no
marked scales). Summing over `r ∈ [l - K, l - 1]` gives weighted sums of the columns `Z_ι`
(independent within residue classes modulo 3) and of the shell columns `Z'_k` (independent).
Lemma 6.1 (b) applies to these four families. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Window

variable {d : ℕ}

/-- The real part of an extended nonnegative variable has no larger `L^q` norm. -/
private theorem qidesA_eLpNorm_toReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞}
    (h : (∫⁻ ω, f ω ^ q ∂P) ^ (1 / q) ≤ B) :
    eLpNorm (fun ω ↦ (f ω).toReal) (ENNReal.ofReal q) P ≤ B := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hf.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by positivity)) h
  refine ENNReal.rpow_le_rpow ?_ hq.le
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

/-- The tail of one weighted family of independent columns (Lemma 6.1 (b) with `W ≤ λ T / 2`). -/
private theorem qidesA_family_tail {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ι → Ω → ℝ) (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (hZ0 : ∀ i ω, 0 ≤ Z i ω) (w : ι → ℝ) (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hW : Summable w)
    {σ : ℝ} (hσ : 0 < σ) {qmax : ℕ}
    (hmom : ∀ i (k : ℕ), 1 ≤ k → k ≤ qmax → eLpNorm (Z i) k P ≤ ENNReal.ofReal (k * σ))
    {T : ℝ} (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax)
    (hlT : 2 ≤ (2 * Real.exp 1 * σ)⁻¹ * T)
    (hsum : ∑' i, w i ≤ (2 * Real.exp 1 * σ)⁻¹ * T / 2) :
    P {ω | ENNReal.ofReal T < ∑' i, ENNReal.ofReal (w i * Z i ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-((2 * Real.exp 1 * σ)⁻¹ * T / 2))) := by
  refine (Common.qitail_untrunc_ennreal P Z hZm hind hZ0 w hw hW σ hσ
    qmax hmom T hT hm0 hlT).trans ?_
  set L := (2 * Real.exp 1 * σ)⁻¹ * T with hL
  set m := ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ with hm
  have hmL : 2 * L ≤ m := by
    rw [hL, ← mul_assoc]
    exact Nat.le_ceil _
  have hm1 : m ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hmL
    linarith only [hmL, hlT]
  have hpow : ∀ i, w i ^ m ≤ w i := fun i ↦ pow_le_of_le_one (hw i).1.le (hw i).2 hm1
  have hsm : Summable fun i ↦ w i ^ m :=
    Summable.of_nonneg_of_le (fun i ↦ pow_nonneg (hw i).1.le _) hpow hW
  have h1 : Real.exp (-L + ∑' i, w i) ≤ Real.exp (-(L / 2)) :=
    Real.exp_le_exp.2 (by linarith only [hsum])
  have h2 : (2 : ℝ)⁻¹ ^ m ≤ Real.exp (-L) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← Real.exp_nat_mul, Real.log_inv,
      Real.exp_le_exp]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have := mul_le_mul hmL hlog (by norm_num) (Nat.cast_nonneg m)
    linarith only [this]
  have h3 : ∑' i, w i ^ m ≤ Real.exp (L / 2) :=
    (hsm.tsum_le_tsum hpow hW).trans (hsum.trans (by linarith only [Real.add_one_le_exp (L / 2)]))
  have h4 : (2 : ℝ)⁻¹ ^ m * ∑' i, w i ^ m ≤ Real.exp (-(L / 2)) := by
    refine (mul_le_mul h2 h3 (tsum_nonneg fun i ↦ pow_nonneg (hw i).1.le _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h4)

/-- **The tail of the descent sums.** With `λ = (2 e B γ)⁻¹` and `L = λ T`: if `K + 1 + 2 G ≤ L / 2`
and `2 L + 1 ≤ (2 H γ)⁻¹`, then `∑_{r = l-K}^{l-1} (Ξ_r + Ψ_r) > (3 G + 1) T` has
probability at most `8 e^{-L/2}`. The constants `B`, `H`, `γ₀` depend only on `d` and `c_*`. -/
theorem qidesA_prob_sum_count_gt (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (Cd : ℝ) (hCd : 100 ≤ Cd) (N : ℕ) (hCdN : (3 : ℝ) ^ N ≤ Cd) (hNd : Real.sqrt d ≤ (3 : ℝ) ^ N) :
    ∃ B H γ₀ : ℝ, 0 < B ∧ 0 < H ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (x : Vec d) (l K : ℤ), 1 ≤ K → ∀ T : ℝ, 0 < T →
        (K : ℝ) + 1 + 2 * qidesA_geom ≤ (2 * Real.exp 1 * (B * γ))⁻¹ * T / 2 →
        2 * ((2 * Real.exp 1 * (B * γ))⁻¹ * T) + 1 ≤ (2 * H * γ)⁻¹ →
        M.P.toMeasure {ω | ENNReal.ofReal ((3 * qidesA_geom + 1) * T) <
            ∑ r ∈ Finset.Icc (l - K) (l - 1),
              (countXi Cd M.nu (sigmaBar M) ∅ ω x r + countPsi γ ∅ ω x r)} ≤
          ENNReal.ofReal (8 * Real.exp (-((2 * Real.exp 1 * (B * γ))⁻¹ * T / 2))) := by
  obtain ⟨H, A, δZ, hH, hA, hδZ, hZ⟩ := pre_count_annular_column_moment d cstar hcstar
  obtain ⟨A₂, hA₂, hshell⟩ := pre_count_shell_column_moment d
  have hG : 0 < qidesA_geom := qidesA_geom_pos
  set G := qidesA_geom with hGdef
  set q₀ : ℝ := 512 * d with hq₀def
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hq₀1 : 1 ≤ q₀ := by linarith only [hd1, hq₀def]
  set B := max (A * q₀) (2 * G * A₂) with hBdef
  have hB : 0 < B := lt_max_of_lt_left (mul_pos hA (zero_lt_one.trans_le hq₀1))
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  refine ⟨B, H, min δZ (1 / (1024 * d * H)), hB, hH0, lt_min hδZ (by positivity), ?_⟩
  intro γ M hM hR hγle x l K hK T hT hW h2L
  rw [le_min_iff] at hγle
  obtain ⟨hγδZ, hγdH⟩ := hγle
  have hMγ : M.gamma = γ := hM.1
  have hγ : 0 < γ := hMγ ▸ M.shellPrefix.gamma_pos
  set σ := B * γ with hσdef
  have hσ : 0 < σ := mul_pos hB hγ
  set L := (2 * Real.exp 1 * σ)⁻¹ * T with hLdef
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL2 : 2 ≤ L := by linarith only [hW, hK1, hG]
  set qmax : ℕ := ⌊(2 * H * γ)⁻¹⌋₊ with hqmax
  have hqmaxle : (qmax : ℝ) ≤ (2 * H * γ)⁻¹ := Nat.floor_le (by positivity)
  have hq₀le : q₀ ≤ (2 * H * γ)⁻¹ := by
    rw [le_inv_comm₀ (zero_lt_one.trans_le hq₀1) (by positivity)]
    refine (mul_le_mul_of_nonneg_left hγdH (by positivity)).trans_eq ?_
    rw [hq₀def]
    field_simp
    norm_num
  have hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax := by
    refine Nat.ceil_le.2 (le_of_eq_of_le (show _ = 2 * L by rw [hLdef]; ring) ?_)
    have hfl := Nat.sub_one_lt_floor (2 * H * γ)⁻¹
    linarith only [h2L, hfl]
  -- the columns
  set w : ℤ → ℝ := qidesA_weight (l - K) l with hwdef
  have hw : ∀ k, 0 < w k ∧ w k ≤ 1 := fun k ↦
    ⟨qidesA_weight_pos _ _ _, qidesA_weight_le_one _ _ _⟩
  have hab : l - K ≤ l := by omega
  have hwsum : ∀ s : Finset ℤ, ∑ k ∈ s, w k ≤ (K : ℝ) + 1 + 2 * G := fun s ↦ by
    refine (qidesA_sum_weight_le hab s).trans_eq ?_
    push_cast
    ring
  have hwS : Summable w := summable_of_sum_le (fun k ↦ (hw k).1.le) hwsum
  have hwt : ∑' k, w k ≤ L / 2 := (hwS.tsum_le_of_sum_le hwsum).trans hW
  set Rs := Finset.Icc (l - K) (l - 1) with hRs
  set Z : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun i ω ↦ countZ Cd M.nu (sigmaBar M) ∅ ω x i with hZdef
  have hZmeas : ∀ i, Measurable (Z i) := fun i ↦ measurable_countZ M hCd ∅ x i
  set Zs : ℤ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    γ * (w k)⁻¹ * ∑ r ∈ Rs, (3 : ℝ) ^ (-(2 * (1 / 256) * |(r : ℝ) - k|)) *
      (countZeta γ ∅ ω x r k).toReal ^ 2 with hZsdef
  have hZsmeas : ∀ k, Measurable (Zs k) := fun k ↦ by
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun r _ ↦ measurable_const.mul ?_)
    exact (measurable_countZeta γ ∅ x r k).ennreal_toReal.pow_const 2
  have hZs0 : ∀ k ω, 0 ≤ Zs k ω := fun k ω ↦
    mul_nonneg (mul_nonneg hγ.le (inv_nonneg.2 (hw k).1.le))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _))
  -- moments of the annular columns
  have hZmom : ∀ (i : ℤ) (q : ℝ), q₀ ≤ q → 2 * q ≤ (H * γ)⁻¹ →
      (∫⁻ ω, Z i ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (A * q * γ) := by
    intro i q hq hqH
    refine hZ γ M hM hR hγδZ Cd hCd ∅ x i q (hq₀1.trans hq) (le_trans (le_of_eq ?_) hq) hqH
    rw [hq₀def]
    ring
  have h2H : ∀ q : ℝ, q ≤ (2 * H * γ)⁻¹ → 2 * q ≤ (H * γ)⁻¹ := fun q hq ↦ by
    refine (mul_le_mul_of_nonneg_left hq zero_le_two).trans_eq ?_
    field_simp
  have hZmomk : ∀ (i : ℤ) (k : ℕ), 1 ≤ k → k ≤ qmax →
      eLpNorm (fun ω ↦ (Z i ω).toReal) k M.P.toMeasure ≤ ENNReal.ofReal (k * σ) := by
    intro i k hk1 hk
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    set q := max (k : ℝ) q₀ with hqdef
    have hq0 : 0 < q := (zero_lt_one.trans_le hq₀1).trans_le (le_max_right _ _)
    have hq2 : q ≤ (2 * H * γ)⁻¹ :=
      max_le ((Nat.cast_le.2 hk).trans hqmaxle) hq₀le
    refine (eLpNorm_le_eLpNorm_of_exponent_le (q := ENNReal.ofReal q) ?_).trans
      ((qidesA_eLpNorm_toReal_le (hZmeas i) hq0 (hZmom i q (le_max_right _ _) (h2H q hq2))).trans
        (ENNReal.ofReal_le_ofReal ?_))
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hqk : q ≤ k * q₀ :=
      max_le (le_mul_of_one_le_right (Nat.cast_nonneg k) hq₀1)
        (le_mul_of_one_le_left (zero_le_one.trans hq₀1) hk1')
    calc A * q * γ ≤ A * (k * q₀) * γ := by gcongr
      _ = k * (A * q₀ * γ) := by ring
      _ ≤ k * σ := by
          rw [hσdef]
          gcongr
          exact le_max_left _ _
  -- moments of the shell columns
  have hZsmom : ∀ (k : ℤ) (m : ℕ), 1 ≤ m → m ≤ qmax →
      eLpNorm (Zs k) m M.P.toMeasure ≤ ENNReal.ofReal (m * σ) := by
    intro k m hm1 _
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    set β : ℤ → ℝ := fun r ↦ (3 : ℝ) ^ (-(1 / 256 : ℝ) * |(r : ℝ) - k|) with hβ
    have hβ0 : ∀ r, 0 < β r := fun r ↦ Real.rpow_pos_of_pos three_pos _
    set Y : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun r ω ↦
      ENNReal.ofReal (γ * (3 : ℝ) ^ (-(1 / 256 * |(r : ℝ) - k|))) *
        countZeta γ ∅ ω x r k ^ (2 : ℕ) with hY
    have hYm : ∀ r, Measurable (Y r) := fun r ↦
      measurable_const.mul ((measurable_countZeta γ ∅ x r k).pow_const 2)
    have hsplit : Zs k = ∑ r ∈ Rs, ((w k)⁻¹ * β r) • fun ω ↦ (Y r ω).toReal := by
      funext ω
      rw [Finset.sum_apply, hZsdef]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hβ2 : (3 : ℝ) ^ (-(2 * (1 / 256) * |(r : ℝ) - k|)) = β r * β r := by
        rw [hβ]
        dsimp only
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      have hβ1 : (3 : ℝ) ^ (-(1 / 256 * |(r : ℝ) - k|)) = β r := by
        rw [hβ]
        dsimp only
        rw [neg_mul]
      rw [Pi.smul_apply, smul_eq_mul, hY]
      dsimp only
      rw [hβ1, hβ2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hγ.le (hβ0 r).le),
        ENNReal.toReal_pow]
      ring
    have hY' : ∀ r, eLpNorm (fun ω ↦ (Y r ω).toReal) m M.P.toMeasure ≤
        ENNReal.ofReal (A₂ * m * γ) := fun r ↦ by
      rw [← ENNReal.ofReal_natCast]
      refine qidesA_eLpNorm_toReal_le (hYm r) (zero_lt_one.trans_le hm1') ?_
      have h' := hshell M ∅ x r k m hm1'
      rwa [hMγ] at h'
    have hc : ∀ r, 0 ≤ (w k)⁻¹ * β r := fun r ↦ mul_nonneg (inv_nonneg.2 (hw k).1.le) (hβ0 r).le
    have hsumβ : ∑ r ∈ Rs, (w k)⁻¹ * β r ≤ 2 * G := by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (hw k).1, mul_comm (w k)]
      exact qidesA_sum_abs_le hab k
    rw [hsplit]
    refine (eLpNorm_sum_le (by exact_mod_cast hm1)).trans ?_
    calc ∑ r ∈ Rs, eLpNorm (((w k)⁻¹ * β r) • fun ω ↦ (Y r ω).toReal) m M.P.toMeasure
        ≤ ∑ r ∈ Rs, ENNReal.ofReal ((w k)⁻¹ * β r) * ENNReal.ofReal (A₂ * m * γ) :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hc r)]
            exact mul_le_mul_right (hY' r) _
      _ = ENNReal.ofReal ((∑ r ∈ Rs, (w k)⁻¹ * β r) * (A₂ * m * γ)) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hc r,
            ← ENNReal.ofReal_mul (Finset.sum_nonneg fun r _ ↦ hc r)]
      _ ≤ ENNReal.ofReal (m * σ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hA20 : 0 ≤ A₂ := zero_le_one.trans hA₂
          refine (mul_le_mul_of_nonneg_right hsumβ (by positivity)).trans ?_
          calc 2 * G * (A₂ * m * γ) = m * (2 * G * A₂ * γ) := by ring
            _ ≤ m * σ := by
              rw [hσdef]
              gcongr
              exact le_max_right _ _
  -- independence
  have hZind : ∀ j : ℤ, iIndepFun (fun i ω ↦ (Z (i * 3 + j) ω).toReal) M.P.toMeasure := fun j ↦
    (iIndepFun_countZ_mod_three M hCd hCdN hNd ∅ x j).comp
      (fun _ ↦ ENNReal.toReal) fun _ ↦ ENNReal.measurable_toReal
  have hZsind : iIndepFun Zs M.P.toMeasure :=
    (iIndepFun_countZeta_columns M γ ∅ x).comp
      (fun k (f : ℤ → ℝ≥0∞) ↦ γ * (w k)⁻¹ * ∑ r ∈ Rs,
        (3 : ℝ) ^ (-(2 * (1 / 256) * |(r : ℝ) - k|)) * (f r).toReal ^ 2)
      fun k ↦ measurable_const.mul (Finset.measurable_fun_sum _ fun r _ ↦ measurable_const.mul
        ((measurable_pi_apply r).ennreal_toReal.pow_const 2))
  -- the four tails
  set bad : Fin 3 → Set (ℤ → ShellField d) := fun j ↦
    {ω | ENNReal.ofReal T < ∑' i : ℤ, ENNReal.ofReal (w (i * 3 + (j : ℕ)) *
      (Z (i * 3 + (j : ℕ)) ω).toReal)} with hbad
  set badS : Set (ℤ → ShellField d) :=
    {ω | ENNReal.ofReal T < ∑' k : ℤ, ENNReal.ofReal (w k * Zs k ω)} with hbadS
  have hbadle : ∀ j, M.P.toMeasure (bad j) ≤ ENNReal.ofReal (2 * Real.exp (-(L / 2))) := fun j ↦ by
    have hinj : Function.Injective fun i : ℤ ↦ i * 3 + (j : ℕ) := fun a b h ↦ by
      simpa using h
    refine qidesA_family_tail M.P.toMeasure (fun i ω ↦ (Z (i * 3 + (j : ℕ)) ω).toReal)
      (fun i ↦ (hZmeas _).ennreal_toReal) (hZind _) (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun i ↦ w (i * 3 + (j : ℕ))) (fun i ↦ hw _) (hwS.comp_injective hinj) hσ
      (fun i ↦ hZmomk _) hT hm0 hL2 ?_
    exact (Summable.tsum_le_tsum_of_inj _ hinj (fun k _ ↦ (hw k).1.le) (fun _ ↦ le_rfl)
      (hwS.comp_injective hinj) hwS).trans hwt
  have hbadSle : M.P.toMeasure badS ≤ ENNReal.ofReal (2 * Real.exp (-(L / 2))) :=
    qidesA_family_tail M.P.toMeasure Zs hZsmeas hZsind hZs0 w hw hwS hσ hZsmom hT hm0 hL2 hwt
  have hfin : ∀ᵐ ω ∂M.P.toMeasure, ∀ i, Z i ω < ∞ := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hq0 : 0 < q₀ := zero_lt_one.trans_le hq₀1
    have h' := (hZmom i q₀ le_rfl (h2H q₀ hq₀le)).trans_lt ENNReal.ofReal_lt_top
    have hlt : ∫⁻ ω, Z i ω ^ q₀ ∂M.P.toMeasure ≠ ∞ := fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hq0)] at h'
      exact lt_irrefl _ h'
    filter_upwards [ae_lt_top ((hZmeas i).pow_const q₀) hlt] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos hq0).1 hω
  -- the pathwise bound
  refine (measure_mono_ae (t := (⋃ j, bad j) ∪ badS) ?_).trans ((measure_union_le _ _).trans ?_)
  swap
  · refine (add_le_add ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hbadle j)) hbadSle).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  filter_upwards [hfin] with ω hωfin
  intro hev
  change ENNReal.ofReal ((3 * G + 1) * T) < ∑ r ∈ Rs,
    (countXi Cd M.nu (sigmaBar M) ∅ ω x r + countPsi γ ∅ ω x r) at hev
  by_contra hgood
  change ω ∉ (⋃ j, bad j) ∪ badS at hgood
  rw [Set.mem_union, not_or, Set.mem_iUnion, not_exists] at hgood
  obtain ⟨hg, hgS⟩ := hgood
  refine not_lt_of_ge ?_ hev
  set X : ℤ → ℝ≥0∞ := fun r ↦ countXi Cd M.nu (sigmaBar M) ∅ ω x r with hXdef
  set P : ℤ → ℝ≥0∞ := fun r ↦ countPsi γ ∅ ω x r with hPdef
  have hXsum : ∑ r ∈ Rs, X r ≤ ENNReal.ofReal (3 * G * T) := by
    have hXr : ∀ r, X r = ∑' i : ℤ, if i ≤ r then
        ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 256 : ℝ) * ((r : ℝ) - i))) * Z i ω else 0 := fun r ↦ by
      rw [count_tsum_past (fun i ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 256 : ℝ) * ((r : ℝ) - i))) * Z i ω) r, hXdef]
      refine tsum_congr fun n ↦ ?_
      congr 3
      push_cast
      ring
    have h1 : ∑ r ∈ Rs, X r ≤ ∑' i : ℤ, ENNReal.ofReal G * (ENNReal.ofReal (w i) * Z i ω) := by
      simp only [hXr]
      rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
      refine ENNReal.tsum_le_tsum fun i ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← mul_assoc, ← ENNReal.ofReal_mul hG.le,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (by norm_num) _]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (qidesA_sum_past_le _ _ _)) _
    have h2 : ∑' i : ℤ, ENNReal.ofReal (w i) * Z i ω =
        ∑ j : Fin 3, ∑' i : ℤ, ENNReal.ofReal (w (i * 3 + (j : ℕ)) *
          (Z (i * 3 + (j : ℕ)) ω).toReal) := by
      rw [← (Int.divModEquiv 3).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm,
        tsum_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ tsum_congr fun i ↦ ?_
      rw [ENNReal.ofReal_mul (hw _).1.le, ENNReal.ofReal_toReal (hωfin _).ne]
      rfl
    refine h1.trans ?_
    rw [ENNReal.tsum_mul_left, h2, show 3 * G * T = G * (3 * T) by ring, ENNReal.ofReal_mul hG.le]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal T) fun j _ ↦
      le_of_not_gt (hg j)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hPsum : ∑ r ∈ Rs, P r ≤ ENNReal.ofReal T := by
    refine le_trans (le_of_eq ?_) (le_of_not_gt hgS)
    simp only [hPdef, countPsi, ← Finset.mul_sum]
    rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have e : w k * Zs k ω = γ * ∑ r ∈ Rs, (3 : ℝ) ^ (-(2 * (1 / 256) * |(r : ℝ) - k|)) *
        (countZeta γ ∅ ω x r k).toReal ^ 2 := by
      rw [hZsdef]
      dsimp only
      rw [← mul_assoc, mul_left_comm (w k), mul_inv_cancel₀ (hw k).1.ne', mul_one]
    rw [e, ENNReal.ofReal_mul hγ.le, ENNReal.ofReal_sum_of_nonneg fun r _ ↦
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (countZeta_lt_top γ ∅ ω x r k).ne]
  change ∑ r ∈ Rs, (X r + P r) ≤ _
  rw [Finset.sum_add_distrib]
  refine (add_le_add hXsum hPsum).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) hT.le]
  congr 1
  ring

end QuenchedIntermittency.Window
