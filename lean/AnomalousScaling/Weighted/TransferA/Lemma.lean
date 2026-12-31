module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Ext.Tree.PressureRange
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Weighted.Shells.Tails

/-!
# Transfer of canonical errors, part (a)

AZ `l.wt.transfer`(a) (`sections/08-weighted.tex:392-395`, proof `08:411-423`): for a window `w`
with field cutoff `c_w`, `‖𝔈^{◇,s}_w(𝔯)‖_{L^m} ≤ ¼ 𝔱_𝔯` for `1 ≤ m ≤ 8 q_* p`, in the
admissible range, once `C_𝔱 ≥ C_fr`. The root `(v,l)` of a child `v` is the case of the window
`v` with the cutoff `l`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- In the admissible range `p √γ ≤ 1`. -/
theorem transferRange_of_one_le {κ c γ₀ γ p : ℝ} (hκ : 0 < κ) (hc : c ≤ 1) (hγ1 : γ₀ < 1)
    (h : (γ, p) ∈ pressureRange κ c γ₀) : p * Real.sqrt γ ≤ 1 := by
  obtain ⟨hγ, hγγ₀, hp, hpc⟩ := h
  dsimp only at hγ hγγ₀ hp hpc
  have hlog : Real.logb 3 γ < 0 := Real.logb_neg (by norm_num) hγ (hγγ₀.trans_lt hγ1)
  have hblock : (1 : ℝ) ≤ (blockLength κ γ : ℝ) := by
    exact_mod_cast Int.one_le_ceil_iff.2 (mul_pos hκ (abs_pos.2 hlog.ne))
  have hpow : (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt γ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hγ.le]
    exact Real.rpow_le_rpow_of_nonpos hγ (le_mul_of_one_le_right hγ.le hblock) (by norm_num)
  have hp' : p ≤ (Real.sqrt γ)⁻¹ :=
    (hpc.trans (mul_le_of_le_one_left (Real.rpow_nonneg
      (mul_nonneg hγ.le (zero_le_one.trans hblock)) _) hc)).trans hpow
  exact (le_div_iff₀ (Real.sqrt_pos.2 hγ)).1 (hp'.trans_eq (one_div _).symm)

/-- In the admissible range `p √γ ≤ 1`. -/
theorem transferRange {κ c γ₀ γ p : ℝ} (hκ : 0 < κ) (hc : c ≤ 1) (hγ1 : γ₀ < 1)
    (h : (γ, p) ∈ admissibleRange κ c γ₀) : p * Real.sqrt γ ≤ 1 :=
  transferRange_of_one_le hκ hc hγ1 (admissibleRange_subset_pressureRange _ _ _ h)


/-- The error of the cutoff field on a rotated cube is measurable. -/
theorem transferMeasurable_error [NeZero d] {ν : ℝ} (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ) {s σ : ℝ} (hs : 0 < s)
    (hσ : 0 < σ) :
    Measurable fun ω ↦ homogErrorS s R x l (coeffField ν l ω).toFun σ :=
  measurable_homogErrorS_of hν hR x l
    (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem)
    (coeffField_add_swap ν l)
    (fun _ _ _ y _ i j ↦ (measurable_apply_entry y i j).comp (measurable_coeffField ν l))
    (fun ω ↦ coeffField_isUniformlyElliptic hν l ω (rotCube_isDomain hR x l).2.1) hs hσ

/-- `‖(1+T)² T‖_{L^m} ≤ (1+a)² a` if `T ≥ 0` and `‖T‖_{L^{3m}} ≤ a`. -/
theorem transferHolder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : AEStronglyMeasurable T μ) (hT0 : ∀ ω, 0 ≤ T ω)
    {m a : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a)
    (h : eLpNorm T (ENNReal.ofReal (3 * m)) μ ≤ ENNReal.ofReal a) :
    eLpNorm (fun ω ↦ (1 + T ω) ^ 2 * T ω) (ENNReal.ofReal m) μ ≤
      ENNReal.ofReal ((1 + a) ^ 2 * a) := by
  have hm1 : 1 ≤ ENNReal.ofReal m := ENNReal.one_le_ofReal.2 hm
  have hpow : ∀ k : ℕ, 0 < k → k ≤ 3 →
      eLpNorm (fun ω ↦ T ω ^ k) (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (a ^ k) := by
    intro k hk hk3
    have heq : (fun ω ↦ T ω ^ k) = fun ω ↦ ‖T ω‖ ^ (k : ℝ) := funext fun ω ↦ by
      rw [Real.norm_of_nonneg (hT0 ω), Real.rpow_natCast]
    rw [heq, eLpNorm_norm_rpow T hT (Nat.cast_pos.2 hk), ENNReal.rpow_natCast,
      ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (zero_le_one.trans hm)]
    refine pow_le_pow_left' ((eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal ?_)).trans h) k
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk3) (zero_le_one.trans hm)
  have heq : (fun ω ↦ (1 + T ω) ^ 2 * T ω) =
      (fun ω ↦ T ω ^ 1) + ((fun ω ↦ T ω ^ 2) + (fun ω ↦ T ω ^ 2)) + fun ω ↦ T ω ^ 3 :=
    funext fun ω ↦ by simp only [Pi.add_apply]; ring
  have hsum : (1 + a) ^ 2 * a = a ^ 1 + (a ^ 2 + a ^ 2) + a ^ 3 := by ring
  rw [heq, hsum, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_add_le hm1).trans (add_le_add ((eLpNorm_add_le hm1).trans
    (add_le_add (hpow 1 one_pos (by norm_num)) ((eLpNorm_add_le hm1).trans
      (add_le_add (hpow 2 two_pos (by norm_num)) (hpow 2 two_pos (by norm_num))))))
    (hpow 3 three_pos le_rfl))

/-- `(1+a)² a ≤ (1+K)² K e³ √(pγ) e^{x²}` if `a = K √(pγ) (1+x)` and `pγ ≤ 1`. -/
private theorem transferProfile {K y x : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 ≤ x) :
    (1 + K * y * (1 + x)) ^ 2 * (K * y * (1 + x)) ≤
      (1 + K) ^ 2 * K * Real.exp 3 * (y * Real.exp (x ^ 2)) := by
  have h1 : 1 + K * y * (1 + x) ≤ (1 + K) * (1 + x) := by
    have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK hy1)
      (add_nonneg zero_le_one hx)
    nlinarith only [this, hx]
  have h2 : (1 + x) ^ 3 ≤ Real.exp 3 * Real.exp (x ^ 2) := by
    have h3 : (1 + x) ^ 3 ≤ Real.exp x ^ 3 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one hx)
        ((add_comm _ _).trans_le (Real.add_one_le_exp x)) 3
    refine h3.trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith only [sq_nonneg (2 * x - 3)]
  calc (1 + K * y * (1 + x)) ^ 2 * (K * y * (1 + x))
      ≤ ((1 + K) * (1 + x)) ^ 2 * (K * y * (1 + x)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
    _ = (1 + K) ^ 2 * K * y * (1 + x) ^ 3 := by ring
    _ ≤ (1 + K) ^ 2 * K * y * (Real.exp 3 * Real.exp (x ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Recover a linear moment-order budget from the original square-root range. -/
theorem transfer_mul_gamma_le_of_sqrt {D p γ : ℝ} (hγ : 0 ≤ γ) (hp₀ : 0 ≤ p)
    (hp : p * Real.sqrt γ ≤ 1) (hDγ : D * Real.sqrt γ ≤ 1) : D * (p * γ) ≤ 1 := by
  calc
    _ = (D * Real.sqrt γ) * (p * Real.sqrt γ) := by
      linear_combination -(D * p) * Real.mul_self_sqrt hγ
    _ ≤ 1 * 1 := mul_le_mul hDγ hp (by positivity) zero_le_one
    _ = _ := one_mul _

/-- The canonical-error quarter bound with the actual moment and profile budgets. -/
theorem eLpNorm_canonicalError_le_tProfile_of_budgets (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (s₀ : ℝ) (hs₀ : 0 < s₀) (qstar : ℝ) :
    ∃ Cfr Cmom γ₀ : ℝ, 1 ≤ Cfr ∧ 1 ≤ Cmom ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p * γ ≤ 1 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ Ct : ℝ, Cfr ≤ Ct → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ (F : Flavor) (s r m : ℝ), s₀ ≤ s → s ≤ 1 / 32 → 0 ≤ r → 1 ≤ m → m ≤ 8 * qstar * p →
        (3 * m) * (Cmom * γ) ≤ 1 →
        eLpNorm (canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r)
            (ENNReal.ofReal m) M.P.toMeasure ≤
          ENNReal.ofReal (1 / 4 * tProfile Ct p γ r) := by
  obtain ⟨Cdet, hCdet, N, hdet⟩ := canonicalError_le_poly d hd
  obtain ⟨Ch, γh, hCh, hγh, hhom⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨Cσ, γσ, -, hγσ, hsig⟩ := sigmaBar_root_bounds d hcstar
  obtain ⟨csg, hcsg, -, hshell⟩ := windowShellSum_gaussian d
  set Q := max qstar 1 with hQ
  have hQ1 : 1 ≤ Q := le_max_right _ _
  have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh
  set b := (Real.sqrt cstar)⁻¹ with hb
  have hb0 : 0 ≤ b := inv_nonneg.2 (Real.sqrt_nonneg _)
  set t := (Real.sqrt csg)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hcsg)
  set K₁ := Real.sqrt 2 * (N * (Ch * s₀⁻¹ * Real.sqrt (24 * Q))) +
    2 * b * (2 * Real.sqrt (24 * Q) * t) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K := K₁ + 2 * b with hK
  have hK0 : 0 ≤ K := by positivity
  set C' := Cdet * s₀⁻¹ * ((1 + K) ^ 2 * K * Real.exp 3) with hC'
  set γ₀ := min (min (1 / 256) γh) (min γσ (s₀ / 8))
  have hγ₀0 : 0 < γ₀ := lt_min (lt_min (by norm_num) hγh.1)
    (lt_min hγσ (by positivity))
  have hγ₀256 : γ₀ ≤ 1 / 256 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨max 1 (4 * C'), Ch, γ₀, le_max_left _ _, hCh, ⟨hγ₀0, hγ₀256⟩, ?_⟩
  intro γ p hγ hγle hp hpγ M hM hrot Ct hCt w cW hcW F s r m hs hs' hr hm hmp hmom
  have hM' := hM
  obtain ⟨hMγ, hMc, -⟩ := hM'
  have hγh' : γ ≤ γh := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγσ' : γ ≤ γσ := hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγs : γ ≤ s₀ / 8 := hγle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs0 : 0 < s := hs₀.trans_le hs
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set μ := M.P.toMeasure with hμ
  set σ : ℝ := (Annealed.sigmaBar M w.scale : ℝ) with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M w.scale).2
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hmQ : 3 * m ≤ 24 * Q * p := by
    have := mul_le_mul_of_nonneg_right (le_max_left qstar 1) hp0.le
    rw [← hQ] at this
    linarith only [hmp, this]
  have h3m : 1 ≤ 3 * m := by linarith only [hm]
  have hq1 : 1 ≤ ENNReal.ofReal (3 * m) := ENNReal.one_le_ofReal.2 h3m
  have hq0 : ENNReal.ofReal (3 * m) ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqt : (ENNReal.ofReal (3 * m)).toReal = 3 * m := ENNReal.toReal_ofReal (by positivity)
  -- the admissible exponent of the error moments
  have hqB : 3 * m ≤ (Ch * γ)⁻¹ := by
    rwa [← one_div, le_div_iff₀ (mul_pos hCh0 hγ)]
  have hsqrt : Real.sqrt (3 * m) ≤ Real.sqrt (24 * Q) * Real.sqrt p := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hmQ
  obtain ⟨Tc, hTc, -, hpoint⟩ := hdet M.nu M.nu_pos M.gamma
    (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w hσ cW hcW F s r hs0 hs' hr
  -- the errors of the cubes of scale `l`
  set E : Vec d → (ℤ → ShellField d) → ℝ := fun y ω ↦
    homogErrorS s (w.rot : Mat d) y w.scale (coeffField M.nu w.scale ω).toFun σ with hE
  have hEm : ∀ y, AEStronglyMeasurable (E y) μ := fun y ↦
    (transferMeasurable_error M.nu_pos w.rot.2 y w.scale hs0 hσ).aestronglyMeasurable
  have hE0 : ∀ y ω, 0 ≤ E y ω := fun y ω ↦ homogErrorS_nonneg hs0 ..
  set e := Ch * s₀⁻¹ * Real.sqrt (24 * Q) * (Real.sqrt p * Real.sqrt γ) with he
  have hEn : ∀ y, eLpNorm (E y) (ENNReal.ofReal (3 * m)) μ ≤ ENNReal.ofReal e := by
    intro y
    have hsI : s ∈ Set.Icc (8 * γ) 1 :=
      ⟨by linarith only [hγs, hs], hs'.trans (by norm_num)⟩
    have h := (hhom γ M hM hrot hγh' w.scale s hsI (w.rot : Mat d) w.rot.2 y).2 (3 * m) h3m hqB
    rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top (hEm y), hqt, eLpNorm'_eq_lintegral_enorm]
    simp only [Real.enorm_of_nonneg (hE0 y _)]
    refine (ENNReal.rpow_le_rpow h (by positivity)).trans ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity : (3 * m : ℝ) ≠ 0),
      ENNReal.rpow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [he, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * m)]
    calc Ch * s⁻¹ * (Real.sqrt (3 * m) * Real.sqrt γ)
        ≤ Ch * s₀⁻¹ * (Real.sqrt (24 * Q) * Real.sqrt p * Real.sqrt γ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hs₀ hs) hCh0.le)
            (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)) (by positivity)
            (by positivity)
      _ = _ := by ring
  -- the shells between the scale and the field cutoff
  set Z : (ℤ → ShellField d) → ℝ := fun ω ↦
    windowShellSum M.gamma (F.cutoff w.scale cW) w ω with hZ
  have hZm : AEStronglyMeasurable Z μ :=
    (measurable_windowShellSum M.gamma (w := w) (ω := id) fun k _ ↦
      (measurable_windowShellSize M.gamma k w).comp (measurable_pi_apply k)).aestronglyMeasurable
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω ↦ windowShellSum_nonneg _ _ _ _
  set z := 2 * Real.sqrt (24 * Q) * t * Real.sqrt p with hz
  have hZn : eLpNorm Z (ENNReal.ofReal (3 * m)) μ ≤ ENNReal.ofReal z := by
    have hψ : SubGaussian.psi2Norm Z μ ≤ ENNReal.ofReal t := by
      refine SubGaussian.psi2Norm_le_of_lintegral_le ht0 ?_
      refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_)
        ((hshell M w).2 (F.cutoff w.scale cW)).1
      rw [Real.norm_of_nonneg (hZ0 ω), ht, inv_pow, Real.sq_sqrt hcsg.le, div_inv_eq_mul,
        mul_comm]
    rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hZm, hqt]
    refine (SubGaussian.eLpNorm'_le_psi2Norm h3m).trans
      ((mul_le_mul_right hψ _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hz]
    calc 2 * Real.sqrt (3 * m) * t ≤ 2 * (Real.sqrt (24 * Q) * Real.sqrt p) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt zero_le_two) ht0.le
      _ = _ := by ring
  -- the sum `T = E_∘ + B`
  set β := σ⁻¹ * (3 : ℝ) ^ (M.gamma * (w.scale : ℝ)) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (inv_nonneg.2 hσ.le) (Real.rpow_nonneg zero_le_three _)
  have hβb : β ≤ 2 * b * Real.sqrt γ :=
    hMγ ▸ (hsig M hMc (hMγ.symm ▸ hγσ') w.scale w.scale le_rfl).1
  set X : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.sqrt 2 * ∑ y ∈ Tc, E y ω with hX
  set B : (ℤ → ShellField d) → ℝ := fun ω ↦ β * (r + Z ω) with hB
  set T : (ℤ → ShellField d) → ℝ := fun ω ↦ X ω + B ω with hT
  have hXeq : X = Real.sqrt 2 • ∑ y ∈ Tc, E y := funext fun ω ↦ by
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hBeq : B = (fun _ ↦ β * r) + β • Z := funext fun ω ↦ mul_add _ _ _
  have hXm : AEStronglyMeasurable X μ :=
    hXeq ▸ (Finset.aestronglyMeasurable_sum _ fun y _ ↦ hEm y).const_smul _
  have hBm : AEStronglyMeasurable B μ :=
    hBeq ▸ aestronglyMeasurable_const.add (hZm.const_smul _)
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω ↦ add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun y _ ↦ hE0 y ω))
    (mul_nonneg hβ0 (add_nonneg hr (hZ0 ω)))
  have he0 : 0 ≤ e := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hXn : eLpNorm X (ENNReal.ofReal (3 * m)) μ ≤
      ENNReal.ofReal (Real.sqrt 2 * (N * e)) := by
    rw [hXeq, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.enorm_of_nonneg (Real.sqrt_nonneg 2)]
    refine eLpNorm_const_smul_le.trans (mul_le_mul_right ((eLpNorm_sum_le hq1).trans
      ((Finset.sum_le_sum fun y _ ↦ hEn y).trans ?_)) _)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.2 hTc) _
  have hBn : eLpNorm B (ENNReal.ofReal (3 * m)) μ ≤ ENNReal.ofReal (β * r + β * z) := by
    rw [hBeq, ENNReal.ofReal_add (mul_nonneg hβ0 hr) (mul_nonneg hβ0 hz0)]
    refine (eLpNorm_add_le hq1).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
        mul_one, Real.enorm_of_nonneg (mul_nonneg hβ0 hr)]
    · rw [ENNReal.ofReal_mul hβ0, ← Real.enorm_of_nonneg hβ0]
      exact eLpNorm_const_smul_le.trans (mul_le_mul_right hZn _)
  set x := r / Real.sqrt p with hx
  have hx0 : 0 ≤ x := div_nonneg hr (Real.sqrt_nonneg _)
  set y := Real.sqrt (p * γ) with hy
  have hyy : y = Real.sqrt p * Real.sqrt γ := Real.sqrt_mul hp0.le _
  have hy1 : y ≤ 1 := Real.sqrt_le_one.2 hpγ
  have hTn : eLpNorm T (ENNReal.ofReal (3 * m)) μ ≤ ENNReal.ofReal (K * y * (1 + x)) := by
    refine (eLpNorm_add_le hq1).trans ((add_le_add hXn hBn).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg N) he0)) (add_nonneg (mul_nonneg hβ0 hr)
      (mul_nonneg hβ0 hz0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxy : y * x = Real.sqrt γ * r := by
      have := (Real.sqrt_pos.2 hp0).ne'
      rw [hyy, hx]
      field_simp
    have h1 : Real.sqrt 2 * (N * e) + β * z ≤ K₁ * y := by
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hβb hz0)).trans_eq ?_
      rw [hK₁, he, hz, hyy]
      ring
    have h2 : β * r ≤ 2 * b * (y * x) := by
      refine (mul_le_mul_of_nonneg_right hβb hr).trans_eq ?_
      rw [hxy, mul_assoc]
    have h3 : 0 ≤ K₁ * (y * x) := mul_nonneg hK₁0 (mul_nonneg (Real.sqrt_nonneg _) hx0)
    have h4 : 0 ≤ 2 * b * y := mul_nonneg (mul_nonneg zero_le_two hb0) (Real.sqrt_nonneg _)
    rw [hK]
    linear_combination h1 + h2 + h3 + h4
  -- conclusion
  set f := canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r with hf
  have hfm : AEStronglyMeasurable f μ := by
    have h : Measurable[completedSigma M] f :=
      (measurable_canonicalError M M.nu_pos M.gamma w hσ hcW F s r).mono
        (sigmaLE_le_completedSigma M _ _) le_rfl
    exact (NullMeasurable.aemeasurable (μ := μ) h).aestronglyMeasurable
  set A := Cdet * s⁻¹ with hA
  have hA0 : 0 ≤ A := mul_nonneg hCdet.le (inv_nonneg.2 hs0.le)
  have hfg : ∀ ω, f ω ≤ ‖(A • fun ω ↦ (1 + T ω) ^ 2 * T ω) ω‖ₑ := by
    intro ω
    refine (hpoint ω (X ω) (B ω) le_rfl le_rfl).trans_eq ?_
    rw [Pi.smul_apply, smul_eq_mul,
      Real.enorm_of_nonneg (mul_nonneg hA0 (mul_nonneg (sq_nonneg _) (hT0 ω))), hA, hT]
    congr 1
    ring
  have hTm : AEStronglyMeasurable T μ := hXm.add hBm
  refine (eLpNorm_mono_enorm_ae hfm (Filter.Eventually.of_forall hfg)).trans
    (eLpNorm_const_smul_le.trans ?_)
  have ha0 : 0 ≤ K * y * (1 + x) :=
    mul_nonneg (mul_nonneg hK0 (Real.sqrt_nonneg _)) (add_nonneg zero_le_one hx0)
  refine (mul_le_mul_right (transferHolder hTm hT0 hm ha0 hTn) _).trans ?_
  rw [Real.enorm_of_nonneg hA0, ← ENNReal.ofReal_mul hA0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx2 : x ^ 2 = r ^ 2 / p := by rw [hx, div_pow, Real.sq_sqrt hp0.le]
  have hC'Ct : 4 * C' ≤ Ct := (le_max_right _ _).trans hCt
  have hprof : 0 ≤ y * Real.exp (r ^ 2 / p) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hAs : A ≤ Cdet * s₀⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hs₀ hs) hCdet.le
  calc A * ((1 + K * y * (1 + x)) ^ 2 * (K * y * (1 + x)))
      ≤ Cdet * s₀⁻¹ * ((1 + K) ^ 2 * K * Real.exp 3 * (y * Real.exp (x ^ 2))) :=
        mul_le_mul hAs (transferProfile hK0 (Real.sqrt_nonneg _) hy1 hx0)
          (mul_nonneg (sq_nonneg _) ha0) (mul_nonneg hCdet.le (inv_nonneg.2 hs₀.le))
    _ = C' * (y * Real.exp (r ^ 2 / p)) := by rw [hC', hx2]; ring
    _ ≤ 1 / 4 * Ct * (y * Real.exp (r ^ 2 / p)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC'Ct]) hprof
    _ = 1 / 4 * tProfile Ct p γ r := by rw [tProfile, ← hy]; ring

/-- The range of orders gives both the profile and the cubic moment budgets after the amplitude
threshold is reduced. -/
theorem exists_transfer_profile_budget_threshold {κ Cmom qstar γ₀ : ℝ} (hκ : 2 / 3 < κ)
    (hCmom : 1 ≤ Cmom) (hγ₀ : γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256)) :
    ∃ γ₁ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {c γ p : ℝ}, c ≤ 1 → (γ, p) ∈ pressureRange κ c γ₁ →
        γ ≤ γ₀ ∧ p * γ ≤ 1 ∧ ∀ {m : ℝ}, m ≤ 8 * qstar * p → (3 * m) * (Cmom * γ) ≤ 1 := by
  let D := 24 * max qstar 1 * Cmom
  have hD : 0 < D := by
    have := le_max_right qstar (1 : ℝ)
    dsimp only [D]
    positivity
  refine ⟨min γ₀ (D⁻¹ ^ 2), ⟨lt_min hγ₀.1 (by positivity),
    (min_le_left _ _).trans hγ₀.2⟩, ?_⟩
  intro c γ p hc hr
  have hp : 1 ≤ p := hr.2.2.1
  have hγ : 0 < γ := hr.1
  have hps := transferRange_of_one_le (by linarith only [hκ]) hc
    ((min_le_left _ _).trans_lt (hγ₀.2.trans_lt (by norm_num))) hr
  have hγD := (Real.sqrt_le_left (inv_nonneg.2 hD.le)).2 (hr.2.1.trans (min_le_right _ _))
  have hDγ : D * Real.sqrt γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγD hD.le).trans_eq (mul_inv_cancel₀ hD.ne')
  have hγ1 : γ ≤ 1 := hr.2.1.trans ((min_le_left _ _).trans (hγ₀.2.trans (by norm_num)))
  have hpγ : p * γ ≤ 1 := by
    simpa only [one_mul] using transfer_mul_gamma_le_of_sqrt (D := 1) hγ.le
      (zero_le_one.trans hp) hps (by simpa only [one_mul] using Real.sqrt_le_one.2 hγ1)
  refine ⟨hr.2.1.trans (min_le_left _ _), hpγ, fun {m} hmp ↦ ?_⟩
  calc
    _ ≤ (8 * max qstar 1 * p) * (3 * (Cmom * γ)) := by
      rw [mul_comm (3 : ℝ) m, mul_assoc]
      gcongr
      exact hmp.trans (by gcongr; exact le_max_left _ _)
    _ = D * (p * γ) := by dsimp only [D]; ring
    _ ≤ 1 := transfer_mul_gamma_le_of_sqrt hγ.le (zero_le_one.trans hp) hps hDγ

/-- **AZ `l.wt.transfer`(a)**: `‖𝔈^{◇,s}_w(𝔯)‖_{L^m} ≤ ¼ 𝔱_𝔯`. Stated for every `s ∈ [s₀, 1/32]`,
every radius `𝔯 ≥ 0` and every cutoff `c_w ≥ l`. -/
theorem eLpNorm_canonicalError_le_tProfile (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (s₀ : ℝ) (hs₀ : 0 < s₀) (qstar : ℝ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ c γ p : ℝ, c ≤ 1 → (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ Ct : ℝ, Cfr ≤ Ct → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ (F : Flavor) (s r m : ℝ), s₀ ≤ s → s ≤ 1 / 32 → 0 ≤ r → 1 ≤ m → m ≤ 8 * qstar * p →
        eLpNorm (canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r)
            (ENNReal.ofReal m) M.P.toMeasure ≤
          ENNReal.ofReal (1 / 4 * tProfile Ct p γ r) := by
  obtain ⟨Cfr, Cmom, γ₀, hCfr, hCmom, hγ₀, H⟩ :=
    eLpNorm_canonicalError_le_tProfile_of_budgets d hd cstar hcstar s₀ hs₀ qstar
  obtain ⟨γ₁, hγ₁, hnumerics⟩ := exists_transfer_profile_budget_threshold (qstar := qstar) hκ hCmom hγ₀
  refine ⟨Cfr, γ₁, hCfr, hγ₁, ?_⟩
  intro c γ p hc hr M hM hrot Ct hCt w cW hcW F s r m hs hs' hrad hm hmp
  obtain ⟨hγ, hpg, hmoment⟩ := hnumerics hc (admissibleRange_subset_pressureRange _ _ _ hr)
  exact H γ p hr.1 hγ (one_le_two.trans hr.2.2.1) hpg M hM hrot Ct hCt w cW hcW
    F s r m hs hs' hrad hm hmp (hmoment hmp)

end AnomalousScaling.Weighted
