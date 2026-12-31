module

public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import AnomalousScaling.Frozen.Defs.sigmaBar
import QuenchedIntermittency.Ext.UpdB.OrderActive.Amplitude
import QuenchedIntermittency.Ext.UpdB.OrderActive.Concentration
import QuenchedIntermittency.Ext.UpdB.OrderActive.Directional
import QuenchedIntermittency.Ext.UpdB.OrderActive.Integration
import QuenchedIntermittency.Ext.UpdB.OrderActive.Profile
import QuenchedIntermittency.Window.Lower.Net.Slopes
import Mathlib.Data.Int.Interval

/-! # The active matrix moment of a block

Section 11, Step 5a, `sections/12-order.tex:123–143`. The net cost is fixed before the block length.
Its linear error is paid for using concentration, while the allowable intensity absorbs the
quadratic error.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal

namespace QuenchedIntermittency.OrderActive

/-- Step 5a (`12-order.tex:130–143`). The active block has norm at least one almost surely, and its
inflated moment at order `lam * γ ^ (-(1/2 : ℝ))` grows at most at the prescribed profile rate. The
constants precede the block length; the intensity cutoff follows it and is uniform in the model. -/
theorem activeBlock_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (Λ₀ Λ₁ ε' : ℝ)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hε' : 0 < ε') (_hε₁ : ε' < 1 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ η C : ℝ, η ∈ Set.Ioc 0 (1 / 4) ∧ 1 ≤ C ∧
      ∀ L : ℕ, 1 ≤ L → ∃ γop : ℝ, 0 < γop ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γop →
          ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
            (r : ℤ) (x : Vec d) (lam : ℝ), lam ∈ Set.Icc Λ₀ Λ₁ →
          let ρ := ShellField.zeroShellLaw M.P
          have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
          let p := lam * γ ^ (-(1 / 2 : ℝ))
          let F (ω : ℤ → ShellField d) := matrixOperatorNorm (1 + (sigmaBar M r)⁻¹ •
            ∑ k ∈ Finset.Ioc r (r + (L : ℤ)), oneShellStationary x (ω k))
          (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ F ω) ∧
            (∫⁻ ω, ENNReal.ofReal (F ω ^ ((1 + η) * p)) ∂M.P.toMeasure) ^ (1 / (1 + η)) ≤
              ENNReal.ofReal (C * (3 : ℝ) ^ ((1 + ε') * strainProfile cstar ρ hρ lam * L)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have h₃ : (0 : ℝ) < 3 := by norm_num
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hΛ₁ := hΛ₀.trans_le hΛ
  have hεhalf : 0 < ε' / 2 := by positivity
  obtain ⟨U₀, τ, hU₀, hτ, _, hprofile⟩ := exists_activeProfile_orderSlack hd cstar hcstar hΛ₀ hΛ hεhalf
  let s := min (1 / 4) (τ / 8)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs₁ : s ≤ 1 / 4 := min_le_left _ _
  have hs₈ : 8 * s ≤ τ := by
    have := min_le_right (1 / 4 : ℝ) (τ / 8)
    linarith only [this]
  have hsv : (1 + s) ^ 3 ≤ 1 + τ := by
    have h₁ : s ^ 2 ≤ s := by nlinarith only [mul_nonneg hs.le (show 0 ≤ 1 - s by linarith)]
    have h₂ : s ^ 3 ≤ s := by
      calc
        s ^ 3 = s ^ 2 * s := by ring
        _ ≤ s * s := mul_le_mul_of_nonneg_right h₁ hs.le
        _ ≤ s := by simpa only [pow_two] using h₁
    nlinarith only [h₁, h₂, hs₈, hs.le]
  let q := 1 + s
  let Q := Real.conjExponent q
  have hq : 1 < q := by dsimp only [q]; linarith
  have hq₂ : q ≤ 2 := by dsimp only [q]; linarith
  have hH : q.HolderConjugate Q := Real.HolderConjugate.conjExponent hq
  have hQ : 0 < Q := hH.symm.pos
  obtain ⟨C, hC, hConc⟩ := exists_activeMatrix_psi2Norm_le d
  let D := 2 * C / Real.sqrt cstar
  have hD : 0 < D := div_pos (by positivity) (Real.sqrt_pos.2 hcstar.1)
  let a := (ε' / 2) * U₀ * Real.log 3
  have ha : 0 < a := mul_pos (mul_pos hεhalf hU₀) hlog
  let δ := Real.sqrt (a / 2) / (2 * Q * Λ₁ * D)
  have hδ : 0 < δ := div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have hδeq : 2 * (δ * (2 * Q * Λ₁ * D)) ^ 2 = a := by
    dsimp only [δ]
    rw [div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨N, hN, hnet⟩ := qiwinlowA_exists_net d hδ
  let Cnet := max 1 (2 * (N.card : ℝ))
  have hCnet : 1 ≤ Cnet := le_max_left _ _
  refine ⟨s, Cnet, ⟨hs, hs₁⟩, hCnet, fun L hL ↦ ?_⟩
  have hL₀ : 0 < (L : ℝ) := Nat.cast_pos.2 hL
  obtain ⟨g, hg, hamp⟩ := exists_activeShell_amplitude_le (d := d) hcstar.1 hs (by linarith) L hL
  let b₀ := 2 * Q * Λ₁ * D ^ 2 * (L : ℝ)
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  let g₀ := min (1 / 4) (min g ((1 / b₀) ^ 2))
  refine ⟨g₀, lt_min (by norm_num) (lt_min hg (by positivity)), ?_⟩
  intro γ hγ hγop M hM hRot r x lam hlam
  let μ := M.P.toMeasure
  let ρ := ShellField.zeroShellLaw M.P
  let hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
  let U := strainProfile cstar ρ hρ lam
  have hγ₁ : γ ≤ 1 / 4 := hγop.trans (min_le_left _ _)
  have hγg : γ ≤ g := (hγop.trans (min_le_right _ _)).trans (min_le_left _ _)
  obtain ⟨hU, hUp⟩ := hprofile γ hγ hγ₁ M hM hRot lam hlam
  have hU₁ : 0 ≤ U := hU₀.le.trans hU
  have hlam₀ := hΛ₀.trans_le hlam.1
  let p := lam * γ ^ (-(1 / 2 : ℝ))
  have hgroot : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hp_eq : p = lam / Real.sqrt γ := by
    dsimp only [p]
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  let P := q * p
  have hP : 0 < P := mul_pos hH.pos (by rw [hp_eq]; positivity)
  have hPs : P * Real.sqrt γ = q * lam := by
    dsimp only [P]
    rw [hp_eq, mul_assoc, div_mul_cancel₀ _ hgroot.ne']
  let I := Finset.Ioc r (r + (L : ℤ))
  have hI : I.card = L := by simp [I, Int.card_Ioc]
  let f : ℤ → ℝ := fun _ ↦ (sigmaBar M r)⁻¹
  have hf : 0 < (sigmaBar M r)⁻¹ := inv_pos.mpr (Annealed.sigmaBar M r).2
  let T (ω : ℤ → ShellField d) := ∑ k ∈ I, f k • oneShellStationary x (ω k)
  let W (ω : ℤ → ShellField d) := matrixOperatorNorm (T ω)
  let F (ω : ℤ → ShellField d) := matrixOperatorNorm (1 + T ω)
  have hT : Measurable T := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [T, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum I fun k _ ↦
      ((measurable_oneShellStationary_apply x i j).comp (measurable_pi_apply k)).const_mul _
  have hW : Measurable W := ShellField.continuous_matrixOperatorNorm.measurable.comp hT
  have hFdef : ∀ ω : ℤ → ShellField d, (sigmaBar M r)⁻¹ •
      ∑ k ∈ I, oneShellStationary x (ω k) = T ω := fun _ ↦ Finset.smul_sum
  let F' (ω : ℤ → ShellField d) := matrixOperatorNorm (1 + (sigmaBar M r)⁻¹ •
    ∑ k ∈ I, oneShellStationary x (ω k))
  change (∀ᵐ ω ∂μ, 1 ≤ F' ω) ∧
    (∫⁻ ω, ENNReal.ofReal (F' ω ^ P) ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (Cnet * (3 : ℝ) ^ ((1 + ε') * U * (L : ℝ)))
  rw [show F' = F from funext fun ω ↦ congrArg (fun A : Mat d ↦ matrixOperatorNorm (1 + A)) (hFdef ω)]
  constructor
  · have htrace : ∀ᵐ ω ∂μ, ∀ k : ℤ, Matrix.trace (oneShellStationary x (ω k)) = 0 :=
      ae_all_iff.2 (fun k ↦ ae_trace_oneShellStationary M γ cstar hM k x)
    filter_upwards [htrace] with ω hω
    exact one_le_activeMatrix_norm (T ω) (by simp only [T, Matrix.trace_sum, Matrix.trace_smul,
      hω, smul_zero, Finset.sum_const_zero])
  have ham (k : ℤ) (hk : k ∈ I) :
      f k * (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))) ≤ q * Real.sqrt γ :=
    hamp γ hγ hγg M hM r k (Finset.mem_Ioc.1 hk).2
  have ham' (k : ℤ) (hk : k ∈ I) : f k * (3 : ℝ) ^ (γ * (k : ℝ)) ≤
      2 * Real.sqrt γ / Real.sqrt cstar := by
    have h := (ham k hk).trans (mul_le_mul_of_nonneg_right hq₂ hgroot.le)
    apply (le_div_iff₀ (Real.sqrt_pos.2 hcstar.1)).2
    simpa only [mul_comm (Real.sqrt cstar), ← mul_assoc] using h
  let b := D * (Real.sqrt (L : ℝ) * Real.sqrt γ)
  have hsqrtL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL₀
  have hb : 0 < b := mul_pos hD (mul_pos hsqrtL hgroot)
  have hψ : psi2Norm W μ ≤ ENNReal.ofReal b := by
    refine (hConc M γ cstar hM I f x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnon (k : ℤ) : 0 ≤ f k * (3 : ℝ) ^ (γ * (k : ℝ)) :=
      mul_nonneg hf.le (Real.rpow_nonneg h₃.le _)
    have hsum : ∑ k ∈ I, (f k * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 ≤
        (Real.sqrt (L : ℝ) * (2 * Real.sqrt γ / Real.sqrt cstar)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hL₀.le, ← hI]
      exact (Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (hnon k) (ham' k hk) 2).trans_eq
        (by simp [nsmul_eq_mul])
    refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsum).trans_eq
      (Real.sqrt_sq (by positivity))) hC.le).trans_eq ?_
    dsimp only [b, D]
    ring
  have hPb : P * b ≤ 2 * Λ₁ * D * Real.sqrt (L : ℝ) := by
    have h := mul_le_mul hq₂ hlam.2 hlam₀.le (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ = (P * Real.sqrt γ) * (D * Real.sqrt (L : ℝ)) := by dsimp only [b]; ring
      _ ≤ _ := by
        rw [hPs, show 2 * Λ₁ * D * Real.sqrt (L : ℝ) =
          (2 * Λ₁) * (D * Real.sqrt (L : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right h (by positivity)
  have hsmall : Q * P * b ^ 2 ≤ 1 := by
    have hγs : Real.sqrt γ ≤ 1 / b₀ := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, (hγop.trans (min_le_right _ _)).trans (min_le_right _ _)⟩
    have hh : b₀ * Real.sqrt γ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hb₀).1 hγs
    calc
      _ = Q * (P * b) * b := by ring
      _ ≤ Q * (2 * Λ₁ * D * Real.sqrt (L : ℝ)) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPb hQ.le) hb.le
      _ = b₀ * Real.sqrt γ := by
        dsimp only [b, b₀]
        calc
          _ = 2 * Q * Λ₁ * D ^ 2 * (Real.sqrt (L : ℝ)) ^ 2 * Real.sqrt γ := by ring
          _ = _ := by rw [Real.sq_sqrt hL₀.le]
      _ ≤ _ := hh
  let B := 2 * (3 : ℝ) ^ ((ε' / 2) * U₀ * (L : ℝ))
  have hB : 1 ≤ B := by
    have h : 1 ≤ (3 : ℝ) ^ ((ε' / 2) * U₀ * (L : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    dsimp only [B]
    linarith only [h]
  have hYQ : (∫⁻ ω, ENNReal.ofReal (Real.exp ((Q * P) * (2 * δ * W ω + W ω ^ 2 / 2))) ∂μ) ≤ ENNReal.ofReal B := by
    refine (lintegral_exp_activeNet_error_le hW hb hψ hsmall).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.rpow_def_of_pos h₃, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPb hQ.le) hδ.le
    have hl : 0 ≤ δ * (Q * P * b) := by positivity
    have h' : δ * (Q * P * b) ≤ (δ * (2 * Q * Λ₁ * D)) * Real.sqrt (L : ℝ) := by
      convert h using 1 <;> ring
    calc
      _ ≤ 2 * ((δ * (2 * Q * Λ₁ * D)) * Real.sqrt (L : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h' 2) (by norm_num)
      _ = a * (L : ℝ) := by rw [mul_pow, ← mul_assoc, hδeq, Real.sq_sqrt hL₀.le]
      _ = _ := by dsimp only [a]; ring
  let A := (3 : ℝ) ^ ((1 + ε' / 2) * U * (L : ℝ))
  have hA : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  have hXq (v : Vec d) (hv : v ∈ N) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((q * P) * vecDot v (matVecMul (T ω) v))) ∂μ) ≤
        ENNReal.ofReal A := by
    rw [lintegral_exp_activeMatrix_quadratic M γ cstar hM hRot hρ I f x v (hN v hv) (q * P)]
    have hwt (k : ℤ) (hk : k ∈ I) :
        (q * P) * f k * (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))) ∈
          Set.Icc 0 ((1 + τ) * lam) := by
      constructor
      · have : 0 < f k := hf
        positivity
      calc
        _ ≤ (q * P) * (q * Real.sqrt γ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ham k hk) (by positivity)
        _ = q ^ 3 * lam := by rw [show (q * P) * (q * Real.sqrt γ) =
              q ^ 2 * (P * Real.sqrt γ) by ring, hPs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsv hlam₀.le
    refine (Finset.prod_le_prod fun k hk ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hUp _ (hwt k hk)))).trans_eq ?_
    rw [Finset.prod_const, hI, ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul h₃.le]
  have hInt : (∫⁻ ω, ENNReal.ofReal (F ω ^ P) ∂μ) ≤
      ENNReal.ofReal (Cnet * (3 : ℝ) ^ ((1 + ε') * U * (L : ℝ))) := by
    refine (lintegral_activeMatrix_rpow_le T hT N hP hH hA hB
      (fun v hv ↦ by
        obtain ⟨u, hu, hd'⟩ := hnet v hv
        exact ⟨u, hu, hN u hu, hd'⟩) hXq hYQ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp only [A, B]
    calc
      _ = (2 * (N.card : ℝ)) *
          ((3 : ℝ) ^ ((1 + ε' / 2) * U * (L : ℝ)) * (3 : ℝ) ^ ((ε' / 2) * U₀ * (L : ℝ))) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add h₃]
        refine mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (Real.rpow_nonneg h₃.le _) (zero_le_one.trans hCnet)
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hεhalf.le) hL₀.le
        linarith only [h]
  have hbound : 1 ≤ Cnet * (3 : ℝ) ^ ((1 + ε') * U * (L : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hCnet (Real.one_le_rpow (by norm_num) (by positivity))
  exact (ENNReal.rpow_le_rpow hInt (by positivity)).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hbound)
      ((div_le_one hH.pos).2 hq.le)).trans_eq (ENNReal.rpow_one _))

end QuenchedIntermittency.OrderActive
