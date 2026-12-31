module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Invariance.Parameters.Defs
public import LagrangianIntermittency.Invariance.Resolvent.Compare
public import Mathlib.Probability.Distributions.Gaussian.Real
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Invariance.Erlang.Iterate
import LagrangianIntermittency.Invariance.Fixed.Brownian
import LagrangianIntermittency.Invariance.Fixed.Cells
import LagrangianIntermittency.Invariance.Fixed.Gamma
import LagrangianIntermittency.Invariance.Fixed.Numbers
import LagrangianIntermittency.Invariance.Parameters.Ratio
import LagrangianIntermittency.Invariance.Parameters.Thresholds

/-! # Proposition `p.clt`, Steps 2–5: `e.clt.explicit` on the good event

`sections/10-clt.tex:73-100`. For one sample `ω` which satisfies the defining conditions of the
event `𝒢(y)` (the exit estimate of Proposition `p.exit`(b) at the listed scales with `Ξ ≤ 3`, and
`ω ∈ Q(U_j, γ^{1/3})`), and `U_j = y + □_{n+K+j}`, the killed diffusion at the time `s τ_n` is
within `η₀(s)` of `√(2s) Z`, and it leaves `U_j` before `2 s₊ τ_n` with probability at most `ϑ`. No
probability on `ω` enters; the sign `−` is the sample `−ω`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open scoped ENNReal NNReal Pointwise BoundedContinuousFunction

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- **Proposition `p.clt`, Steps 2–5** (`e.clt.explicit`, 10:42–45 and 10:73–100). For
`γ ≤ γ₂`, `m ≥ n + 2K₀ + 8`, `j ∈ {0,1}`, `L = n + K + j` and every sample `ω ∈ Ω_♮` such that
* `ω ∈ Q(y + □_L, γ^{1/3})`;
* the exit estimate (`exit_estimate`(b)) holds at the scales `(n + k₀, L)` on `y + □_L` with
  `Ξ_L(y) ≤ 3`;
* the exit estimate holds at the scales `(n₁, n₁)` on `z + □_{n₁}` with `Ξ_{n₁}(z) ≤ 3` for
  every `z ∈ 3^{n₁−1}ℤ^d ∩ (y + □_L + □_{n₁})`, where `n − n₁ = ltpar_dn1 γ`;

one has, for every `x ∈ y + □̄_{L−1}`, every `s ∈ (0, s₊]` and every `ψ : ℝ^d → [−1,1]` with
Lipschitz constant at most one, `|𝔼^x_ω[ψ(3^{-n}(X_{sτ_n} − x)) 1_{sτ_n<T(y+□_L)}] −
𝔼ψ(√(2s) Z)| ≤ η₀(s)`, and `𝖯^x_ω[T(y + □_L) ≤ 2s₊τ_n] ≤ ϑ`. The sign `−` is obtained by
applying this to the sample `−ω`. -/
theorem llclt2_explicit (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {Creg : ℝ}
    (hCreg : 0 < Creg) {Cex cex : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hcex1 : cex ≤ 1)
    {sp : ℝ} (hsp : 0 < sp) :
    ∃ (γ₂ : ℝ) (K₀ : ℕ) (CA C : ℝ), 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 1 ≤ K₀ ∧ 0 < CA ∧ 1 ≤ C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₂ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ n m : ℤ, n + (2 * K₀ + 8 : ℕ) ≤ m → ∀ y : Vec d,
    ∀ ω : Cutoff.CutoffSample d, ω.1 ∈ OmegaReg d γ →
    ∀ (Ξ : ℤ → Vec d → ℝ) (j : ℕ), j ≤ 1 →
      let K : ℤ := ltpar_K γ (m - n)
      let L : ℤ := n + K + j
      let h : ℤ := n - ltpar_dn1 γ
      let τ : ℤ → ℝ := diffusiveTime M
      let P : Vec d → Measure (ContinuousPath (Vec d)) := fun x ↦
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure
      ω ∈ qEvent M Creg CA L y (γ ^ (1 / 3 : ℝ)) →
      Ξ L y ≤ 3 →
      (∀ t : ℝ, 0 < t → t ≤ τ (n + ltpar_k0 sp) →
        Cex * Ξ L y * t ≤ (3 : ℝ) ^ (2 * (L - (n + ltpar_k0 sp))) * τ (n + ltpar_k0 sp) →
        ∀ x ∈ closure (cube y (L - 1)),
          P x {p | ContinuousPath.exitTime (cube y L) p ≤ ENNReal.ofReal t} ≤
            ENNReal.ofReal (Real.exp (-(cex *
              ((3 : ℝ) ^ (2 * (L - (n + ltpar_k0 sp))) * τ (n + ltpar_k0 sp) / t))))) →
      (∀ z : Vec d, (∃ a : Fin d → ℤ, z = fun i ↦ (a i : ℝ) * 3 ^ (h - 1)) →
        z ∈ cube y L + cube (0 : Vec d) h →
        Ξ h z ≤ 3 ∧ ∀ t : ℝ, 0 < t → t ≤ τ h → Cex * Ξ h z * t ≤ (3 : ℝ) ^ (2 * (h - h)) * τ h →
          ∀ x ∈ closure (cube z (h - 1)),
            P x {p | ContinuousPath.exitTime (cube z h) p ≤ ENNReal.ofReal t} ≤
              ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (h - h)) * τ h / t))))) →
      ∀ x ∈ closure (cube y (L - 1)),
        (∀ s ∈ Set.Ioc (0 : ℝ) sp, ∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
          (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
          |(∫ w, Set.indicator
                {w : ContinuousPath (Vec d) | (((s * τ n).toNNReal : ℝ≥0) : ℝ≥0∞) <
                  ContinuousPath.exitTime (cube y L) w}
                (fun w ↦ ψ ((3 : ℝ) ^ (-n) • (w (s * τ n).toNNReal - x))) w ∂(P x)) -
              ∫ v, ψ (Real.sqrt (2 * s) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤
            ltpar_eta0 C cex sp γ K s) ∧
        P x {w | ContinuousPath.exitTime (cube y L) w ≤ ENNReal.ofReal (2 * sp * τ n)} ≤
          ENNReal.ofReal (ltpar_theta cex (ltpar_k0 sp) K) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γr, CA, Cr, hγr, hγr32, hCA, hCr, hres⟩ :=
    Resolvent.llres_compare d hd cstar hcstar Creg hCreg
  obtain ⟨Cd, hCd, hAZ⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ0, hγ0, hAZ'⟩ := hAZ cstar hcstar
  set Cρ : ℝ := Cd * cstar⁻¹ ^ 2 with hCρ
  have hCρ0 : 0 ≤ Cρ := mul_nonneg (zero_le_one.trans hCd) (sq_nonneg _)
  set gate : ℝ := Cd⁻¹ ^ 10 * cstar ^ 10 with hgate
  have hgate0 : 0 < gate := mul_pos (pow_pos (inv_pos.2 (zero_lt_one.trans_le hCd)) _)
    (pow_pos hcstar _)
  set γ₁ : ℝ := min (min γr γ0) (min gate (1 / 32)) with hγ₁
  have hγ₁0 : 0 < γ₁ := lt_min (lt_min hγr hγ0.1) (lt_min hgate0 (by norm_num))
  obtain ⟨γ₂, K₀, hγ₂0, hγ₂₁, hγ₂4, hK₀, hth⟩ :=
    ltpar_exists_thresholds hγ₁0 hsp 0 0 Cex (2 / 3 * (3 * Cρ + 12))
  set C : ℝ := 1 + 162 * Cr + 6 + 4 / cex + 6 * Real.sqrt d +
    2 * Real.sqrt d * (3 + 4 * (3 * Cρ + 12)) + 2 * d with hC
  have hC1 : 1 ≤ C := by
    have h1 : 0 ≤ 4 / cex := by positivity
    have h2 : 0 ≤ 2 * Real.sqrt d * (3 + 4 * (3 * Cρ + 12)) := by positivity
    have h3 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hC]; linarith
  refine ⟨γ₂, K₀, CA, C, hγ₂0, hγ₂₁.trans ((min_le_right _ _).trans (min_le_right _ _)), hK₀, hCA,
    hC1, ?_⟩
  intro γ hγ hγγ₂ M hM n m hnm y ω hω Ξ j hj K L h τ P hQ hΞ hexit hcells x hx
  have hγγ₁ : γ ≤ γ₁ := hγγ₂.trans hγ₂₁
  have hγ4 : γ ≤ 1 / 4 := hγγ₂.trans hγ₂4
  have hγ1 : γ ≤ 1 := hγ4.trans (by norm_num)
  obtain ⟨⟨-, hε4⟩, -, hk, hρ3, -, hceil, hKth⟩ := hth γ hγ.1 hγγ₂
  have hm : 2 * (K₀ : ℤ) + 8 ≤ m - n := by omega
  have hKK₀ : (K₀ : ℤ) ≤ K := ltpar_K_ge hceil hm
  have hK1 : K + 1 ≤ m - n - 3 := ltpar_K_add_one_le (by omega)
  have hKceil : K ≤ ⌈|Real.logb 3 γ| / 24⌉ := ltpar_K_le_ceil _
  have h9K : 3 * Cex ≤ (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) := (hKth K hKK₀).1
  have hL : L = n + K + j := rfl
  have hnL : n ≤ L := by omega
  have hLm : L ≤ m := by omega
  have hLn : L - n ≤ K + 1 := by omega
  -- the diffusivities
  set σ : ℤ → ℝ := fun l ↦ (Annealed.sigmaBar M l : ℝ) with hσdef
  have hσ (l : ℤ) : 0 < σ l := (Annealed.sigmaBar M l).2
  have hτ (l : ℤ) : τ l = (3 : ℝ) ^ (2 * l) / σ l := rfl
  have hτ0 (l : ℤ) : 0 < τ l := by rw [hτ]; exact div_pos (zpow_pos (by norm_num) _) (hσ l)
  have h9 (l : ℤ) : (3 : ℝ) ^ (2 * l) = 9 ^ l := by rw [zpow_mul]; norm_num
  have happrox := (hAZ' γ M hM).1 (hγγ₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmono := (hAZ' γ M hM).2 (hγγ₁.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsmall : (3 * Cρ + 12) * Real.sqrt γ * |Real.log γ| ≤ 1 / 2 := by
    have e : 2 / 3 * (3 * Cρ + 12) * Real.sqrt γ * |Real.log γ| =
        2 / 3 * ((3 * Cρ + 12) * Real.sqrt γ * |Real.log γ|) := by ring
    linarith
  have hratio : |σ L / σ n - 1| ≤ (3 * Cρ + 12) * Real.sqrt γ * |Real.log γ| :=
    ltpar_ratio_main (σ := σ) hγ.1 hγ4 hcstar hσ happrox hsmall hnL hLn hKceil
  have hratio2 : |σ L / σ n - 1| ≤ 1 / 2 := hratio.trans hsmall
  -- Step 2: the exit from `U_j`
  set th : ℝ := ltpar_theta cex (ltpar_k0 sp) K with hth_def
  have hth0 : 0 ≤ th := (Real.exp_pos _).le
  have hexitU : P x {w | ContinuousPath.exitTime (cube y L) w ≤ ENNReal.ofReal (2 * sp * τ n)} ≤
      ENNReal.ofReal th := by
    set t : ℝ := 2 * sp * τ n with ht
    have ht0 : 0 < t := mul_pos (mul_pos two_pos hsp) (hτ0 n)
    have htτ : t ≤ τ (n + ltpar_k0 sp) :=
      ltpar_two_sp_tau_le hσ hτ (fun l' l hl ↦ (hmono l' l hl).2.1) hγ4 n (ltpar_k0 sp)
        (ltpar_k0_spec hsp).1
    have he : (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) ≤ (3 : ℝ) ^ (2 * (L - (n + ltpar_k0 sp))) := by
      rw [h9]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hcond : Cex * Ξ L y * t ≤
        (3 : ℝ) ^ (2 * (L - (n + ltpar_k0 sp))) * τ (n + ltpar_k0 sp) := by
      have h1 : Cex * Ξ L y ≤ 3 * Cex :=
        (mul_le_mul_of_nonneg_left hΞ (zero_le_one.trans hCex)).trans_eq (mul_comm _ _)
      exact (mul_le_mul_of_nonneg_right (h1.trans (h9K.trans he)) ht0.le).trans
        (mul_le_mul_of_nonneg_left htτ (zpow_nonneg (by norm_num) _))
    refine (hexit t ht0 htτ hcond x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.exp_le_exp.2 ?_
    have h1 : (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) ≤
        (3 : ℝ) ^ (2 * (L - (n + ltpar_k0 sp))) * τ (n + ltpar_k0 sp) / t := by
      rw [le_div_iff₀ ht0]
      exact mul_le_mul he htτ ht0.le (zpow_nonneg (by norm_num) _)
    have h2 := mul_le_mul_of_nonneg_left h1 hcex.le
    have h3 : 0 ≤ cex * (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) :=
      mul_nonneg hcex.le (zpow_nonneg (by norm_num) _)
    linarith
  refine ⟨fun s hs ψ hψ1 hψ ↦ ?_, hexitU⟩
  -- the cube, the datum and the Gamma clock
  set k : ℕ := ltpar_k γ with hkdef
  have hk1 : 1 ≤ k := ltpar_one_le_k hγ.1 hγ1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hs0 : 0 < s := hs.1
  have hsτ : 0 < s * τ n := mul_pos hs0 (hτ0 n)
  set T : ℝ≥0 := (s * τ n).toNNReal with hT
  have hTr : (T : ℝ) = s * τ n := Real.coe_toNNReal _ hsτ.le
  have hT0 : 0 < T := Real.toNNReal_pos.2 hsτ
  set rate : Set.Ioi (0 : ℝ) := ⟨k / (s * τ n), div_pos hk0 hsτ⟩ with hrate
  have hmean : rate.1 * T = k := by
    rw [hTr]; exact div_mul_cancel₀ _ hsτ.ne'
  set a : ℝ := (3 : ℝ) ^ (-n) with ha
  have ha0 : 0 < a := zpow_pos (by norm_num) _
  set f : Vec d → ℝ := fun z ↦ ψ (a • (z - x)) with hf
  have hfc : Continuous f := (llclt2_lipschitz hψ).continuous.comp (by fun_prop)
  have hfa (z z' : Vec d) : |f z - f z'| ≤ a * Book.Ch02.vecNorm (z - z') := by
    refine (hψ _ _).trans_eq ?_
    rw [← smul_sub, sub_sub_sub_cancel_right, AnomalousScaling.TwoLevel.chain_vecNorm_smul,
      abs_of_pos ha0]
  have h3L : (0 : ℝ) < 3 ^ L := zpow_pos (by norm_num) L
  have hcube : cube y L = openCube y ((3 : ℝ) ^ L) := IntermittentField.ivcell_cube_eq_openCube y L
  have hU : IsOpen (cube y L) := by
    rw [hcube]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have h3L1 : (3 : ℝ) ^ L = 3 * 3 ^ (L - 1) := by
    rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]; ring
  have h3L0 : (0 : ℝ) < 3 ^ (L - 1) := zpow_pos (by norm_num) _
  have hx' : ‖x - y‖ ≤ (3 : ℝ) ^ (L - 1) / 2 := by
    rwa [IntermittentField.Dimension.closure_cube_eq, mem_closedBall_iff_norm] at hx
  have hball (v : Vec d) (hv : ‖v - x‖ < (3 : ℝ) ^ (L - 1)) : v ∈ cube y L := by
    rw [mem_cube_iff_norm_sub_lt]
    have h2 := norm_sub_le_norm_sub_add_norm_sub v x y
    linarith
  have hxU : x ∈ openCube y ((3 : ℝ) ^ L) := by
    rw [← hcube]
    exact hball x (by rwa [sub_self, norm_zero])
  let fU : openCube y ((3 : ℝ) ^ L) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ f z.1) (hfc.comp continuous_subtype_val) 1 fun z ↦ hψ1 _
  have hfU : ‖fU‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun z ↦ hψ1 _
  -- the numbers
  obtain ⟨hvu, hv5, hv2, hv1, hvk, hvdn, hlog⟩ := llclt2_numbers hγ.1 hγ1
  rw [← hkdef] at hvu hv5 hv2 hv1 hvk
  set v : ℝ := (k : ℝ) ^ (-(1 / 15 : ℝ)) with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hk0.le _
  set q : ℝ := (k : ℝ) ^ (2 / 15 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hk0 _
  have hq2 : 2 * s ≤ q := (mul_le_mul_of_nonneg_left hs.2 zero_le_two).trans
    ((le_max_left _ _).trans hk)
  have hqC : 3 * Cex ≤ q := (le_max_right _ _).trans hk
  have hq1 : 1 ≤ q := by linarith
  -- Step 3: the Gamma time
  set p : ℝ := Real.exp (-(cex * q)) with hp
  set δ : ℝ := 2 * p + a * (Real.sqrt d * 3 ^ h) with hδ
  have hδ0 : 0 ≤ δ := add_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le)
    (mul_nonneg ha0.le (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg (by norm_num) _)))
  have hmod (r : ℝ≥0) (hr : (r : ℝ) ≤ (k : ℝ) ^ (-(2 / 5 : ℝ)) * T) (w : Vec d)
      (hw : w ∈ cube y L) : ∫⁻ u, ENNReal.ofReal (min 2 (a * Book.Ch02.vecNorm (u r - w)))
        ∂(P w) ≤ ENNReal.ofReal δ := by
    obtain ⟨z, hz1, hz2, hz3⟩ := llclt2_cover (h := h) hw
    obtain ⟨hΞz, hez⟩ := hcells z hz1 hz2
    set t : ℝ := (k : ℝ) ^ (-(2 / 5 : ℝ)) * T with ht
    have hq3 : (k : ℝ) ^ (-(2 / 5 : ℝ)) = (q ^ 3)⁻¹ := by
      rw [Real.rpow_neg hk0.le, hq, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
      norm_num
    have ht0 : 0 < t := mul_pos (Real.rpow_pos_of_pos hk0 _) (by exact_mod_cast hT0)
    have hτh : 1 / 2 * q⁻¹ * τ n ≤ τ h :=
      ltpar_tau_down hσ hτ (fun l' l hl ↦ (hmono l' l hl).1) n
        (ltpar_nine_pow_dn1_le hγ.1 hγ1)
    have hqt : q * t ≤ τ h := by
      refine le_trans ?_ hτh
      have e : q * t = s * τ n / q ^ 2 := by
        rw [ht, hq3, hTr]; field_simp
      rw [e, div_le_iff₀ (pow_pos hq0 2)]
      have e' : 1 / 2 * q⁻¹ * τ n * q ^ 2 = q / 2 * τ n := by field_simp
      rw [e']
      exact mul_le_mul_of_nonneg_right (by linarith) (hτ0 n).le
    have htτ : t ≤ τ h := (le_mul_of_one_le_left ht0.le hq1).trans hqt
    have e1 : (3 : ℝ) ^ (2 * (h - h)) = 1 := by rw [sub_self, mul_zero, zpow_zero]
    have hcond : Cex * Ξ h z * t ≤ (3 : ℝ) ^ (2 * (h - h)) * τ h := by
      have h1 : Cex * Ξ h z ≤ 3 * Cex :=
        (mul_le_mul_of_nonneg_left hΞz (zero_le_one.trans hCex)).trans_eq (mul_comm _ _)
      rw [e1, one_mul]
      exact (mul_le_mul_of_nonneg_right (h1.trans hqC) ht0.le).trans hqt
    have hex := hez t ht0 htτ hcond w hz3
    rw [e1, one_mul] at hex
    refine llclt2_displacement hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 hz3 r ha0.le (Real.exp_pos _).le ?_
    refine le_trans (measure_mono fun u hu ↦ ?_) (hex.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine le_trans (show ContinuousPath.exitTime (cube z h) u ≤ r from hu) ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hr
    · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hcex.le))
      rwa [le_div_iff₀ ht0]
  have hexit2T : P x {w | ContinuousPath.exitTime (cube y L) w ≤ ((2 * T : ℝ≥0) : ℝ≥0∞)} ≤
      ENNReal.ofReal th := by
    refine le_trans (measure_mono fun w (hw : ContinuousPath.exitTime (cube y L) w ≤ _) ↦
      show ContinuousPath.exitTime (cube y L) w ≤ ENNReal.ofReal (2 * sp * τ n) from
        le_trans hw ?_) hexitU
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat, hTr, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs.2 (hτ0 n).le) zero_le_two)
  have h3 := llclt2_gamma_step hd hγ ⟨M.nu, M.nu_pos⟩ m hω hU hfc.measurable (fun z ↦ hψ1 _) hfa
    rate hk1 hT0 hmean x hδ0 hth0 hmod hexit2T
  -- Step 4: the resolvents
  have hεmem : γ ^ (1 / 3 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨Real.rpow_pos_of_pos hγ.1 _, hε4⟩
  have h4 := hres γ hγ (hγγ₁.trans ((min_le_left _ _).trans (min_le_left _ _))) M hM _ hεmem L m
    hLm y ω hQ hω rate k fU ⟨x, hxU⟩
  dsimp only at h4
  rw [llerl_iterate hd hγ M m hω y h3L rate k fU ⟨x, hxU⟩,
    Brown.brownianCubeDiscountedResolvent_iterate_exponentialClockSum hd y h3L _ rate k fU
      ⟨x, hxU⟩] at h4
  have hext (μ : Measure (ℝ≥0 × ContinuousPath (Vec d))) :
      ∫ p, {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube y ((3 : ℝ) ^ L)) p.2}.indicator
          (fun p ↦ Viscous.extendCubeDatum (openCube y ((3 : ℝ) ^ L)) fU (p.2 p.1)) p ∂μ =
        ∫ p, {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (cube y L) p.2}.indicator
          (fun p ↦ f (p.2 p.1)) p ∂μ := by
    rw [hcube]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    by_cases hw : (w.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube y ((3 : ℝ) ^ L)) w.2
    · have hmem := ContinuousPath.mem_of_lt_exitTime _ w.2 w.1 hw
      have hw' : w ∈ {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube y ((3 : ℝ) ^ L)) p.2} := hw
      simp only [Set.indicator_of_mem hw']
      rw [Viscous.extendCubeDatum_apply]
      simp [hmem, fU]
    · have hw' : w ∉ {p : ℝ≥0 × ContinuousPath (Vec d) |
          (p.1 : ℝ≥0∞) < ContinuousPath.exitTime (openCube y ((3 : ℝ) ^ L)) p.2} := hw
      simp only [Set.indicator_of_notMem hw']
  simp only [hext] at h4
  have h4' : Cr * k * rate.1 * exitTimeScale M L * γ ^ (1 / 3 : ℝ) * ‖fU‖ ≤
      162 * Cr * (γ ^ (1 / 8 : ℝ) / s) := by
    have hscale : exitTimeScale M L = τ L := by
      rw [exitTimeScale, hτ, ← zpow_natCast, ← zpow_mul, mul_comm L, Nat.cast_ofNat]
    have hτL : τ L / τ n ≤ 162 * γ ^ (-(1 / 12 : ℝ)) :=
      ltpar_tau_ratio_le hσ hτ hLn hratio2
        (ltpar_nine_zpow_K_le hγ.1 (hγ4.trans_lt (by norm_num)) _)
    have hk2 : (k : ℝ) ^ 2 ≤ γ ^ (-(1 / 8 : ℝ)) := ltpar_k_sq_le hγ.1
    have hpow : γ ^ (-(1 / 8 : ℝ)) * γ ^ (-(1 / 12 : ℝ)) * γ ^ (1 / 3 : ℝ) = γ ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hγ.1, ← Real.rpow_add hγ.1]; norm_num
    have hε0 : 0 ≤ γ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hγ.1.le _
    have hn0 : τ n ≠ 0 := (hτ0 n).ne'
    have e : Cr * k * rate.1 * exitTimeScale M L * γ ^ (1 / 3 : ℝ) =
        Cr / s * ((k : ℝ) ^ 2 * (τ L / τ n) * γ ^ (1 / 3 : ℝ)) := by
      rw [hscale, show rate.1 = k / (s * τ n) from rfl]
      field_simp
    have hmain : (k : ℝ) ^ 2 * (τ L / τ n) * γ ^ (1 / 3 : ℝ) ≤ 162 * γ ^ (1 / 8 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hk2 hτL (div_nonneg (hτ0 L).le (hτ0 n).le)
        (Real.rpow_nonneg hγ.1.le _)) hε0).trans_eq ?_
      rw [← hpow]; ring
    have h0 : 0 ≤ Cr * k * rate.1 * exitTimeScale M L * γ ^ (1 / 3 : ℝ) := by
      rw [e]
      exact mul_nonneg (div_nonneg hCr.le hs0.le) (mul_nonneg (mul_nonneg (sq_nonneg _)
        (div_nonneg (hτ0 L).le (hτ0 n).le)) hε0)
    refine (mul_le_of_le_one_right h0 hfU).trans (e.le.trans ?_)
    exact (mul_le_mul_of_nonneg_left hmain (div_nonneg hCr.le hs0.le)).trans_eq (by ring)
  -- Step 5: Brownian motion
  set S : ℝ≥0 := (sp * τ n).toNNReal with hS
  have hSr : (S : ℝ) = sp * τ n := Real.coe_toNNReal _ (mul_pos hsp (hτ0 n)).le
  have hTS : T ≤ S := Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hs.2 (hτ0 n).le)
  have h5 := llclt2_brownian_step ⟨σ L, hσ L⟩ hU (x := x) h3L0 hball hψ1 hψ rate hk1 hT0 hTS
    hmean ha0.le hs0
  have hρ : a ^ 2 * σ L * (T : ℝ) / s = σ L / σ n := by
    have e : a ^ 2 * (3 : ℝ) ^ (2 * n) = 1 := by
      rw [ha, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      rw [show -n * ((2 : ℕ) : ℤ) + 2 * n = 0 by push_cast; ring, zpow_zero]
    have hn0 := (hσ n).ne'
    have hs' := hs0.ne'
    rw [hTr, hτ]
    calc a ^ 2 * σ L * (s * ((3 : ℝ) ^ (2 * n) / σ n)) / s
        = (a ^ 2 * (3 : ℝ) ^ (2 * n)) * (σ L / σ n) := by field_simp
      _ = σ L / σ n := by rw [e, one_mul]
  have hρle : σ L / σ n ≤ 3 / 2 := by linarith [(abs_le.1 hratio2).2]
  have hexpS : Real.exp (-(((3 : ℝ) ^ (L - 1)) ^ 2 / (4 * σ L * (2 * S)))) ≤ th := by
    refine Real.exp_le_exp.2 ?_
    have hsq : ((3 : ℝ) ^ (L - 1)) ^ 2 = 9 ^ (L - 1) := by
      rw [← h9, ← zpow_natCast, ← zpow_mul, mul_comm, Nat.cast_ofNat]
    have hlow : (9 : ℝ) ^ n * 9 ^ (K - 1) ≤ 9 ^ (L - 1) := by
      rw [← zpow_add₀ (by norm_num : (9 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h9k : 4 * sp ≤ (9 : ℝ) ^ ltpar_k0 sp := by
      refine (ltpar_k0_spec hsp).1.trans ?_
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul_natCast (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (0 : ℝ) ≤ ltpar_k0 sp := Nat.cast_nonneg _
      linarith
    have hσnL : σ L ≤ 3 / 2 * σ n := (div_le_iff₀ (hσ n)).1 hρle
    have hστ : σ L * τ n ≤ 3 / 2 * 9 ^ n := by
      refine (mul_le_mul_of_nonneg_right hσnL (hτ0 n).le).trans_eq ?_
      have hn0 := (hσ n).ne'
      rw [hτ, h9]; field_simp
    have hden : 4 * σ L * (2 * (S : ℝ)) ≤ 12 * sp * 9 ^ n := by
      rw [hSr]
      have e : 4 * σ L * (2 * (sp * τ n)) = 8 * sp * (σ L * τ n) := by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_left hστ (by positivity)).trans_eq (by ring)
    have hden0 : 0 < 4 * σ L * (2 * (S : ℝ)) :=
      mul_pos (mul_pos four_pos (hσ L)) (mul_pos two_pos (by rw [hSr]; exact mul_pos hsp (hτ0 n)))
    have hKk : (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) = 9 ^ (K - 1) * 9 / 9 ^ ltpar_k0 sp := by
      rw [zpow_sub₀ (by norm_num : (9 : ℝ) ≠ 0), zpow_natCast,
        zpow_sub_one₀ (by norm_num : (9 : ℝ) ≠ 0), inv_mul_cancel_right₀ (by norm_num)]
    have hK10 : (0 : ℝ) < 9 ^ (K - 1) := zpow_pos (by norm_num) _
    have h9n : (0 : ℝ) < 9 ^ n := zpow_pos (by norm_num) _
    have key : cex * (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) / 36 ≤ 9 ^ (K - 1) / (12 * sp) := by
      have h1 : cex * (9 : ℝ) ^ (K - ltpar_k0 sp : ℤ) / 36 =
          cex * 9 ^ (K - 1) / (4 * 9 ^ ltpar_k0 sp) := by
        rw [hKk]; ring
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : cex * (12 * sp) ≤ 4 * 9 ^ ltpar_k0 sp :=
        (mul_le_of_le_one_left (by positivity) hcex1).trans (by linarith)
      calc cex * 9 ^ (K - 1) * (12 * sp) = 9 ^ (K - 1) * (cex * (12 * sp)) := by ring
        _ ≤ 9 ^ (K - 1) * (4 * 9 ^ ltpar_k0 sp) := mul_le_mul_of_nonneg_left h2 hK10.le
    have hfin : (9 : ℝ) ^ (K - 1) / (12 * sp) ≤
        ((3 : ℝ) ^ (L - 1)) ^ 2 / (4 * σ L * (2 * S)) := by
      have e : (9 : ℝ) ^ (K - 1) / (12 * sp) = 9 ^ n * 9 ^ (K - 1) / (12 * sp * 9 ^ n) := by
        field_simp
      rw [e, hsq]
      exact div_le_div₀ (zpow_nonneg (by norm_num) _) hlow hden0 hden
    have := key.trans hfin
    linarith
  rw [hρ] at h5
  have h5' : 1 / (k : ℝ) + 2 * d * Real.exp (-(((3 : ℝ) ^ (L - 1)) ^ 2 / (4 * σ L * (2 * S)))) +
      Real.sqrt (2 * s) * Real.sqrt d * (σ L / σ n / Real.sqrt k + |σ L / σ n - 1|) ≤
      v + 2 * d * th + Real.sqrt (2 * s) * Real.sqrt d *
        (3 / 2 * v + (3 * Cρ + 12) * (4 * γ ^ (1 / 240 : ℝ))) := by
    refine add_le_add (add_le_add hv1 (mul_le_mul_of_nonneg_left hexpS (by positivity)))
      (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · rw [div_eq_mul_one_div]
      exact mul_le_mul hρle hv2 (by positivity) (by norm_num)
    · refine hratio.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
  -- collection
  have h3' : 2 * (k : ℝ) ^ (-(1 / 5 : ℝ)) + δ + th ≤
      2 * v + (2 * (v / cex) + Real.sqrt d * (3 * v)) + th := by
    have hpv : p ≤ v / cex := by
      have h1 : p ≤ (cex * q)⁻¹ := by
        rw [hp, Real.exp_neg]
        exact inv_anti₀ (mul_pos hcex hq0) (by linarith [Real.add_one_le_exp (cex * q)])
      refine h1.trans ?_
      rw [mul_inv, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hvk (inv_nonneg.2 hcex.le)
    have hah : a * (Real.sqrt d * 3 ^ h) = Real.sqrt d * ((3 : ℝ) ^ ltpar_dn1 γ)⁻¹ := by
      have e : a * (3 : ℝ) ^ h = ((3 : ℝ) ^ ltpar_dn1 γ)⁻¹ := by
        rw [ha, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
          show -n + h = -(ltpar_dn1 γ : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [← e]; ring
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv5 zero_le_two) ?_) le_rfl
    rw [hδ, hah]
    exact add_le_add (mul_le_mul_of_nonneg_left hpv zero_le_two)
      (mul_le_mul_of_nonneg_left hvdn (Real.sqrt_nonneg _))
  have hsum := llclt2_collect (C := C) (sp := sp) hCr.le hcex (Real.sqrt_nonneg d)
    (Nat.cast_nonneg d) (show (0 : ℝ) ≤ 3 * Cρ + 12 by positivity)
    (Real.rpow_nonneg hγ.1.le (1 / 240)) hv0 hvu hth0
    (div_nonneg (Real.rpow_nonneg hγ.1.le (1 / 8)) hs0.le) hs.2 hC h3' (h4.trans h4')
    (h5.trans h5')
  refine le_trans ?_ hsum
  rw [abs_sub_comm] at h3
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h3 le_rfl))
    le_rfl)

end LagrangianIntermittency.Invariance
