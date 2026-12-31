module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Invariance.Event.Defs
public import LagrangianIntermittency.Invariance.Parameters.Defs
public import SpontaneousStochasticity.Brown.Path
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Invariance.Fixed.Cells
import LagrangianIntermittency.Invariance.Fixed.Main
import LagrangianIntermittency.Invariance.Parameters.Eta
import LagrangianIntermittency.Invariance.Parameters.Ratio
import LagrangianIntermittency.Invariance.Parameters.Thresholds
import LagrangianIntermittency.Invariance.Path.Approx
import LagrangianIntermittency.Invariance.Path.Increments
import LagrangianIntermittency.Invariance.Path.Interp
import LagrangianIntermittency.Invariance.Path.Lindeberg
import LagrangianIntermittency.Invariance.Path.Modulus
import LagrangianIntermittency.Invariance.Path.Numbers
import LagrangianIntermittency.Invariance.Path.Step

/-! # Proposition `p.clt`, Step 6: `e.clt.path` on the good event

`sections/10-clt.tex:102-114`. For one sample `ω` which satisfies the defining conditions of the
event `𝒢(y)`, the law of the whole path `(3^{-n}(X_{sτ_n} − x))_{0≤s≤s₊}` is within `η₁` of that of
`√2 W`, tested on functions which are `1`-Lipschitz for the uniform norm. The path is replaced by
its piecewise affine interpolation on the mesh `s₊/N`; the oscillation on the steps is controlled by
the exit estimate at the scale `n₂`; the increments are replaced one after the other by Gaussian
vectors, using the Markov property and `e.clt.explicit` (`llclt2_explicit`) at the time `s₊/N`. No
probability on `ω` enters; the sign `−` is the sample `−ω`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open scoped ENNReal NNReal Pointwise

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- Removing the killing from an estimate for a bounded observable. -/
private theorem llclt3_unkill {P : Measure (ContinuousPath (Vec d))} [IsProbabilityMeasure P]
    {U : Set (Vec d)} (hU : IsOpen U) (h : ℝ≥0) {g : ContinuousPath (Vec d) → ℝ}
    (hg : Measurable g) (hg1 : ∀ u, |g u| ≤ 1) {c η θ : ℝ} (hθ : 0 ≤ θ)
    (hexit : P {u | ContinuousPath.exitTime U u ≤ (h : ℝ≥0∞)} ≤ ENNReal.ofReal θ)
    (hk : |(∫ u, {u : ContinuousPath (Vec d) |
      (h : ℝ≥0∞) < ContinuousPath.exitTime U u}.indicator g u ∂P) - c| ≤ η) :
    |(∫ u, g u ∂P) - c| ≤ η + θ := by
  set A : Set (ContinuousPath (Vec d)) := {u | (h : ℝ≥0∞) < ContinuousPath.exitTime U u}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const
    (ContinuousPath.measurable_exitTime U hU)
  have hgi : Integrable g P := .of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hg1)
  have hAc : P.real Aᶜ ≤ θ := ENNReal.toReal_le_of_le_ofReal hθ
    (le_trans (measure_mono fun u hu ↦
      not_lt.1 (show ¬((h : ℝ≥0∞) < ContinuousPath.exitTime U u) from hu)) hexit)
  have hdiff : |(∫ u, g u ∂P) - ∫ u, A.indicator g u ∂P| ≤ θ := by
    rw [integral_indicator hAm, ← integral_add_compl hAm hgi, add_sub_cancel_left,
      ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) (measure_lt_top _ _)
      fun u _ ↦ hg1 _).trans ?_
    rwa [one_mul]
  refine (abs_sub_le _ (∫ u, A.indicator g u ∂P) _).trans ?_
  rw [add_comm η]
  exact add_le_add hdiff hk

/-- **Proposition `p.clt`, Step 6** (`e.clt.path` with `η₁`, 10:102–114). The hypotheses on `ω` are
those of `llclt2_explicit` for `j = 0` and `j = 1` (`ω ∈ Q(y + □_{n+K+j}, γ^{1/3})`, `Ξ ≤ 3` and
the exit estimate at `(n + k₀, n + K + j)` on `y + □_{n+K+j}` and at `(n₁, n₁)` on the cubes
`z + □_{n₁}`, `z ∈ 𝒵₁`), and in addition `Ξ ≤ 3` and the exit estimate at `(n₂, n₂)` on
`z + □_{n₂}` for `z ∈ 𝒵₂`. Then for every `x ∈ y + □̄_{n+K−1}` and every `Ψ : C([0,s₊];ℝ^d) → [−1,1]`
with Lipschitz constant at most one for the uniform norm,
`|𝔼^x_ω Ψ((3^{-n}(X_{sτ_n} − x))_s) − 𝔼Ψ(√2 W)| ≤ η₁`. -/
theorem llclt3_path (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) {Creg : ℝ}
    (hCreg : 0 < Creg) {Cex cex : ℝ} (hCex : 1 ≤ Cex) (hcex : 0 < cex) (hcex1 : cex ≤ 1)
    {sp : ℝ} (hsp : 0 < sp) :
    ∃ (γ₂ : ℝ) (K₀ : ℕ) (CA C : ℝ), 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 1 ≤ K₀ ∧ 0 < CA ∧ 1 ≤ C ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₂ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ n m : ℤ, n + (2 * K₀ + 8 : ℕ) ≤ m → ∀ y : Vec d,
    ∀ ω : Cutoff.CutoffSample d, ω.1 ∈ OmegaReg d γ →
    ∀ (Ξ : ℤ → Vec d → ℝ),
      let K : ℤ := ltpar_K γ (m - n)
      let h₁ : ℤ := n - ltpar_dn1 γ
      let h₂ : ℤ := n - ltpar_dn2 γ K
      let τ : ℤ → ℝ := diffusiveTime M
      let P : Vec d → Measure (ContinuousPath (Vec d)) := fun x ↦
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω.1 x).toMeasure
      (∀ j : ℕ, j ≤ 1 → ω ∈ qEvent M Creg CA (n + K + j) y (γ ^ (1 / 3 : ℝ))) →
      (∀ j : ℕ, j ≤ 1 → Ξ (n + K + j) y ≤ 3) →
      (∀ j : ℕ, j ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ τ (n + ltpar_k0 sp) →
        Cex * Ξ (n + K + j) y * t ≤
          (3 : ℝ) ^ (2 * (n + K + j - (n + ltpar_k0 sp))) * τ (n + ltpar_k0 sp) →
        ∀ x ∈ closure (cube y (n + K + j - 1)),
          P x {p | ContinuousPath.exitTime (cube y (n + K + j)) p ≤ ENNReal.ofReal t} ≤
            ENNReal.ofReal (Real.exp (-(cex *
              ((3 : ℝ) ^ (2 * (n + K + j - (n + ltpar_k0 sp))) * τ (n + ltpar_k0 sp) / t))))) →
      (∀ z ∈ llclt1_centers y (n + K + 1) h₁,
        Ξ h₁ z ≤ 3 ∧ ∀ t : ℝ, 0 < t → t ≤ τ h₁ →
          Cex * Ξ h₁ z * t ≤ (3 : ℝ) ^ (2 * (h₁ - h₁)) * τ h₁ →
          ∀ x ∈ closure (cube z (h₁ - 1)),
            P x {p | ContinuousPath.exitTime (cube z h₁) p ≤ ENNReal.ofReal t} ≤
              ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (h₁ - h₁)) * τ h₁ / t))))) →
      (∀ z ∈ llclt1_centers y (n + K) h₂,
        Ξ h₂ z ≤ 3 ∧ ∀ t : ℝ, 0 < t → t ≤ τ h₂ →
          Cex * Ξ h₂ z * t ≤ (3 : ℝ) ^ (2 * (h₂ - h₂)) * τ h₂ →
          ∀ x ∈ closure (cube z (h₂ - 1)),
            P x {p | ContinuousPath.exitTime (cube z h₂) p ≤ ENNReal.ofReal t} ≤
              ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (h₂ - h₂)) * τ h₂ / t))))) →
      ∀ x ∈ closure (cube y (n + K - 1)),
      ∀ Ψ : C(Set.Icc (0 : ℝ) sp, Vec d) → ℝ, (∀ φ, |Ψ φ| ≤ 1) →
        (∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) →
        |(∫ w, Ψ (windowOf 0 sp (τ n) fun t ↦ (3 : ℝ) ^ (-n) • (w t - x)) ∂(P x)) -
          ∫ w, Ψ (windowOf 0 sp 1 fun t ↦ w t)
            ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure| ≤
          ltpar_eta1 C cex sp γ K := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γa, Ka, CA, C₂, hγa, hγa32, hKa, hCA, hC₂, hfix⟩ :=
    llclt2_explicit d hd hcstar hCreg hCex hcex hcex1 hsp
  obtain ⟨Cd, hCd, hAZ⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ0, hγ0, hAZ'⟩ := hAZ cstar hcstar
  obtain ⟨Cm, hCm, hbrown⟩ := llclt3_brownian_approx d
  obtain ⟨γ₂, Kb, hγ₂0, hγ₂₁, hγ₂4, -, hth⟩ :=
    ltpar_exists_thresholds (γ₁ := min γa γ0) (lt_min hγa hγ0.1) hsp 0 0 Cex 0
  set C : ℝ := max C₂ (6 * Real.sqrt d + Cm) with hC
  refine ⟨γ₂, max Ka Kb, CA, C, hγ₂0, hγ₂₁.trans ((min_le_left _ _).trans hγa32),
    hKa.trans (le_max_left _ _), hCA, hC₂.trans (le_max_left _ _), ?_⟩
  intro γ hγ hγγ₂ M hM n m hnm y ω hω Ξ K h₁ h₂ τ P hQ hΞ hexit hcells₁ hcells₂ x hx Ψ hΨ1 hΨL
  have hγγ₁ : γ ≤ min γa γ0 := hγγ₂.trans hγ₂₁
  have hγ4 : γ ≤ 1 / 4 := hγγ₂.trans hγ₂4
  have hγ1 : γ ≤ 1 := hγ4.trans (by norm_num)
  obtain ⟨-, -, -, -, -, hceil, hKth⟩ := hth γ hγ.1 hγγ₂
  have hnma : n + (2 * Ka + 8 : ℕ) ≤ m := by omega
  have hKKb : (Kb : ℤ) ≤ K := ltpar_K_ge hceil (by omega)
  have hK0 : 0 ≤ K := (Int.natCast_nonneg _).trans hKKb
  set N : ℕ := ltpar_N γ K with hNdef
  have hNsq : (6 * Cex * sp) ^ 2 ≤ N := (hKth K hKKb).2
  have hN0 : (0 : ℝ) < N :=
    lt_of_lt_of_le (pow_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hCex)) hsp) 2)
      hNsq
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  -- the diffusivities and the mesh
  set σ : ℤ → ℝ := fun l ↦ (Annealed.sigmaBar M l : ℝ) with hσdef
  have hσ (l : ℤ) : 0 < σ l := (Annealed.sigmaBar M l).2
  have hτ (l : ℤ) : τ l = (3 : ℝ) ^ (2 * l) / σ l := rfl
  have hτ0 (l : ℤ) : 0 < τ l := by rw [hτ]; exact div_pos (zpow_pos (by norm_num) _) (hσ l)
  have hmono := (hAZ' γ M hM).2 (hγγ₁.trans (min_le_right _ _))
  set δ : ℝ := sp / N with hδdef
  have hδ0 : 0 < δ := div_pos hsp hN0
  have hδsp : δ ≤ sp := div_le_self hsp.le hN1
  have hNδ : (N : ℝ) * δ = sp := mul_div_cancel₀ _ hN0.ne'
  set h : ℝ≥0 := (δ * τ n).toNNReal with hhdef
  have hhr : (h : ℝ) = δ * τ n := Real.coe_toNNReal _ (mul_pos hδ0 (hτ0 n)).le
  set h' : ℝ≥0 := sp.toNNReal / N with hh'def
  have hh'r : (h' : ℝ) = δ := by
    rw [hh'def, NNReal.coe_div, Real.coe_toNNReal _ hsp.le, NNReal.coe_natCast]
  set a : ℝ := (3 : ℝ) ^ (-n) with hadef
  have ha0 : 0 < a := zpow_pos (by norm_num) _
  have hP (z : Vec d) : IsProbabilityMeasure (P z) := (cutoffDiffusion hd hγ _ m ω.1 z).2
  -- the two instances of `llclt2_explicit`
  have h2 (j : ℕ) (hj : j ≤ 1) := hfix γ hγ (hγγ₁.trans (min_le_left _ _)) M hM n m hnma y ω hω
    Ξ j hj (hQ j hj) (hΞ j hj) (hexit j hj) fun z hz1 hz2 ↦
      hcells₁ z ⟨hz1, (llclt1_centers_mono y (M := n + K + j) (M' := n + K + 1) (by omega) h₁
        ⟨hz1, hz2⟩).2⟩
  set θ : ℝ := ltpar_theta cex (ltpar_k0 sp) K with hθdef
  have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
  have hL0 : n + K + ((0 : ℕ) : ℤ) = n + K := by simp
  have hL1 : n + K + ((1 : ℕ) : ℤ) - 1 = n + K := by omega
  have hx0 : x ∈ closure (cube y (n + K + ((0 : ℕ) : ℤ) - 1)) := by rwa [hL0]
  have hX0 : P x {w | ContinuousPath.exitTime (cube y (n + K)) w ≤
      ENNReal.ofReal (2 * sp * τ n)} ≤ ENNReal.ofReal θ := by
    have := (h2 0 zero_le_one x hx0).2
    rwa [hL0] at this
  have hopen (l : ℤ) : IsOpen (cube y l) := by
    rw [IntermittentField.ivcell_cube_eq_openCube]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  -- the exit from `U₀` up to any time `≤ s₊ τ_n`
  have hX (T : ℝ≥0) (hT : (T : ℝ) ≤ sp * τ n) :
      P x {w | ContinuousPath.exitTime (cube y (n + K)) w ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal θ := by
    refine le_trans (measure_mono fun w
      (hw : ContinuousPath.exitTime (cube y (n + K)) w ≤ _) ↦ show
        ContinuousPath.exitTime (cube y (n + K)) w ≤ ENNReal.ofReal (2 * sp * τ n) from
          le_trans hw ?_) hX0
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (hT.trans (mul_le_mul_of_nonneg_right ?_ (hτ0 n).le))
    linarith
  -- the test function of the increments
  set G : (Fin N → Vec d) → ℝ := fun v ↦ Ψ (llclt3_curve sp v) with hGdef
  have hGm : Measurable G :=
    ((llclt3_continuous_test hsp.le hΨL).comp (llclt3_continuous_curve sp)).measurable
  have hG1 (v : Fin N → Vec d) : |G v| ≤ 1 := hΨ1 _
  have hGL (v : Fin N → Vec d) (j : Fin N) (u u' : Vec d) :
      |G (Function.update v j u) - G (Function.update v j u')| ≤ Book.Ch02.vecNorm (u - u') :=
    llclt3_test_le hsp.le hΨL _ _ (llclt3_curve_update sp v j u u')
  set μ : Measure (Vec d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * h') with hμ
  set e : ℝ := Real.exp (-(cex * Real.sqrt N / (2 * sp))) with hedef
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set q : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ)) with hqdef
  have hq0 : 0 ≤ q := Real.rpow_nonneg hN0.le _
  set η₀ : ℝ := ltpar_eta0 C₂ cex sp γ K δ with hη₀
  have hη₀0 : 0 ≤ η₀ := ltpar_eta0_nonneg (zero_le_one.trans hC₂) hγ.1 hδ0.le
  set D : ContinuousPath (Vec d) → Fin N → Vec d :=
    fun w i ↦ a • (w ((i : ℕ) * h + h) - w ((i : ℕ) * h)) with hD
  have hDm : Measurable D := measurable_pi_iff.2 fun i ↦
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_smul a
  -- Part 1: interpolation of the path of the diffusion
  have hbad : P x {w | ∃ j < N, ∃ r ≤ h,
      Real.sqrt d * 3 ^ h₂ < Book.Ch02.vecNorm (w ((j : ℝ≥0) * h + r) - w ((j : ℝ≥0) * h))} ≤
        ENNReal.ofReal (θ + N * e) := by
    set S : ℝ≥0 := (sp * τ n).toNNReal with hS
    have hSr : (S : ℝ) = sp * τ n := Real.coe_toNNReal _ (mul_pos hsp (hτ0 n)).le
    have hNh : (N : ℝ≥0) * h ≤ S := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, hhr, hSr, ← mul_assoc, hNδ]
    refine llclt3_oscillation_le hd hγ ⟨M.nu, M.nu_pos⟩ m hω (hopen (n + K)) x hNh (k := h₂) he0
      hθ0 (hX S hSr.le) fun w hw ↦ ?_
    obtain ⟨z, hz1, hz2, hz3⟩ := llclt2_cover (h := h₂) hw
    obtain ⟨hΞz, hez⟩ := hcells₂ z ⟨hz1, hz2⟩
    refine ⟨z, hz3, ?_⟩
    have hτh : 1 / 2 * (Real.sqrt N)⁻¹ * τ n ≤ τ h₂ := by
      have h9 : (9 : ℝ) ^ ltpar_dn2 γ K ≤ Real.sqrt N := by
        rw [Real.sqrt_eq_rpow]
        exact ltpar_nine_pow_dn2_le hγ.1 hγ1 hK0
      exact ltpar_tau_down hσ hτ (fun l' l hl ↦ (hmono l' l hl).1) n h9
    obtain ⟨ht0, htτ, hcond, hexp⟩ :=
      llclt3_time hCex hcex.le hsp (hτ0 n) hNsq hΞz hτh
    have e1 : (3 : ℝ) ^ (2 * (h₂ - h₂)) = 1 := by rw [sub_self, mul_zero, zpow_zero]
    have hex := hez (δ * τ n) ht0 htτ (by rwa [e1, one_mul]) w hz3
    rw [e1, one_mul] at hex
    exact hex.trans (ENNReal.ofReal_le_ofReal hexp)
  have hscale : a * (Real.sqrt d * 3 ^ h₂) ≤ 3 * Real.sqrt d * q := by
    have e1 : a * (3 : ℝ) ^ h₂ = ((3 : ℝ) ^ ltpar_dn2 γ K)⁻¹ := by
      rw [hadef, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        show -n + h₂ = -(ltpar_dn2 γ K : ℤ) by omega, zpow_neg, zpow_natCast]
    calc a * (Real.sqrt d * 3 ^ h₂) = Real.sqrt d * (a * 3 ^ h₂) := by ring
      _ ≤ Real.sqrt d * (3 * q) := mul_le_mul_of_nonneg_left
        (e1.le.trans (llclt3_inv_three_pow_dn2_le γ K hNpos)) (Real.sqrt_nonneg _)
      _ = 3 * Real.sqrt d * q := by ring
  have part1 := llclt3_path_approx hd hγ ⟨M.nu, M.nu_pos⟩ m hω x (τ := τ n) (a := a)
    (ρ := Real.sqrt d * 3 ^ h₂) (p := θ + N * e) hsp (hτ0 n) ha0
    (mul_nonneg (Real.sqrt_nonneg _) (zpow_nonneg (by norm_num) _))
    (add_nonneg hθ0 (mul_nonneg hN0.le he0)) hNpos hhr hbad hΨ1 hΨL
  -- Part 2: the Lindeberg replacement
  have part2 : |(∫ w, G (D w) ∂(P x)) - ∫ z, G z ∂Measure.pi fun _ : Fin N ↦ μ| ≤
      N * (η₀ + 3 * θ) := by
    refine llclt3_telescope hGm hG1 hDm fun k hk ↦ ?_
    have htsp : (((k : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ sp * τ n := by
      rw [NNReal.coe_mul, NNReal.coe_natCast, hhr, ← mul_assoc, ← hNδ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) hδ0.le) (hτ0 n).le
    refine llclt3_step hd hγ ⟨M.nu, M.nu_pos⟩ m hω (hopen (n + K)) x a h hGm hG1 hGL μ hk hθ0
      (add_nonneg hη₀0 hθ0) (hX _ htsp) fun w' hw' ψ hψm hψ1 hψL ↦ ?_
    have hw'1 : w' ∈ closure (cube y (n + K + ((1 : ℕ) : ℤ) - 1)) := by
      rw [hL1]; exact subset_closure hw'
    obtain ⟨hex, hexit1⟩ := h2 1 le_rfl w' hw'1
    have hstep := hex δ ⟨hδ0, hδsp⟩ ψ hψ1 hψL
    have hgauss : ∫ v, ψ (Real.sqrt (2 * δ) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
        ∫ z, ψ z ∂μ := by
      rw [hμ, ← llclt3_map_sqrt_smul_gaussian h', hh'r, integral_map (by fun_prop)
        hψm.aestronglyMeasurable]
    rw [hgauss] at hstep
    have hPw : IsProbabilityMeasure (P w') := hP w'
    exact llclt3_unkill (hopen _) h (g := fun u ↦ ψ (a • (u h - w')))
      (hψm.comp (((ContinuousMap.measurable_eval h).sub_const w').const_smul a))
      (fun _ ↦ hψ1 _) hθ0 (le_trans (measure_mono fun u
        (hu : ContinuousPath.exitTime _ u ≤ _) ↦ le_trans hu (by
          rw [← ENNReal.ofReal_coe_nnreal, hhr]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (hτ0 n).le)))
        hexit1) hstep
  -- Part 3: the interpolation of the Brownian path
  have part3 := hbrown sp hsp N hNpos Ψ hΨ1 hΨL
  rw [← hh'def, ← hμ, abs_sub_comm] at part3
  -- collection
  have htot : |(∫ w, Ψ (windowOf 0 sp (τ n) fun t ↦ a • (w t - x)) ∂(P x)) -
        ∫ w, Ψ (windowOf 0 sp 1 fun t ↦ w t)
          ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure| ≤
      2 * (a * (Real.sqrt d * 3 ^ h₂)) + 2 * (θ + N * e) + N * (η₀ + 3 * θ) +
        Cm * Real.sqrt sp * q :=
    (abs_sub_le _ (∫ z, G z ∂Measure.pi fun _ : Fin N ↦ μ) _).trans
      (add_le_add ((abs_sub_le _ (∫ w, G (D w) ∂(P x)) _).trans (add_le_add part1 part2)) part3)
  refine htot.trans ?_
  have hη : η₀ ≤ ltpar_eta0 C cex sp γ K δ := by
    refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
    exact add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg hγ.1.le _) hδ0.le)
      (mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hγ.1.le _))) hθ0
  have hqterm : 6 * Real.sqrt d * q + Cm * Real.sqrt sp * q ≤ C * (1 + Real.sqrt sp) * q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right C₂ (6 * Real.sqrt d + Cm))
      (add_nonneg zero_le_one (Real.sqrt_nonneg sp))) hq0)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hq0
    have h1 : 0 ≤ 6 * Real.sqrt d * Real.sqrt sp := by positivity
    nlinarith
  have hθN : 2 * θ ≤ N * (2 * θ) := le_mul_of_one_le_left (mul_nonneg zero_le_two hθ0) hN1
  have hηN := mul_le_mul_of_nonneg_left hη hN0.le
  change _ ≤ C * (1 + Real.sqrt sp) * q + 2 * N * e + N * (ltpar_eta0 C cex sp γ K δ + 5 * θ)
  linear_combination hqterm + hθN + hηN + 2 * hscale

end LagrangianIntermittency.Invariance
