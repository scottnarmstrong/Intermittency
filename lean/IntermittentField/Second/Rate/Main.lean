module

public import IntermittentField.Second.Rate.Shell
public import IntermittentField.Second.Rate.Holder
public import IntermittentField.Frozen.Defs.secondVariation
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.testMatrix
import IntermittentField.Second.Compare.Scale
import IntermittentField.Second.Pathwise.Bound
import IntermittentField.Second.Flip.Basic
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Prelim.HomogModel.Diffusivity

/-!
# The rate of the second variation (`secondVariation_rate`)

`sections/10-second.tex:53-54` (Step 3). The pathwise bound `sopath_bound`
(`C Θ² ℰ (1+ℰ)⁵`), the law of the four sign fields (`soflip_measurePreserving`: each `ℰ_b` has the law of
`ℰ_{1/64}(□_m; a_m, σ̄_m)`, by `socomp_error_scale`), AZ's moment bound of the error
(`foMatching_eLpNorm_le` at `s = 1/64 ≥ 8γ`), (5.2) (`effectiveDiffusivity_comparisons`), the moments of
`Θ` (`sorate_bdd_shell`, `sorate_shell_moment`) and Hölder's inequality with the exponent `3q` for each factor
(`sorate_holder3`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

theorem sorate_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (K : ℕ) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q : ℝ, 2 ≤ q → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
      ∀ k₀ k₁ : ℕ, k₀ < k₁ → k₁ < K →
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m : ℤ) (e : Vec d), e ⬝ᵥ e = 1 →
        let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let t : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((m : ℝ) - k)) / sigmaBar M m
        let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
          shellResponseGrad (fun x ↦ J k ω x *ᵥ e)
        let A : (ℤ → ShellField d) → Vec d → Vec d := fun ω ↦
          shellResponseGrad (fun x ↦ J k₀ ω x *ᵥ V k₁ ω x + J k₁ ω x *ᵥ V k₀ ω x)
        (∫⁻ ω, MatrixChaos.sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
            (cube (0 : Vec d) 0).indicator
              (fun y ↦ secondVariation M.nu_pos m k₀ k₁ ω y *ᵥ e - (t k₀ * t k₁) • A ω y)
              (WithLp.ofLp x) ⬝ᵥ (MatrixChaos.testMatrix Φ x *ᵥ e)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * γ ^ (3 / 2 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  intro q hq
  have hq0 : 0 < q := by linarith
  obtain ⟨Csop, hCsop, Hsop⟩ := sopath_bound d hd
  obtain ⟨CE, γE, hCE, hγE, HE⟩ := FirstOrder.foMatching_eLpNorm_le d cstar hcstar.1
  obtain ⟨Cd, hCd, Hd⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γd, hγd, Hd'⟩ := Hd cstar hcstar.1
  obtain ⟨Csh, Hsh⟩ := sorate_shell_moment d K
  set A : ℝ := 3 / 2 * cstar ^ (-(1 / 2 : ℝ)) with hA
  set Bθ : ℝ := 2 * ((d : ℝ) ^ 2 * 3 ^ (2 * K) * A * |Csh| * Real.sqrt (6 * q)) with hBθ
  set BE : ℝ := 4 * (CE * 64 * Real.sqrt (3 * q)) with hBE
  set BE' : ℝ := 4 * (CE * 64 * Real.sqrt (15 * q)) with hBE'
  refine ⟨Csop * Bθ ^ 2 * BE * (1 + BE') ^ 5,
    min (1 / 512) (min γE (min γd (1 / (15 * q * CE)))), by
      have := hγd.1
      have := hγE
      positivity, fun k₀ k₁ hk hk1K γ hγ hγ₀ M hM hRot m e he ↦ ?_⟩
  intro J t V A'
  have hγ1 : γ ≤ 1 / 512 := hγ₀.trans (min_le_left _ _)
  have hγE' : γ ≤ γE := hγ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγd' : γ ≤ γd := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγq : γ ≤ 1 / (15 * q * CE) :=
    hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hMγ : M.gamma = γ := hM.1
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  set P := M.P.toMeasure with hP
  -- (5.2)
  have ht : ∀ k : ℕ, 0 ≤ t k ∧ t k ≤ A * Real.sqrt γ := fun k ↦ by
    have h52 := ((Hd' γ M hM).2 hγd' m m le_rfl).2.2
    have h3 : (3 : ℝ) ^ (γ * ((m : ℝ) - k)) ≤ 3 ^ (γ * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    refine ⟨div_nonneg (Real.rpow_nonneg (by norm_num) _) hσ.le, ?_⟩
    calc t k = ((3 : ℝ) ^ (γ * ((m : ℝ) - k))) / sigmaBar M m := rfl
      _ ≤ (3 : ℝ) ^ (γ * (m : ℝ)) / sigmaBar M m := div_le_div_of_nonneg_right h3 hσ.le
      _ = (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) := by rw [div_eq_inv_mul, mul_comm]
      _ ≤ A * Real.sqrt γ := h52
  -- the error `ℰ` and the laws of the four sign fields
  set F : (ℤ → ShellField d) → ℝ := fun ω ↦
    homogErrorS (1 / 64) 1 0 m (coeffField M.nu m ω).toFun (sigmaBar M m) with hF
  have hFm : Measurable F := FirstOrder.foMeasurable_homogErrorS M m 0 m (by norm_num) hσ
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω ↦ homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have hCE0 : 0 < CE := zero_lt_one.trans_le hCE
  have h15 : 15 * q ≤ (CE * γ)⁻¹ := by
    have h := (le_div_iff₀ (by positivity : 0 < 15 * q * CE)).1 hγq
    rw [le_inv_comm₀ (by positivity) (by positivity), ← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hFmom : ∀ p : ℝ, 1 ≤ p → p ≤ 15 * q → eLpNorm F (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (CE * 64 * Real.sqrt (p * γ)) := fun p hp hp15 ↦ by
    have := HE γ M hM hRot hγE' m 0 (1 / 64) (by linarith) (by norm_num) p hp (hp15.trans h15)
    convert this using 3
    norm_num [mul_assoc]
  set Fb : Bool → Bool → (ℤ → ShellField d) → ℝ := fun b₀ b₁ ω ↦
    F (flipShells m k₀ k₁ b₀ b₁ ω) with hFb
  have hFbm : ∀ b₀ b₁, Measurable (Fb b₀ b₁) := fun b₀ b₁ ↦
    hFm.comp (soflip_measurePreserving M m k₀ k₁ b₀ b₁).measurable
  have hFbmom : ∀ b₀ b₁ (p : ℝ), 1 ≤ p → p ≤ 15 * q → eLpNorm (Fb b₀ b₁) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (CE * 64 * Real.sqrt (p * γ)) := fun b₀ b₁ p hp hp15 ↦ by
    have : Fb b₀ b₁ = F ∘ flipShells m k₀ k₁ b₀ b₁ := rfl
    rw [this, eLpNorm_comp_measurePreserving hFm.aestronglyMeasurable
      (soflip_measurePreserving M m k₀ k₁ b₀ b₁)]
    exact hFmom p hp hp15
  set E : (ℤ → ShellField d) → ℝ := fun ω ↦
    Fb false false ω + Fb false true ω + Fb true false ω + Fb true true ω with hE
  have hEm : Measurable E := (((hFbm _ _).add (hFbm _ _)).add (hFbm _ _)).add (hFbm _ _)
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω ↦ by
    simp only [hE]; linarith [hF0 (flipShells m k₀ k₁ false false ω),
      hF0 (flipShells m k₀ k₁ false true ω), hF0 (flipShells m k₀ k₁ true false ω),
      hF0 (flipShells m k₀ k₁ true true ω)]
  have hEmom : ∀ p : ℝ, 1 ≤ p → p ≤ 15 * q → eLpNorm E (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * (CE * 64 * Real.sqrt (p * γ))) := fun p hp hp15 ↦ by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
    have h4 : E = Fb false false + Fb false true + Fb true false + Fb true true := rfl
    have t1 := eLpNorm_add_le (μ := P) (f := Fb false false + Fb false true + Fb true false)
      (g := Fb true true) hp1
    have t2 := eLpNorm_add_le (μ := P) (f := Fb false false + Fb false true) (g := Fb true false) hp1
    have t3 := eLpNorm_add_le (μ := P) (f := Fb false false) (g := Fb false true) hp1
    have hb0 : 0 ≤ CE * 64 * Real.sqrt (p * γ) := by positivity
    have hsum : ENNReal.ofReal (CE * 64 * Real.sqrt (p * γ)) + ENNReal.ofReal (CE * 64 * Real.sqrt (p * γ)) +
        ENNReal.ofReal (CE * 64 * Real.sqrt (p * γ)) + ENNReal.ofReal (CE * 64 * Real.sqrt (p * γ)) =
        ENNReal.ofReal (4 * (CE * 64 * Real.sqrt (p * γ))) := by
      rw [← ENNReal.ofReal_add hb0 hb0, ← ENNReal.ofReal_add (by positivity) hb0,
        ← ENNReal.ofReal_add (by positivity) hb0]
      congr 1; ring
    rw [h4, ← hsum]
    exact t1.trans (add_le_add (t2.trans (add_le_add (t3.trans (add_le_add (hFbmom _ _ p hp hp15)
      (hFbmom _ _ p hp hp15))) (hFbmom _ _ p hp hp15))) (hFbmom _ _ p hp hp15))
  have hA0 : 0 ≤ A := by
    rw [hA]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hcstar.1.le _)
  -- the size `Θ` of the two shells
  set Mk : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    (Root.shellSize γ (m - k) (cube (0 : Vec d) m) (ω (m - k))).toReal with hMk
  have hMkm : ∀ k, Measurable (Mk k) := fun k ↦
    ((Root.measurable_shellSize γ (m - k) (cube (0 : Vec d) m)).comp
      (measurable_pi_apply (m - (k : ℤ)))).ennreal_toReal
  have hMk0 : ∀ k ω, 0 ≤ Mk k ω := fun k ω ↦ ENNReal.toReal_nonneg
  set Θk : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦ (d : ℝ) ^ 2 * 3 ^ (2 * k) * t k * Mk k ω with hΘk
  have hΘkm : ∀ k, Measurable (Θk k) := fun k ↦ (hMkm k).const_mul _
  have hΘk0 : ∀ k ω, 0 ≤ Θk k ω := fun k ω ↦
    mul_nonneg (mul_nonneg (by positivity) (ht k).1) (hMk0 k ω)
  set Θ : (ℤ → ShellField d) → ℝ := fun ω ↦ Θk k₀ ω + Θk k₁ ω with hΘ
  have hΘm : Measurable Θ := (hΘkm _).add (hΘkm _)
  have hΘ0 : ∀ ω, 0 ≤ Θ ω := fun ω ↦ add_nonneg (hΘk0 _ ω) (hΘk0 _ ω)
  have hΘkmom : ∀ k, k < K → ∀ p : ℝ, 1 ≤ p → eLpNorm (Θk k) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * 3 ^ (2 * K) * A * |Csh| * Real.sqrt p * Real.sqrt γ) := by
    intro k hkK p hp
    have h1 : Θk k = ((d : ℝ) ^ 2 * 3 ^ (2 * k) * t k) • Mk k := rfl
    have h2 := Hsh M m k hkK.le p hp
    rw [hMγ] at h2
    have hc0 : 0 ≤ (d : ℝ) ^ 2 * 3 ^ (2 * k) * t k := mul_nonneg (by positivity) (ht k).1
    rw [h1, eLpNorm_const_smul, Real.enorm_eq_ofReal hc0]
    have h3 : (d : ℝ) ^ 2 * 3 ^ (2 * k) * t k ≤ (d : ℝ) ^ 2 * 3 ^ (2 * K) * (A * Real.sqrt γ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
        (ht k).2 (ht k).1 (by positivity)
    calc ENNReal.ofReal ((d : ℝ) ^ 2 * 3 ^ (2 * k) * t k) * eLpNorm (Mk k) (ENNReal.ofReal p) P
        ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * 3 ^ (2 * K) * (A * Real.sqrt γ)) *
          ENNReal.ofReal (Csh * Real.sqrt p) := mul_le_mul' (ENNReal.ofReal_le_ofReal h3) h2
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * 3 ^ (2 * K) * (A * Real.sqrt γ)) *
          ENNReal.ofReal (|Csh| * Real.sqrt p) := mul_le_mul' le_rfl
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hΘmom : eLpNorm Θ (ENNReal.ofReal (6 * q)) P ≤ ENNReal.ofReal (Bθ * Real.sqrt γ) := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (6 * q) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have h6 : (1 : ℝ) ≤ 6 * q := by linarith
    have hb0 : 0 ≤ (d : ℝ) ^ 2 * 3 ^ (2 * K) * A * |Csh| * Real.sqrt (6 * q) * Real.sqrt γ := by
      positivity
    calc eLpNorm Θ (ENNReal.ofReal (6 * q)) P
        ≤ eLpNorm (Θk k₀) (ENNReal.ofReal (6 * q)) P + eLpNorm (Θk k₁) (ENNReal.ofReal (6 * q)) P :=
          eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * 3 ^ (2 * K) * A * |Csh| * Real.sqrt (6 * q) * Real.sqrt γ) +
          ENNReal.ofReal ((d : ℝ) ^ 2 * 3 ^ (2 * K) * A * |Csh| * Real.sqrt (6 * q) * Real.sqrt γ) :=
          add_le_add (hΘkmom _ (hk.trans hk1K) _ h6) (hΘkmom _ hk1K _ h6)
      _ = _ := by
          rw [← ENNReal.ofReal_add hb0 hb0]
          congr 1; rw [hBθ]; ring
  -- the pathwise bound, for every good realization
  set G : (ℤ → ShellField d) → ℝ := fun ω ↦ Csop * (Θ ω ^ 2 * (E ω * (1 + E ω) ^ 5)) with hG
  have hGm : Measurable G :=
    ((hΘm.pow_const 2).mul (hEm.mul ((measurable_const.add hEm).pow_const 5))).const_mul _
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω ↦ by
    have := hE0 ω
    exact mul_nonneg hCsop.le (mul_nonneg (sq_nonneg _) (mul_nonneg this (pow_nonneg (by linarith) _)))
  have hbdd : ∀ (k : ℕ) (ω : ℤ → ShellField d), Θk k ω ≤ Θ ω → sopathBdd (fun x ↦ t k • J k ω x) e (Θ ω) :=
    fun k ω hle ↦ sorate_bdd_mono (sorate_bdd_shell γ (sigmaBar M m) hσ m k ω he) hle
  have herr : ∀ (ω : ℤ → ShellField d) (b₀ b₁ : Bool), homogErrorS (1 / 64) 1 0 0
      (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ b₀ b₁ ω) 1 ≤ E ω := fun ω b₀ b₁ ↦ by
    have h : homogErrorS (1 / 64) 1 0 0 (sopathCoeff M.nu (sigmaBar M m) m k₀ k₁ b₀ b₁ ω) 1 =
        Fb b₀ b₁ ω :=
      socomp_error_scale (a := (coeffField M.nu m (flipShells m k₀ k₁ b₀ b₁ ω) : CoeffField d))
        (coeffField_isUniformlyElliptic M.nu_pos m _ (cube_isDomain 0 m).2.1) hσ (by norm_num)
    have h0 : ∀ b₀ b₁, 0 ≤ Fb b₀ b₁ ω := fun _ _ ↦ hF0 _
    rw [h, hE]
    cases b₀ <;> cases b₁ <;>
      linarith [h0 false false, h0 false true, h0 true false, h0 true true]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono_ae
    (g := fun ω ↦ ENNReal.ofReal (G ω) ^ q) ?_) (by positivity)) ?_
  · filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    exact Hsop M γ m k₀ k₁ hk ω hω e he (E ω) (Θ ω) (hΘ0 ω) (herr ω)
      (hbdd k₀ ω (le_add_of_nonneg_right (hΘk0 _ ω)))
      (hbdd k₁ ω (le_add_of_nonneg_left (hΘk0 _ ω)))
  rw [← sorate_eLpNorm_eq hGm hG0 hq0]
  -- Hölder with the exponent `3q` for `Θ²`, `ℰ` and `(1+ℰ)⁵`
  have hBθ0 : 0 ≤ Bθ := by rw [hBθ]; positivity
  have hBE0 : 0 ≤ BE := by rw [hBE]; positivity
  have hBE'0 : 0 ≤ BE' := by rw [hBE']; positivity
  have hγ0 := Real.sqrt_nonneg γ
  have hY : eLpNorm E (ENNReal.ofReal (3 * q)) P ≤ ENNReal.ofReal (BE * Real.sqrt γ) := by
    refine (hEmom (3 * q) (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), hBE]
    congr 1; ring
  have hE15 : eLpNorm E (ENNReal.ofReal (15 * q)) P ≤ ENNReal.ofReal (BE' * Real.sqrt γ) := by
    refine (hEmom (15 * q) (by linarith) le_rfl).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), hBE']
    congr 1; ring
  refine (sorate_assembly (μ := P) hEm hΘm hE0 hΘ0 (by linarith) hCsop.le (mul_nonneg hBθ0 hγ0)
    (mul_nonneg hBE0 hγ0) (mul_nonneg hBE'0 hγ0) hΘmom hY hE15).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have h32 : γ ^ (3 / 2 : ℝ) = γ * Real.sqrt γ := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hγ, Real.rpow_one]
  have hr1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h5 : (1 + BE' * Real.sqrt γ) ^ 5 ≤ (1 + BE') ^ 5 :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_of_le_one_right hBE'0 hr1)) _
  have e : Csop * (Bθ * Real.sqrt γ) ^ 2 * (BE * Real.sqrt γ) =
      Csop * Bθ ^ 2 * BE * (γ * Real.sqrt γ) := by
    rw [mul_pow, hsq]; ring
  rw [h32, e]
  calc Csop * Bθ ^ 2 * BE * (γ * Real.sqrt γ) * (1 + BE' * Real.sqrt γ) ^ 5
      ≤ Csop * Bθ ^ 2 * BE * (γ * Real.sqrt γ) * (1 + BE') ^ 5 :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (mul_nonneg hCsop.le (sq_nonneg _)) hBE0)
          (mul_nonneg hγ.le hγ0))
    _ = Csop * Bθ ^ 2 * BE * (1 + BE') ^ 5 * (γ * Real.sqrt γ) := by ring

end

end IntermittentField
