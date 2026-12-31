module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Second.Pathwise.Equation
public import QuenchedIntermittency.Gaussian.Support.Covariance
import QuenchedIntermittency.Gaussian.Density.OrbitDensity
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Local divergence approximation by the Gaussian support

Take the real part of a finite complex linear combination in the Fourier approximation.
It is the divergence of a smooth compactly supported shell in the real Gaussian support.
The weighted estimate then gives a common tolerance for the first three derivative norms.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency.Separation
open scoped FourierTransform SchwartzMap Matrix.Norms.Elementwise

namespace QuenchedIntermittency

namespace Gaussian

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => EuclideanSpace ℂ (Fin d)

private noncomputable def densityReadReal : H →L[ℝ] Vec d :=
  densityCoordinates.toContinuousLinearMap.comp euclideanRe

private theorem density_real_norm_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : 𝓢(E, H)) (k : ℕ), k ≤ 2 → ∀ x : Vec d,
      ‖iteratedFDeriv ℝ k (densityReadReal ∘ ⇑g ∘ densityCoordinates.symm) x‖ ≤
        B * ‖iteratedFDeriv ℝ k g (densityCoordinates.symm x)‖ := by
  let L : H →L[ℝ] Vec d := densityReadReal
  let A : Vec d →L[ℝ] E := densityCoordinates.symm.toContinuousLinearMap
  let B : ℝ := max 1 ‖L‖ * (max 1 ‖A‖) ^ 2
  have hB : 0 < B := by
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  refine ⟨B, hB, fun g k hk x ↦ ?_⟩
  have hGA := g.smooth'.comp A.contDiff
  have h₁ := L.norm_iteratedFDeriv_comp_left (x := x) (n := k) hGA.contDiffAt
    (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))
  change ‖iteratedFDeriv ℝ k (L ∘ ⇑g ∘ A) x‖ ≤ _
  refine h₁.trans ?_
  rw [A.iteratedFDeriv_comp_right g.smooth' x (by simp)]
  refine (mul_le_mul_of_nonneg_left
    ((iteratedFDeriv ℝ k g (A x)).norm_compContinuousLinearMap_le (fun _ ↦ A))
    (norm_nonneg L)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    ‖L‖ * (‖iteratedFDeriv ℝ k g (A x)‖ * ‖A‖ ^ k) =
        (‖L‖ * ‖A‖ ^ k) * ‖iteratedFDeriv ℝ k g (A x)‖ := by ring
    _ ≤ B * ‖iteratedFDeriv ℝ k g (A x)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      refine mul_le_mul (le_max_right 1 ‖L‖) ?_ (pow_nonneg (norm_nonneg _) _) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg A) (le_max_right 1 ‖A‖) k).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖A‖) hk)

private theorem density_span_real_shell (M : ABKModel d) (hR : IsRotationInvariant M)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) (f : ShellField d)
    (hfS : f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1)
    {g : 𝓢(E, H)} (hmem : g ∈ Submodule.span ℂ (Set.range (densityOrbitSchwartz f hf hfc))) :
    ∀ c : ℂ, ∃ t : ShellField d, t ∈ (ShellField.zeroShellLaw M.P).toMeasure.support ∧
      ContDiff ℝ (⊤ : ℕ∞) t.val.1 ∧ HasCompactSupport t.val.1 ∧
      ∀ x : Vec d, densityReadReal ((c • g) (densityCoordinates.symm x)) = sopathDiv t.val.1 x := by
  induction hmem using Submodule.span_induction with
  | mem g hm =>
    obtain ⟨⟨R, y⟩, rfl⟩ := hm
    intro c
    let r := densityRotateShell R f
    let v := densityCoordinates (-y)
    let t := ShellField.translate v r
    have ht := densityTranslateShell_smooth_compact v r
      (densityRotateShell_smooth_compact R f hf hfc).1
      (densityRotateShell_smooth_compact R f hf hfc).2
    have htS : t ∈ (ShellField.zeroShellLaw M.P).toMeasure.support :=
      shellZero_translate_mem_support M v (densityRotateShell_mem_support M hR R hfS)
    refine ⟨ShellField.scale c.re t, shellZero_scale_mem_support M hg _ htS, ?_, ?_, ?_⟩
    · exact ht.1.const_smul c.re
    · exact ht.2.smul_left
    · intro x
      funext i
      have hr : densityReadReal ((c • densityOrbitSchwartz f hf hfc (R, y))
          (densityCoordinates.symm x)) i = c.re * sopathDiv t.val.1 x i := by
        change (euclideanRe ((c • densityOrbitSchwartz f hf hfc (R, y))
          (densityCoordinates.symm x)) i) = _
        unfold densityOrbitSchwartz
        simp only [smul_apply, euclideanRe_apply, PiLp.smul_apply, smul_eq_mul,
          densitySchwartz_apply, densityCoordinates.apply_symm_apply, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, t, v, r]
      simp only [hr, sopathDiv_shell_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [ShellField.scale_deriv]
  | zero =>
    intro c
    refine ⟨ShellField.zero d, shellZero_zero_mem_support M hg, contDiff_const,
      HasCompactSupport.zero, ?_⟩
    intro x
    funext j
    simp [sopathDiv_shell_apply, ShellField.zero_deriv]
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    intro c
    obtain ⟨t₁, ht₁S, ht₁, ht₁c, he₁⟩ := ih₁ c
    obtain ⟨t₂, ht₂S, ht₂, ht₂c, he₂⟩ := ih₂ c
    refine ⟨ShellField.add t₁ t₂, shellZero_add_mem_support M hg ht₁S ht₂S,
      ht₁.add ht₂, ht₁c.add ht₂c, ?_⟩
    intro x
    rw [smul_add, add_apply, map_add, he₁, he₂]
    funext j
    simp [sopathDiv_shell_apply, ShellField.add_deriv, Finset.sum_add_distrib]
  | smul a g _ ih =>
    intro c
    simpa only [smul_smul] using ih (c * a)

end Gaussian

open Gaussian

/-- Lemma 9.6 (`l.f.dense`): the divergence of every smooth compactly supported skew field is
approximated in the norm of `C²(ℝ^d)` by the divergences of smooth compactly supported elements of
the closed support of the Gaussian shell `𝐠₀`. The one number `δ' < δ` bounds the difference and its
first two derivatives at every point of `ℝ^d`, so the uniform norm of each of the three derivatives
over `ℝ^d` is less than `δ`. -/
theorem exists_gaussianSupport_div_approx_C2 (d : ℕ) (hd : 2 ≤ d) (γ cG : ℝ) (hcG : 0 < cG)
    (Mg : ABKModel d) (hMg : IsShellModel Mg γ cG) (hRg : IsRotationInvariant Mg)
    (hgauss : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    (h : Vec d → Mat d) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hskew : ∀ x i j, h x i j = -h x j i) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ShellField d, s ∈ (ShellField.zeroShellLaw Mg.P).toMeasure.support ∧
      ContDiff ℝ (⊤ : ℕ∞) s.val.1 ∧ HasCompactSupport s.val.1 ∧
      ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x : Vec d,
        ‖iteratedFDeriv ℝ k (fun y ↦ sopathDiv s.val.1 y - sopathDiv h y) x‖ ≤ δ' := by
  let E := EuclideanSpace ℝ (Fin d)
  let H := EuclideanSpace ℂ (Fin d)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hg : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure := hgauss
  obtain ⟨w, hwS, hw, hwc, hdiv⟩ := exists_shellZero_smooth_compact_nonzero_div Mg hRg hMg.2.2 hg
  obtain ⟨y, ξ, hξ, hreal⟩ := densityTranslateShell_exists_re_ne_zero w hw hwc hdiv
  let f := ShellField.translate (densityCoordinates y) w
  have hf := densityTranslateShell_smooth_compact (densityCoordinates y) w hw hwc
  have hfS : f ∈ (ShellField.zeroShellLaw Mg.P).toMeasure.support :=
    shellZero_translate_mem_support Mg _ hwS
  have hskew' (x : Vec d) : (h x).transpose = -h x := Matrix.ext fun i j ↦ hskew x j i
  let s : ℝ := d + 3 + cG
  have hs : (Module.finrank ℝ E : ℝ) < 2 * (s - (2 : ℕ)) := by
    simp only [E, finrank_euclideanSpace_fin, Nat.cast_ofNat, s]
    linarith [show (0 : ℝ) ≤ d by positivity, hcG]
  obtain ⟨C, hC, hbound⟩ := iteratedFDeriv_le_norm_weightedFourier (V := E) (F := H) 2 s hs
  obtain ⟨B, hB, hread⟩ := density_real_norm_bound (d := d)
  let ε := (δ / 2) / (B * C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g, hgspan, hgclose⟩ :=
    densityOrbit_approx s f hf.1 hf.2 ⟨ξ, hξ, hreal⟩ h hh hhc hskew' ε hε
  obtain ⟨t, htS, ht, htc, hrealg⟩ := density_span_real_shell Mg hRg hg f hfS hf.1 hf.2 hgspan 1
  let bh := sopathDiv_smooth_compact hh hhc
  let G := densitySchwartz bh.1 bh.2
  have he : densityReadReal ∘ ⇑(g - G) ∘ densityCoordinates.symm =
      fun x ↦ sopathDiv t.val.1 x - sopathDiv h x := by
    funext x
    have hG : densityReadReal (G (densityCoordinates.symm x)) = sopathDiv h x := by
      funext i
      change euclideanRe (G (densityCoordinates.symm x)) i = _
      simp only [G, euclideanRe_apply, densitySchwartz_apply,
        densityCoordinates.apply_symm_apply, Complex.ofReal_re]
    simpa only [Function.comp_apply, sub_apply, map_sub, hG] using
      congrArg (· - sopathDiv h x) (by simpa only [one_smul] using hrealg x)
  refine ⟨t, htS, ht, htc, δ / 2, half_pos hδ, half_lt_self hδ, fun k hk x ↦ ?_⟩
  rw [← he]
  calc
    _ ≤ B * ‖iteratedFDeriv ℝ k (g - G : 𝓢(E, H)) (densityCoordinates.symm x)‖ :=
      hread (g - G) k hk x
    _ ≤ B * (C * ‖(weightedFourier s (g - G)).toLp 2 volume‖) :=
      mul_le_mul_of_nonneg_left (hbound (g - G) k hk (densityCoordinates.symm x)) hB.le
    _ ≤ δ / 2 := by
      rw [← mul_assoc, ← le_div_iff₀' (mul_pos hB hC)]
      exact hgclose.le

/-- Smooth compactly supported skew divergences can be approximated in the three
uniform derivative norms on the closed unit cube by smooth compactly supported shells
in the Gaussian shell-zero support. -/
theorem gaussianSupport_div_approx_unitCube_lib (d : ℕ) (hd : 2 ≤ d) (γ cG : ℝ) (hcG : 0 < cG)
    (Mg : ABKModel d) (hMg : IsShellModel Mg γ cG) (hRg : IsRotationInvariant Mg)
    (hgauss : IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦
        (ω t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) Mg.P.toMeasure)
    (h : Vec d → Mat d) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hskew : ∀ x i j, h x i j = -h x j i) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ShellField d, s ∈ (ShellField.zeroShellLaw Mg.P).toMeasure.support ∧
      ContDiff ℝ (⊤ : ℕ∞) s.val.1 ∧ HasCompactSupport s.val.1 ∧
      ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ closure (cube (0 : Vec d) 0),
        ‖iteratedFDeriv ℝ k (fun y ↦ sopathDiv s.val.1 y - sopathDiv h y) x‖ ≤ δ' := by
  obtain ⟨s, hs, hss, hsc, δ', h0, h1, hb⟩ :=
    exists_gaussianSupport_div_approx_C2 d hd γ cG hcG Mg hMg hRg hgauss h hh hhc hskew δ hδ
  exact ⟨s, hs, hss, hsc, δ', h0, h1, fun k hk x _ ↦ hb k hk x⟩

end QuenchedIntermittency
