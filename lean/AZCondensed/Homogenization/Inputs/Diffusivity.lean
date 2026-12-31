module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.sizeDelta
public import AZCondensed.Frozen.Defs.cube
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.LocalCube.Parameters
import Algsuperdiff.Frozen.Section3.InductionBounds
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Mathlib.Analysis.Complex.Exponential

/-! # Scalar diffusivity and forcing budgets

Adapted from `AnomalousScaling/Prelim/HomogModel/Diffusivity.lean`,
`AnomalousScaling/Prelim/Count/Diffusivity.lean` and `AnomalousScaling/Prelim/RegAB/Size.lean`.
-/

public section

open Homogenization MeasureTheory Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed

private theorem inverse_diffusivity_bound {γ c ν σ : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hσ : 0 < σ) {l : ℤ}
    (h : Real.sqrt (ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) ≤ 5 / 4 * σ) :
    σ⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤ 5 / 4 * c ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  have hroot : Real.sqrt c * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
      Real.sqrt (ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := by
    calc
      _ = Real.sqrt (c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ c * γ⁻¹), Real.sqrt_mul hc.le,
          Real.sqrt_inv, Real.sqrt_eq_rpow ((3 : ℝ) ^ (2 * γ * (l : ℝ))),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        rw [show (2 * γ * (l : ℝ)) * (1 / 2) = γ * (l : ℝ) by ring]
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ν))
  have hs := Real.sqrt_pos.2 hγ
  have hsc := Real.sqrt_pos.2 hc
  have hkey := mul_le_mul_of_nonneg_right (hroot.trans h) hs.le
  rw [show Real.sqrt c * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) * Real.sqrt γ =
    Real.sqrt c * (3 : ℝ) ^ (γ * (l : ℝ)) by field_simp] at hkey
  rw [Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow, ← div_eq_inv_mul, div_le_iff₀ hσ]
  calc
    (3 : ℝ) ^ (γ * (l : ℝ)) = (Real.sqrt c)⁻¹ *
        (Real.sqrt c * (3 : ℝ) ^ (γ * (l : ℝ))) := by field_simp
    _ ≤ (Real.sqrt c)⁻¹ * (5 / 4 * σ * Real.sqrt γ) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = _ := by ring

private theorem sigmaBar_scalar_approximation (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ m : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  obtain ⟨K, hK, hABK⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let C := max 1 (K * cstar⁻¹ ^ 2)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨δ, hδ, hsmall⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := C) (q := 1) (eps := 1 / 4) (by linarith) (by norm_num) (by norm_num)
  let gate := K⁻¹ ^ 10 * cstar ^ 10
  have hgate : 0 < gate := by dsimp [gate]; positivity
  refine ⟨C, min (1 / 4) (min gate δ), hC, lt_min (by norm_num) (lt_min hgate hδ),
    min_le_left _ _, ?_⟩
  intro γ hγ hg M hM m
  obtain ⟨hγM, hcM, _⟩ := hM
  have hg' : M.gamma ≤ K⁻¹ ^ 10 * (Disorder.cstar M) ^ 10 := by
    rw [hγM, hcM]
    exact hg.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha := (hABK M hg').2 m
  rw [hγM, hcM] at ha
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  change |sigmaBar M m - Real.sqrt (M.nu ^ 2 +
    cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ)))| ≤
      K * cstar⁻¹ ^ 2 * Real.sqrt γ * |Real.log γ| * sigmaBar M m at ha
  have hrel : |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ *
    (3 : ℝ) ^ (2 * γ * (m : ℝ))) / sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| := by
    rw [← div_self hσ.ne', ← sub_div, abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    exact ha.trans (by gcongr; exact le_max_right _ _)
  have hr := hsmall γ hγ (hg.trans ((min_le_right _ _).trans (min_le_right _ _)))
  change C * (Real.sqrt γ * |Real.log γ| ^ (1 : ℝ)) ≤ 1 / 4 at hr
  rw [Real.rpow_one, ← mul_assoc] at hr
  refine ⟨hrel, hr, inverse_diffusivity_bound (ν := M.nu) hγ hc hσ ?_⟩
  have hb := (abs_le.mp (hrel.trans hr)).1
  apply (div_le_iff₀ hσ).mp
  linarith only [hb]

private theorem diffusivity_comparator_ratio {γ c ν : ℝ} (hγ : 0 < γ)
    (hc : 0 < c) {l l' : ℤ} (hl : l ≤ l') :
    let S (j : ℤ) := Real.sqrt (ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (j : ℝ)))
    S l ≤ S l' ∧ S l' ≤ (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) * S l := by
  intro S
  let a := (3 : ℝ) ^ (γ * ((l' : ℝ) - l))
  have hlr : (l : ℝ) ≤ l' := by exact_mod_cast hl
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num)
    (mul_nonneg hγ.le (sub_nonneg.mpr hlr))
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  constructor
  · apply Real.sqrt_le_sqrt
    gcongr
    norm_num
  · change S l' ≤ a * S l
    have heq : (3 : ℝ) ^ (2 * γ * (l' : ℝ)) =
        a ^ 2 * (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
      congr 1
      ring
    calc
      S l' ≤ Real.sqrt (a ^ 2 * (ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)))) := by
        apply Real.sqrt_le_sqrt
        rw [heq, mul_add, show c * γ⁻¹ * (a ^ 2 * (3 : ℝ) ^ (2 * γ * (l : ℝ))) =
          a ^ 2 * (c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) by ring]
        exact add_le_add_left (le_mul_of_one_le_left (sq_nonneg ν) (one_le_pow₀ ha)) _
      _ = a * S l := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0]

private theorem relative_error_bounds {σ S r : ℝ} (hσ : 0 < σ)
    (h : |1 - S / σ| ≤ r) : (1 - r) * σ ≤ S ∧ S ≤ (1 + r) * σ := by
  have ha := abs_le.mp h
  exact ⟨(le_div_iff₀ hσ).mp (by linarith only [ha.2]),
    (div_le_iff₀ hσ).mp (by linarith only [ha.1])⟩

private theorem sigmaBar_scale_comparison (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ l l' : ℤ, l ≤ l' →
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
          2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ ∧
        1 / 2 * sigmaBar M l ≤ sigmaBar M l' ∧
        sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) * sigmaBar M l := by
  obtain ⟨C, δ, _, hδ, hδ4, hscalar⟩ := sigmaBar_scalar_approximation d hc
  refine ⟨δ, hδ, hδ4, fun γ hγ hg M hM l l' hl ↦ ?_⟩
  let S (j : ℤ) := Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (j : ℝ)))
  have hσ (j : ℤ) : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have hb (j : ℤ) : (1 - 1 / 4 : ℝ) * sigmaBar M j ≤ S j ∧
      S j ≤ (1 + 1 / 4 : ℝ) * sigmaBar M j :=
    relative_error_bounds (hσ j) ((hscalar γ hγ hg M hM j).1.trans
      (hscalar γ hγ hg M hM j).2.1)
  have hS := diffusivity_comparator_ratio (ν := M.nu) hγ hc hl
  change S l ≤ S l' ∧ S l' ≤ _ * S l at hS
  have hu := mul_le_mul_of_nonneg_left (hb l).2
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (γ * ((l' : ℝ) - l)))
  refine ⟨(hscalar γ hγ hg M hM l).2.2.trans ?_, ?_, ?_⟩
  · gcongr
    norm_num
  · linarith only [(hb l).1, (hb l').2, hS.1, hσ l]
  · nlinarith only [(hb l').1, hS.2, hu, hσ l', hσ l,
      mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (γ * ((l' : ℝ) - l))) (hσ l).le]

private theorem block_log_bounds {γ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) :
    1 ≤ (blockLength γ : ℝ) ∧
    |Real.log γ| ≤ (4 / 3 : ℝ) * Real.log 3 * (blockLength γ : ℝ) ∧
    Real.log 3 * (blockLength γ : ℝ) ≤
      (3 / 4 + Real.log 3) * |Real.log γ| := by
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hlog : 1 ≤ |Real.log γ| := by
    have h : Real.log γ ≤ -1 := by
      rw [Real.log_le_iff_le_exp hγ, Real.exp_neg]
      exact hγ4.trans (by
        rw [one_div]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num)))
    exact le_abs.2 (Or.inr (by linarith only [h]))
  have hceil := Int.le_ceil ((3 / 4 : ℝ) * |Real.logb 3 γ|)
  have hlt := Int.ceil_lt_add_one ((3 / 4 : ℝ) * |Real.logb 3 γ|)
  change (3 / 4 : ℝ) * |Real.logb 3 γ| ≤ (blockLength γ : ℝ) at hceil
  change (blockLength γ : ℝ) < (3 / 4 : ℝ) * |Real.logb 3 γ| + 1 at hlt
  rw [Real.logb, abs_div, abs_of_pos h3] at hceil hlt
  have hpos : (0 : ℝ) < blockLength γ :=
    (mul_pos (by norm_num) (div_pos (zero_lt_one.trans_le hlog) h3)).trans_le hceil
  have h1 : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show 1 ≤ blockLength γ by exact_mod_cast hpos)
  have hb := mul_le_mul_of_nonneg_right hceil h3.le
  have hu := mul_le_mul_of_nonneg_right hlt.le h3.le
  rw [mul_assoc, div_mul_cancel₀ _ h3.ne'] at hb
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ h3.ne', one_mul] at hu
  refine ⟨h1, by linarith only [hb], ?_⟩
  nlinarith only [hu, mul_le_mul_of_nonneg_left hlog h3.le]

private theorem sigmaBar_nearby_scale_comparison (d : ℕ) (J : ℕ) (hJ : 64 ≤ J)
    {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ l l' : ℤ, l ≤ l' → l' - l ≤ 3 * (J : ℤ) * blockLength γ →
        |sigmaBar M l' / sigmaBar M l - 1| ≤ C * Real.sqrt γ * (blockLength γ : ℝ) := by
  obtain ⟨A, δ, hA, hδ, hδ4, hscalar⟩ := sigmaBar_scalar_approximation d hc
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  let K := 3 * (J : ℝ) * (3 / 4 + Real.log 3)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨ε, hε, hsmall⟩ := Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
    (K := K) (q := 1) (eps := 1) hK.le (by norm_num) zero_lt_one
  let C := 12 * A * Real.log 3 + 12 * (J : ℝ) * Real.log 3
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, min δ ε, hC, lt_min hδ hε, (min_le_left _ _).trans hδ4, ?_⟩
  intro γ hγ hg M hM l l' hl hgap
  have hgδ := hg.trans (min_le_left _ _)
  have hb := block_log_bounds hγ (hgδ.trans hδ4)
  have hsγ : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by
    rw [pow_two]
    exact mul_le_of_le_one_right hγ.le (hgδ.trans (hδ4.trans (by norm_num))))
  let t := γ * ((l' : ℝ) - l) * Real.log 3
  have hgap0 : 0 ≤ (l' : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hl)
  have hgap' : (l' : ℝ) - l ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by
    exact_mod_cast hgap
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ 3 * (J : ℝ) * Real.log 3 * Real.sqrt γ * (blockLength γ : ℝ) := by
    calc
      t ≤ Real.sqrt γ * (3 * (J : ℝ) * (blockLength γ : ℝ)) * Real.log 3 := by
        dsimp [t]
        gcongr
      _ = _ := by ring
  have ht1 : t ≤ 1 := by
    have h := hsmall γ hγ (hg.trans (min_le_right _ _))
    change K * (Real.sqrt γ * |Real.log γ| ^ (1 : ℝ)) ≤ 1 at h
    rw [Real.rpow_one] at h
    refine ht.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hb.2.2
      (show 0 ≤ 3 * (J : ℝ) * Real.sqrt γ by positivity)
    dsimp [K] at h
    nlinarith only [hmul, h]
  let a := (3 : ℝ) ^ (γ * ((l' : ℝ) - l))
  have ha : a = Real.exp t := by
    dsimp [a, t]
    rw [Real.rpow_def_of_pos three_pos]
    congr 1
    ring
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_exp ht0
  have ha3 : a ≤ 3 := by
    rw [ha]
    exact (Real.exp_le_exp.mpr ht1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hdiff : a - 1 ≤ 2 * t := by
    have h := Real.abs_exp_sub_one_le (show |t| ≤ 1 by rwa [abs_of_nonneg ht0])
    rwa [← ha, abs_of_nonneg (sub_nonneg.mpr ha1), abs_of_nonneg ht0] at h
  let r := A * Real.sqrt γ * |Real.log γ|
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ 1 / 4 := (hscalar γ hγ hgδ M hM l).2.1
  have hσ (j : ℤ) : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  let S (j : ℤ) := Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (j : ℝ)))
  have hbnd (j : ℤ) : (1 - r) * sigmaBar M j ≤ S j ∧ S j ≤ (1 + r) * sigmaBar M j :=
    relative_error_bounds (hσ j) (hscalar γ hγ hgδ M hM j).1
  have hS := diffusivity_comparator_ratio (ν := M.nu) hγ hc hl
  change S l ≤ S l' ∧ S l' ≤ a * S l at hS
  let u := sigmaBar M l' / sigmaBar M l
  have hu : 0 ≤ u := div_nonneg (hσ l').le (hσ l).le
  have hlo : 1 - r ≤ (1 + r) * u := by
    dsimp [u]
    rw [← mul_div_assoc, le_div_iff₀ (hσ l)]
    exact (hbnd l).1.trans (hS.1.trans (hbnd l').2)
  have hhi : (1 - r) * u ≤ a * (1 + r) := by
    dsimp [u]
    rw [← mul_div_assoc, div_le_iff₀ (hσ l), mul_assoc]
    exact (hbnd l').1.trans (hS.2.trans (mul_le_mul_of_nonneg_left (hbnd l).2
      (zero_le_one.trans ha1)))
  have hlow : -(2 * r) ≤ u - 1 := by
    by_cases h : 1 ≤ u
    · linarith only [h, hr0]
    · nlinarith only [hlo, mul_nonneg hr0 (sub_nonneg.mpr (le_of_not_ge h))]
  have hhigh : u - 1 ≤ 8 * r + 4 * t := by
    by_cases h : 1 ≤ u
    · have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - r by linarith only [hr])
        (sub_nonneg.mpr h)
      have h2 := mul_le_mul_of_nonneg_right ha3 hr0
      nlinarith only [hhi, h1, h2, hdiff]
    · linarith only [h, hr0, ht0]
  have hrr : r ≤ (4 / 3 : ℝ) * A * Real.log 3 * Real.sqrt γ * (blockLength γ : ℝ) := by
    dsimp [r]
    calc
      _ ≤ A * Real.sqrt γ * ((4 / 3 : ℝ) * Real.log 3 * (blockLength γ : ℝ)) := by gcongr; exact hb.2.1
      _ = _ := by ring
  change |u - 1| ≤ _
  rw [abs_le]
  have H' := mul_nonneg (mul_nonneg (show 0 ≤ A by linarith) h3.le)
    (mul_nonneg (Real.sqrt_nonneg γ) (zero_le_one.trans hb.1))
  dsimp [C]
  constructor <;> nlinarith only [hlow, hhigh, hrr, ht, H', ht0]

private theorem forcing_holder_mono {d : ℕ} {Q W : Set (Vec d)}
    (hQW : Q ⊆ W) (g : Vec d → Vec d) :
    holderHalfSeminorm Q g ≤ holderHalfSeminorm W g := by
  unfold holderHalfSeminorm
  refine le_iInf₂ fun g' hg ↦ ?_
  refine (iInf₂_le g' (hg.filter_mono (ae_mono (Measure.restrict_mono hQW le_rfl)))).trans ?_
  exact iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦
    le_iSup_of_le x (le_iSup_of_le (hQW hx) (le_iSup_of_le y
      (le_iSup_of_le (hQW hy) (le_iSup_of_le hxy le_rfl))))

private theorem sizeDelta_descent (d : ℕ) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (k j : ℤ), k ≤ j → ∀ (Q W : Set (Vec d)), Q ⊆ W → ∀ g : Vec d → Vec d,
        sizeDelta M k Q g ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℝ) - k) / 2)) *
            (sigmaBar M j / sigmaBar M k)) * sizeDelta M j W g ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℝ) - k) / 2)) *
            (sigmaBar M j / sigmaBar M k)) * sizeDelta M j W g ≤
          ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j : ℝ) - k))) *
            sizeDelta M j W g := by
  obtain ⟨δ, hδ, hδ4, hcomp⟩ := sigmaBar_scale_comparison d hc
  refine ⟨δ, hδ, hδ4, fun γ hγ hg M hM k j hkj Q W hQW g ↦ ?_⟩
  have hk : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hj : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have h3 : (3 : ℝ) ^ ((k : ℝ) / 2) =
      (3 : ℝ) ^ (-(((j : ℝ) - k) / 2)) * (3 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    ring
  have hcoef : (sigmaBar M k)⁻¹ * (3 : ℝ) ^ ((k : ℝ) / 2) =
      ((3 : ℝ) ^ (-(((j : ℝ) - k) / 2)) * (sigmaBar M j / sigmaBar M k)) *
        ((sigmaBar M j)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2)) := by
    rw [h3]
    field_simp
  constructor
  · rw [sizeDelta, sizeDelta, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hcoef]
    exact mul_le_mul' le_rfl (forcing_holder_mono hQW g)
  · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h : sigmaBar M j / sigmaBar M k ≤ 2 * (3 : ℝ) ^ (γ * ((j : ℝ) - k)) :=
      (div_le_iff₀ hk).2 (hcomp γ hγ hg M hM k j hkj).2.2
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [← mul_assoc, mul_comm ((3 : ℝ) ^ _) 2, mul_assoc, ← Real.rpow_add three_pos]
    congr 2
    ring

/-- Equation (3.18).
The scalar estimate compares the homogenized diffusivity with the explicit square-root expression. -/
theorem sigmaBar_approximation (d : ℕ) (hd : 2 ≤ d) :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ,
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  have _hd := hd
  obtain ⟨J, hJ, _, _⟩ := Prelim.exists_homogenization_scale_separation d
  refine ⟨J, hJ, fun cstar hc _ ↦ ?_⟩
  obtain ⟨C, δ, hC, hδ, hδ4, h⟩ := sigmaBar_scalar_approximation d hc
  exact ⟨C, δ, hC, hδ, hδ4, fun γ hγ hγδ M hM _ ↦ h γ hγ hγδ M hM⟩

/-- Equation (3.21).
The inverse bound and the two-sided comparison hold uniformly across ordered scales. -/
theorem sigmaBar_scale_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ l l' : ℤ, l ≤ l' →
      (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
        2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ ∧
      (1 / 2 : ℝ) * sigmaBar M l ≤ sigmaBar M l' ∧
      sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' - l : ℤ) : ℝ)) * sigmaBar M l := by
  have _hd := hd
  obtain ⟨J, hJ, _, _⟩ := Prelim.exists_homogenization_scale_separation d
  refine ⟨J, hJ, fun cstar hc _ ↦ ?_⟩
  obtain ⟨δ, hδ, hδ4, h⟩ := sigmaBar_scale_comparison d hc
  refine ⟨1, δ, le_rfl, hδ, hδ4, fun γ hγ hγδ M hM _ l l' hll' ↦ ?_⟩
  simpa only [Int.cast_sub] using h γ hγ hγδ M hM l l' hll'

/-- Equation (3.22).
The relative change is bounded by the square root of the disorder times the block length. -/
theorem sigmaBar_ratio_sub_one_le (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ l l' : ℤ, l ≤ l' → l' - l ≤ 3 * (J : ℤ) * blockLength γ →
      |sigmaBar M l' / sigmaBar M l - 1| ≤
        C * Real.sqrt γ * (blockLength γ : ℝ) := by
  have _hd := hd
  intro cstar hc _
  obtain ⟨C, δ, hC, hδ, hδ4, h⟩ := sigmaBar_nearby_scale_comparison d J hJ hc
  refine ⟨max 1 C, δ, le_max_left _ _, hδ, hδ4, fun γ hγ hγδ M hM _ l l' hl hgap ↦ ?_⟩
  exact (h γ hγ hγδ M hM l l' hl hgap).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg γ)) (zero_le_one.trans (block_log_bounds hγ (hγδ.trans hδ4)).1))

/-- Equation (3.23). Restriction of the forcing seminorm gives both normalized budget inequalities. -/
theorem sizeDelta_le_of_cube_subset (d : ℕ) (hd : 2 ≤ d) :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z y : Vec d) (k j : ℤ) (g : Vec d → Vec d),
      cube z k ⊆ cube y j →
      sizeDelta M k (cube z k) g ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
          (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
          (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ≤
        ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - k : ℤ) : ℝ))) *
          sizeDelta M j (cube y j) g := by
  obtain ⟨J, hJ, _, _⟩ := Prelim.exists_homogenization_scale_separation d
  refine ⟨J, hJ, fun cstar hc _ ↦ ?_⟩
  obtain ⟨δ, hδ, hδ4, h⟩ := sizeDelta_descent d hc
  refine ⟨1, δ, le_rfl, hδ, hδ4, fun γ hγ hγδ M hM _ z y k j g hsub ↦ ?_⟩
  have hV : 0 < (volume (cube y j)).toReal := by rw [Prelim.volume_cube_toReal]; positivity
  have hvol := ENNReal.toReal_mono (ENNReal.toReal_pos_iff.1 hV).2.ne (measure_mono hsub)
  rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal] at hvol
  have hkj : k ≤ j := by
    by_contra! h
    exact (not_lt_of_ge hvol) (pow_lt_pow_left₀
      (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) h) (by positivity)
      (by omega : d ≠ 0))
  simpa only [Int.cast_sub, neg_div] using h γ hγ hγδ M hM k j hkj (cube z k) (cube y j) hsub g

end AZCondensed
