module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Law
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.ShellFields
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import QuenchedIntermittency.Ext.UpdB.Covariance.Spec
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Boxes
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Covariance
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Independence
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Mean
import QuenchedIntermittency.Ext.UpdB.Shells.Cancellation
import QuenchedIntermittency.Ext.UpdB.Shells.DivergenceCube
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianLimit

/-! # Divergence-form shells have no integrated covariance

Step C1 of `sections/13-bshells.tex` (line 294), the first clause of Theorem 3.23(a): for bounded
divergence-form shells `σ₀² = 0`. Otherwise the law tilted at all the sites of a large cube `cu_R` has a mean
field with integral at least `c 3^{dR}` over `cu_R`, while the tilted shells are still of divergence form, so
that the integral is at most `C 3^{(d-1)R}`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency

namespace ShellTilt

variable {d : ℕ}

private theorem volumeReal_cube (R : ℤ) : volume.real (cube (0 : Vec d) R) = ((3 : ℝ) ^ R) ^ d := by
  rw [Measure.real, volume_cube, cubeVolume_eq_pow_scale]
  simp [originCube]

private theorem abs_entry_le_of_divForm {j : ShellField d} {M₁ : ℝ} (h : IsDivFormShell j M₁)
    (x : Vec d) (a b : Fin d) : |j x a b| ≤ M₁ := by
  have h₁ := h.1 x
  have a₁ := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j x)
  have a₂ := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j x)
  exact (Book.Ch02.abs_entry_le_matrixOperatorNorm _ a b).trans (by linarith)

/-- The integral of a divergence-form shell over `cu_R` is at most `2 d M₁ 3^{(d-1)R}`. -/
theorem abs_setIntegral_cube_le_of_divForm {j : ShellField d} {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (h : IsDivFormShell j M₁) (R : ℤ) (a b : Fin d) :
    |∫ x in cube (0 : Vec d) R, j x a b| ≤
      ((3 : ℝ) ^ R) ^ d * ((d : ℝ) * M₁ * (2 / (3 : ℝ) ^ R)) := by
  obtain ⟨T, hTm, hTb, hdiv⟩ := h.2
  have hc : Continuous fun x ↦ j x a b := (ShellField.contDiff_two j).continuous.matrix_elem a b
  have hb := divForm_cube_pairing_bound (T := fun c x ↦ T x a b c) (g := fun _ ↦ 1) hc
    contDiff_const (fun c ↦ (show Continuous fun u : Fin d → Fin d → Fin d → ℝ ↦ u a b c from
      (continuous_apply c).comp ((continuous_apply b).comp
        (continuous_apply a))).comp_aestronglyMeasurable hTm)
    hM₁ hM₁ zero_le_one (abs_entry_le_of_divForm h · a b) (fun _ ↦ abs_one.le) (D := 0)
    (fun x c ↦ by simp) (ae_potential_entry_le hM₁ hTm hTb a b)
    (fun φ hφ hφc ↦ hdiv φ hφ hφc a b) 0 R
  have hv : (0 : ℝ) < ((3 : ℝ) ^ R) ^ d := by positivity
  simp only [mul_one, zero_add, volumeAverage] at hb
  change |(volume.real (cube (0 : Vec d) R))⁻¹ * _| ≤ _ at hb
  rwa [volumeReal_cube, abs_mul, abs_of_pos (inv_pos.2 hv), inv_mul_le_iff₀ hv] at hb

/-- The same bound for the mean field of a law which charges only divergence-form shells. -/
theorem abs_setIntegral_mean_le_of_divForm {P : Measure (ShellField d)} [IsProbabilityMeasure P]
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (h : ∀ᵐ j ∂P, IsDivFormShell j M₁) (R : ℤ) (a b : Fin d) :
    |∫ x in cube (0 : Vec d) R, ∫ j : ShellField d, j x a b ∂P| ≤
      ((3 : ℝ) ^ R) ^ d * ((d : ℝ) * M₁ * (2 / (3 : ℝ) ^ R)) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cube_lt_top _ _⟩
  have hm : Measurable (Function.uncurry fun (x : Vec d) (j : ShellField d) ↦ j x a b) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun j ↦ (ShellField.contDiff_two j).continuous.matrix_elem a b)
      fun x ↦ ShellField.measurable_eval_entry x a b
  have hi : Integrable (Function.uncurry fun (x : Vec d) (j : ShellField d) ↦ j x a b)
      ((volume.restrict (cube (0 : Vec d) R)).prod P) := by
    refine .of_bound hm.aestronglyMeasurable M₁ ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
    exact abs_entry_le_of_divForm hp p.1 a b
  rw [integral_integral_swap hi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ((3 : ℝ) ^ R) ^ d *
    ((d : ℝ) * M₁ * (2 / (3 : ℝ) ^ R))) ?_).trans_eq (by rw [probReal_univ, mul_one])
  filter_upwards [h] with j hj
  exact abs_setIntegral_cube_le_of_divForm hM₁ hj R a b

/-- Step C1: `σ₀² = 0` for bounded divergence-form shells. -/
theorem integratedCovariance_eq_zero_of_divForm (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 4) {M : ABKModel d}
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (h : ∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M₁) :
    integratedCovariance (ShellField.zeroShellLaw M.P)
      (⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩ : IsModelZeroShellLaw cstar _) = 0 := by
  have hs : PointRangeDependence M := hM.2.2
  obtain ⟨_, -, hspec⟩ := integratedCovariance_spec d hd
  have hσ₀ := (hspec cstar hcstar γ hγ hγ₁ M hM hRot).2.2.2.1
  obtain ⟨C₁, hC₁, hmean⟩ := exists_mean_estimate d hd
  have hmean := hmean cstar hcstar γ hγ hγ₁ M hM hRot
  dsimp only at hσ₀ hmean
  by_contra hne
  set σ := integratedCovariance (ShellField.zeroShellLaw M.P)
    (⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩ : IsModelZeroShellLaw cstar _) with hσdef
  have hσ : 0 < σ := lt_of_le_of_ne hσ₀ (Ne.symm hne)
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : skewUnit a b a b = 1 / 2 := by simp [skewUnit, a, b]
  have hA (z : Fin d → ℤ) : IsTiltMatrix (skewUnit a b) := isTiltMatrix_skewUnit a b
  -- The strength of the tilt.
  obtain ⟨β, hβ, hβ₁, hβ₂⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ C₁ * β ^ 3 ≤ β * σ / 4 := by
    refine ⟨min (1 / 2) (σ / (4 * C₁)), by positivity, min_le_left _ _, ?_⟩
    set β := min (1 / 2) (σ / (4 * C₁))
    have h₁ : β ≤ 1 / 2 := min_le_left _ _
    have h₂ : β * (4 * C₁) ≤ σ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h₀ : 0 < β := by positivity
    have h₃ : β ^ 2 * (4 * C₁) ≤ β * (4 * C₁) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [h₀, h₁]) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (h₃.trans h₂) h₀.le]
  have hD : (0 : ℝ) < spacing d := by linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)]
  -- A large cube.
  let c : ℝ := (1 / (4 * spacing d)) ^ d * (β * σ / 4)
  have hc : 0 < c := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (4 * (spacing d : ℝ)) (2 * d * M₁ / c))
    (by norm_num : (1 : ℝ) < 3)
  have hR₁ : 4 * (spacing d : ℝ) ≤ (3 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact (le_max_left _ _).trans hn.le
  have hR₂ : 2 * d * M₁ < (3 : ℝ) ^ (n : ℤ) * c := by
    rw [zpow_natCast, ← div_lt_iff₀ hc]
    exact (le_max_right _ _).trans_lt hn
  obtain ⟨m, hm, hcard⟩ := exists_boxSites hR₁
  -- The mean field of the law tilted at all the sites of the cube.
  have := isProbabilityMeasure_shellTilt (Z := boxSites d m) (A := fun _ ↦ skewUnit a b) hs
    (fun z _ ↦ hA z) hβ.le hβ₁
  obtain ⟨_, -, hfield⟩ := exists_meanField
  obtain ⟨f, hf, hf0, -⟩ := hfield d M hs (boxSites d m) (fun _ ↦ skewUnit a b)
    (fun z _ ↦ hA z) β hβ.le hβ₁
  have hlaw : ∀ᵐ j ∂(ShellField.zeroShellLaw M.P).toMeasure, IsDivFormShell j M₁ :=
    (ae_map_iff (measurable_pi_apply 0).aemeasurable
      (isClosed_laplacianShell_divFormShell d M₁ hM₁).2.measurableSet).2 h
  have hup := abs_setIntegral_mean_le_of_divForm hM₁.le
    ((shellTilt_absolutelyContinuous M β (boxSites d m) fun _ ↦ skewUnit a b).ae_le hlaw) n a b
  have hlow : (boxSites d m).card * (β * σ / 4) ≤
      ∫ x in cube (0 : Vec d) n, ∫ j : ShellField d, j x a b
        ∂shellTilt M β (boxSites d m) fun _ ↦ skewUnit a b := by
    simp only [← hf]
    rw [setIntegral_cube_eq_sum (fun z hz ↦ siteCell_subset_cube hm hz)
      ((ShellField.contDiff_two f).continuous.matrix_elem a b)
      fun x hx ↦ by rw [hf0 x hx]; rfl, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun z hz ↦ ?_
    have hz' := (abs_le.1 (hmean (boxSites d m) (fun _ ↦ skewUnit a b) (fun z _ ↦ hA z) β hβ.le
      hβ₁ z hz a b)).1
    simp only [← hf] at hz'
    rw [hab] at hz'
    linarith
  -- The contradiction.
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (n : ℤ) := by positivity
  have h₁ : ((3 : ℝ) ^ (n : ℤ)) ^ d * c ≤
      ((3 : ℝ) ^ (n : ℤ)) ^ d * ((d : ℝ) * M₁ * (2 / (3 : ℝ) ^ (n : ℤ))) := by
    refine le_trans ?_ ((hlow.trans (le_abs_self _)).trans hup)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcard (by positivity))
    rw [← mul_assoc, ← mul_pow, mul_one_div]
  have h₂ := le_of_mul_le_mul_left h₁ (by positivity)
  rw [mul_div_assoc', le_div_iff₀ h3] at h₂
  linarith

end ShellTilt

/-- Theorem 3.23(a), first clause (`01-statements.tex:418–419`, Step C1): every law with bounded
divergence-form shells has an integrable covariance (inner and outer integrals, vanishing for `|z| ≥ √d`), and
`σ₀² = 0`. -/
theorem divForm_shells_covariance (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
    ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
    ∀ M1 : ℝ, 0 < M1 → (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let C₀ : Vec d → ShellField d → ℝ := fun z j ↦
        Matrix.trace ((j.val.1 z).transpose * j.val.1 0)
      (∀ z, Integrable (C₀ z) ρ.toMeasure) ∧
      Integrable (fun z ↦ ∫ j, C₀ z j ∂ρ.toMeasure) volume ∧
      (∀ z : Vec d, Real.sqrt d ≤ Book.Ch02.vecNorm z →
        (∫ j, C₀ z j ∂ρ.toMeasure) = 0) ∧
      integratedCovariance ρ hρ = 0) := by
  intro γ hγ hγ₁ M hM hRot M₁ hM₁ h
  obtain ⟨_, -, hspec⟩ := integratedCovariance_spec d hd
  obtain ⟨h₁, h₂, h₃, -⟩ := hspec cstar hcstar γ hγ hγ₁ M hM hRot
  exact ⟨h₁, h₂, h₃,
    ShellTilt.integratedCovariance_eq_zero_of_divForm hd hcstar hγ hγ₁ hM hRot hM₁ h⟩

end QuenchedIntermittency
