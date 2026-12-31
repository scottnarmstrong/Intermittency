module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import ScalarMultifractal.One.Diff.Moments.Independent
public import ScalarMultifractal.One.Diff.Moments.Shells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.TransferB.Measurability
import QuenchedIntermittency.Moments.Window.Resample.Ineq
import QuenchedIntermittency.Moments.Window.Resample.Moment
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import IntermittentField.Exponents.Maximal.Geometry
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.ExceptionalLeaves.Transfer

/-! # Conditional moments of the error of a window (Section 14.2, Step 2c)

Source: `sections/14b-one.tex:295-303`, (e.dif0.Zmom). Let `Z_w` be the variable `Z` of *The intermittent
field*, (11.9), for the cube of a window `w` without rotation, of scale `s ≤ l`, with the top `0`. If the
neighbourhood of `w` lies in `U` and is at distance `√d 3^l` from `ℝ^d ∖ Q`, then for
`𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)` and `1 ≤ r ≤ R`, almost surely `E[Z_w^r | 𝒢]^{1/r} ≤ C (1 + √γ H̃)³`,
`H̃ = ∑_{l<k≤0} 3^{-(1-γ)(k-l)} ζ_k(U)`. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open IntermittentField QuenchedIntermittency.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

/-- The bound of `Z` separates the part `b` of the shell sum from the error and the other part. -/
private theorem error_rpow_le {C E a b r R Z : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 + C * (1 + E + (a + b)) ^ 3) :
    Z ^ r ≤ ((1 + C) * (1 + b) ^ 3) ^ r * ((1 + E) ^ (6 * R) + (1 + a) ^ (6 * R)) := by
  have hx : 1 ≤ 1 + E := by linarith
  have hy : 1 ≤ 1 + a := by linarith
  have hxy : 1 ≤ (1 + E) * (1 + a) := one_le_mul_of_one_le_of_one_le hx hy
  have h1 : 1 + E + (a + b) ≤ (1 + b) * ((1 + E) * (1 + a)) := by
    nlinarith [mul_nonneg hE ha, mul_nonneg hb hE, mul_nonneg hb ha, mul_nonneg hb (mul_nonneg hE ha)]
  have h2 : 1 ≤ ((1 + b) * ((1 + E) * (1 + a))) ^ 3 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hxy)
  have h3 : Z ≤ (1 + C) * (1 + b) ^ 3 * ((1 + E) * (1 + a)) ^ 3 := by
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) hC
    calc Z ≤ 1 + C * ((1 + b) * ((1 + E) * (1 + a))) ^ 3 := hZ.trans (by linarith)
      _ ≤ (1 + C) * ((1 + b) * ((1 + E) * (1 + a))) ^ 3 := by nlinarith
      _ = _ := by ring
  have h5 : (((1 + E) * (1 + a)) ^ 3) ^ r ≤ (1 + E) ^ (6 * R) + (1 + a) ^ (6 * R) := by
    set m := max (1 + E) (1 + a)
    have hm : 1 ≤ m := hx.trans (le_max_left _ _)
    have h6 : ((1 + E) * (1 + a)) ^ 3 ≤ m ^ (6 : ℝ) := by
      rw [Real.rpow_ofNat, show m ^ 6 = (m * m) ^ 3 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity) (by positivity)) 3
    calc (((1 + E) * (1 + a)) ^ 3) ^ r ≤ (m ^ (6 : ℝ)) ^ r :=
          Real.rpow_le_rpow (by positivity) h6 (by linarith)
      _ = m ^ (6 * r) := (Real.rpow_mul (by positivity) _ _).symm
      _ ≤ m ^ (6 * R) := Real.rpow_le_rpow_of_exponent_le hm (by linarith)
      _ ≤ _ := by
          rcases max_choice (1 + E) (1 + a) with h | h
          · rw [show m = 1 + E from h]
            exact le_add_of_nonneg_right (by positivity)
          · rw [show m = 1 + a from h]
            exact le_add_of_nonneg_left (by positivity)
  calc Z ^ r ≤ ((1 + C) * (1 + b) ^ 3 * ((1 + E) * (1 + a)) ^ 3) ^ r :=
        Real.rpow_le_rpow hZ0 h3 (by linarith)
    _ = ((1 + C) * (1 + b) ^ 3) ^ r * (((1 + E) * (1 + a)) ^ 3) ^ r :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- A power of `1 + x` is at most a constant times `exp(c x²)`. -/
private theorem one_add_rpow_le_exp {c s : ℝ} (hc : 0 < c) (hs : 0 < s) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : ℝ, 0 ≤ x → (1 + x) ^ s ≤ K * Real.exp (c * x ^ 2) := by
  refine ⟨(s / (2 * (c / 2))) ^ (s / 2) * Real.exp c, by positivity, fun x hx ↦ ?_⟩
  refine (qiresample_rpow_le_exp (c := c / 2) (by positivity) (by linarith : 0 ≤ 1 + x) hs).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [mul_nonneg hc.le (sq_nonneg (1 - x))]

variable {d : ℕ}

/-- The variable `1 + ℰ` at equal scales of the cube and of the field. -/
private theorem one_add_qiresampleE [NeZero d] (M : ABKModel d) (z : Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) :
    1 + qiresampleE M i (N := 0) (fun _ ↦ z) ω = qiresampleZ M i i (N := 0) (fun _ ↦ z) ω := by
  have h0 : 0 ≤ homogErrorS (1 / 32) 1 z i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i) :=
    homogErrorS_nonneg (by norm_num) ..
  rw [ExceptionalLeaves.qiresampleZ_self, qiresampleE, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, zero_add, one_smul, Real.sqrt_sq h0]

/-- **(e.dif0.Zmom)**: conditional moments of the error of a window. -/
theorem exists_condLExp_windowError_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 1 ≤ C ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ w : Window d, w.rot = 1 → ∀ l : ℤ, w.scale ≤ l → l ≤ 0 →
      ∀ Q U : Set (Vec d), MeasurableSet Q →
      (∀ x ∈ w.nbhd (rhoC d + 3), ∀ x' ∈ Qᶜ, Real.sqrt d * (3 : ℝ) ^ l ≤ vecNorm (x - x')) →
      w.nbhd (rhoC d + 3) ⊆ U → Bornology.IsBounded U → ∀ r : ℝ, 1 ≤ r → r ≤ R →
      ∀ᵐ ω ∂completedLaw M, condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M)
          (fun η ↦ ENNReal.ofReal
            (qiresampleZ M w.scale 0 (N := 0) (fun _ ↦ w.centre) η) ^ r) ω ≤
        ENNReal.ofReal (C * (1 + Real.sqrt γ * exprojShellPsi γ U l 0 ω) ^ 3) ^ r := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨γ₁, Cd, hγ₁, hCd, Hd⟩ := qiresample_Z_le hd hcstar (d : ℝ)
  obtain ⟨γ₂, C₁, B, hγ₂, hC₁, hB, HZ⟩ := qiresample_Z_lintegral_le hd hcstar hd1 0
  obtain ⟨c, hc, -, Hg⟩ := windowShellSum_gaussian d
  obtain ⟨K, hK, Hexp⟩ := one_add_rpow_le_exp hc (by positivity : 0 < 6 * R)
  set A : ℝ := B ^ (6 * R) + K * 2 with hA
  have hA1 : 1 ≤ A := by
    have := Real.one_le_rpow hB (by positivity : 0 ≤ 6 * R)
    linarith
  refine ⟨min (min γ₁ γ₂) (min 1 (C₁ * (6 * R))⁻¹), (1 + Cd) * A,
    lt_min (lt_min hγ₁ hγ₂) (lt_min one_pos (by positivity)),
    one_le_mul_of_one_le_of_one_le (by linarith) hA1, ?_⟩
  intro γ M hM hrot hγ w hw l hwl hl0 Q U hQ hdist hU hUb r hr hrR
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hγ1, hγ2⟩, hγ3, hγ4⟩ := hγ
  obtain rfl : M.gamma = γ := hM.1
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hs0 := Real.sqrt_nonneg M.gamma
  have hs1 : Real.sqrt M.gamma ≤ 1 := Real.sqrt_le_one.2 hγ3
  have hW : w.carrier = cube w.centre w.scale := exmax_carrier_of_rot_one hw
  have hW1 : rotCube 1 w.centre w.scale = w.carrier := by rw [hW, compare_rotCube_one]
  have hρ : (1 : ℝ) ≤ rhoC d + 3 := by
    have : (0 : ℝ) < (3 : ℝ) ^ cG d := by positivity
    unfold rhoC rho2
    linarith
  have hcl : closure w.carrier ⊆ w.nbhd (rhoC d + 3) :=
    (closure_carrier_subset_nbhd_one w).trans (w.nbhd_mono hρ)
  have hdom := isOpenBoundedConvexDomain_rotCube (d := d) (one_mem _) w.centre w.scale
  rw [hW1] at hdom
  have hdiam : ∀ y ∈ w.carrier, ∀ z ∈ w.carrier, vecNorm (y - z) ≤ d * (3 : ℝ) ^ w.scale := by
    intro y hy z hz
    rw [hW, mem_cube_iff_norm_sub_lt] at hy hz
    refine (TwoLevel.chain_vecNorm_le_sum _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (3 : ℝ) ^ w.scale) fun i _ ↦ ?_).trans_eq (by simp))
    have h1 := (norm_le_pi_norm ((y - w.centre) - (z - w.centre)) i).trans (norm_sub_le _ _)
    rw [sub_sub_sub_cancel_right, Real.norm_eq_abs] at h1
    linarith
  -- the three terms
  let Z : (ℤ → ShellField d) → ℝ := qiresampleZ M w.scale 0 (N := 0) (fun _ ↦ w.centre)
  let E : (ℤ → ShellField d) → ℝ := qiresampleE M w.scale (N := 0) (fun _ ↦ w.centre)
  let a : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.sqrt M.gamma * windowShellSum M.gamma l w ω
  let b : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.sqrt M.gamma * farShellSum M.gamma l w ω
  have ha0 (ω) : 0 ≤ a ω := mul_nonneg hs0 (windowShellSum_nonneg _ _ _ _)
  have hb0 (ω) : 0 ≤ b ω := mul_nonneg hs0 (farShellSum_nonneg _ _ _ _)
  have hE0 (ω) : 0 ≤ E ω := Real.sqrt_nonneg _
  have hZ (ω) : Z ω ≤ 1 + Cd * (1 + E ω + (a ω + b ω)) ^ 3 := by
    refine (Hd M.gamma M hM hγ1 (hwl.trans hl0) hdom.isOpen hdom.convex hdiam _ (fun _ ↦ hW1.le) ω).trans ?_
    have h1 := exprojShellPsi_carrier_le M.gamma w (subset_closure.trans hcl) (hUb.subset hU) 0 ω
    rw [windowShellSum_eq_add _ hwl hl0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hs0
    rw [mul_add] at h2
    have h3 := mul_nonneg hs0 (exproj_shellPsi_nonneg M.gamma w.carrier w.scale 0 ω)
    have h4 : 1 + E ω + Real.sqrt M.gamma * exprojShellPsi M.gamma w.carrier w.scale 0 ω ≤
        1 + E ω + (a ω + b ω) := by linarith
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hE0 ω; positivity) h4 3) hCd.le
    linarith
  let V : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal ((1 + E ω) ^ (6 * R) + (1 + a ω) ^ (6 * R))
  let G : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((1 + Cd) * (1 + b ω) ^ 3) ^ r
  have hle := exterior_le_completedSigma M l Q
  have hGm : Measurable[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G := by
    have h := (measurable_farShellSum M M.gamma l w).mono
      (le_sup_left : _ ≤ sigmaGT M l ⊔ sigmaLE M l Qᶜ) le_rfl
    exact ((((h.const_mul _).const_add 1).pow_const 3).const_mul _).ennreal_ofReal.pow_const r
  have hE1 (ω) : 1 + E ω = qiresampleZ M w.scale w.scale (N := 0) (fun _ ↦ w.centre) ω :=
    one_add_qiresampleE M _ _ ω
  have hVm : Measurable[sigmaLE M l (w.nbhd (rhoC d + 3))] V := by
    have h1 : Measurable[sigmaLE M l (w.nbhd (rhoC d + 3))] fun ω ↦ 1 + E ω := by
      simp only [hE1]
      have h (y : Vec d) (hy : y ∈ closure (rotCube 1 w.centre w.scale)) (i j : Fin d) :=
        measurable_coeffField_sigmaLE M M.nu hwl (hcl (hW1 ▸ hy)) i j
      exact qiwinB5_measurable_error M _ _ _ _ (fun _ ↦ h) h
    have h2 : Measurable[sigmaLE M l (w.nbhd (rhoC d + 3))] fun ω ↦ 1 + a ω :=
      ((measurable_windowShellSum_localSigma M M.gamma w (le_refl l)).const_mul _).const_add 1
    exact ((h1.pow_const _).add (h2.pow_const _)).ennreal_ofReal
  have hind : @Indep _ (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (MeasurableSpace.comap V inferInstance)
      (completedSigma M) (completedLaw M) :=
    indep_of_indep_of_le_right (indep_exterior M hM.2.2 l (wtIsOpen_nbhd w _).measurableSet hQ hdist)
      hVm.comap_le
  have hV : ∫⁻ ω, V ω ∂completedLaw M ≤ ENNReal.ofReal A := by
    have hE2 : Measurable fun ω ↦ 1 + E ω := by
      simp only [hE1]
      exact qiwinB5_borel_error M _ _ _
    have ha2 : Measurable a := (@measurable_windowShellSum d _ MeasurableSpace.pi M.gamma l w id
      fun k _ ↦ (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)).const_mul _
    have hVb : Measurable V :=
      ((hE2.pow_const _).add ((ha2.const_add 1).pow_const _)).ennreal_ofReal
    rw [wtChildren_lintegral_completedLaw M hVb]
    have e (ω) : V ω = ENNReal.ofReal (1 + E ω) ^ (6 * R) + ENNReal.ofReal ((1 + a ω) ^ (6 * R)) := by
      have h1 := hE0 ω
      have h2 := ha0 ω
      rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [e]
    rw [lintegral_add_left (hE2.ennreal_ofReal.pow_const _), hA,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · simp only [hE1]
      refine (HZ M.gamma M hM hrot hγ2 le_rfl hdom.isOpen hdom.convex hdiam _ (fun _ ↦ hW1.le) (6 * R)
        (by linarith) ?_).trans_eq (ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity))
      have h := mul_le_mul_of_nonneg_left hγ4 (by positivity : 0 ≤ C₁ * (6 * R))
      rwa [mul_inv_cancel₀ (by positivity)] at h
    · have h1 (ω) : ENNReal.ofReal ((1 + a ω) ^ (6 * R)) ≤ ENNReal.ofReal K *
          ENNReal.ofReal (Real.exp (c * windowShellSum M.gamma l w ω ^ 2)) := by
        have h0 := windowShellSum_nonneg M.gamma l w ω
        have h2 := ha0 ω
        rw [← ENNReal.ofReal_mul hK]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Hexp _ h0))
        exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK, ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl (((Hg M w).2 l).1)
  have hmain := condLExp_le_mul_of_indep (μ := completedLaw M) hle hGm
    (hVm.mono (sigmaLE_le_completedSigma M _ _) le_rfl) hind (F := fun η ↦ ENNReal.ofReal (Z η) ^ r)
    (.of_forall fun ω ↦ by
      have hZ0 : 0 ≤ Z ω := (zero_le_one.trans (qiresampleZ_one_le M _ _ _ ω))
      have h1 := hb0 ω
      rw [ENNReal.ofReal_rpow_of_nonneg hZ0 (by linarith)]
      change _ ≤ ENNReal.ofReal _ ^ r * ENNReal.ofReal _
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (error_rpow_le hCd.le (hE0 ω) (ha0 ω) (hb0 ω) hr hrR hZ0 (hZ ω)))
  filter_upwards [hmain] with ω h
  refine h.trans ((mul_le_mul' le_rfl hV).trans ?_)
  have h1 := hb0 ω
  have hAr : A ≤ A ^ r := by
    simpa using Real.rpow_le_rpow_of_exponent_le hA1 hr
  have hfar : b ω ≤ Real.sqrt M.gamma * exprojShellPsi M.gamma U l 0 ω := by
    refine mul_le_mul_of_nonneg_left ((farShellSum_le M.gamma l hU hUb ω).trans ?_) hs0
    refine mul_le_of_le_one_left (exproj_shellPsi_nonneg _ _ _ _ _) ?_
    refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (mul_nonneg (by linarith) ?_))
    have : (w.scale : ℝ) ≤ l := by exact_mod_cast hwl
    linarith
  change ENNReal.ofReal _ ^ r * _ ≤ _
  have h2 : 0 ≤ Real.sqrt M.gamma * exprojShellPsi M.gamma U l 0 ω := h1.trans hfar
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((1 + Cd) * (1 + b ω) ^ 3) ^ r * A ≤ ((1 + Cd) * (1 + b ω) ^ 3) ^ r * A ^ r :=
        mul_le_mul_of_nonneg_left hAr (by positivity)
    _ = ((1 + Cd) * A * (1 + b ω) ^ 3) ^ r := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity)) (by linarith)

end ScalarMultifractal.One.Diff.Moments
