module

public import AnomalousScaling.Fresh.Shell.Matrix
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.MeanField
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.OscMap
import AnomalousScaling.Fresh.Inner.Dilation
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Shell.CellSolution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.AffineFit
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.OneShellMean

/-! # The oscillation of the solution driven by one shell

Step D4 of `sections/13-bshells.tex`. For a shell `𝐣` the solution of `-Δψ = ∇·(𝐣 ξ)` in
`H¹₀(□_r)`, seen through its oscillation on `□_l`, is a vector `shellOsc 𝐣 ξ` of a Hilbert space.
It is linear in the shell, commutes with means, and the vector of the scaled shell
`3^{γk} 𝐣(3^{-k} ·)` is as long as `3^{γk}` times the vector of `𝐣` on the cubes `□_{l-k}`, `□_{r-k}`. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Fresh
open QuenchedIntermittency.OrderTiltEvent
open scoped Pointwise

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} [NeZero d] {l r : ℤ}

/-- The Hilbert space of the oscillations on `□_l` of functions on `□_r`. -/
abbrev OscSpace (d : ℕ) (l r : ℤ) : Type :=
  Lp ℝ 2 ((volume.restrict (cube (0 : Vec d) r)).restrict (cube (0 : Vec d) l))

/-- The normalized deviation from its mean on `□_l` of the solution of `-Δψ = ∇·(𝐣 ξ)` in
`H¹₀(□_r)`. -/
@[expose] noncomputable def shellOsc (h : l ≤ r) (ξ : Vec d) (j : ShellField d) : OscSpace d l r :=
  (exists_oscillationCLM (d := d) h).choose
    (oneShellForcing (cube_isDomain (0 : Vec d) r).2.1 j ξ)

/-- The weak form of `-Δψ = ∇·F` in `H¹₀(□_r)`. -/
@[expose] def SolvesLaplace (r : ℤ) (F : Vec d → Vec d) (ψ : H10Function (cube (0 : Vec d) r)) :
    Prop :=
  ∀ φ : H10Function (cube (0 : Vec d) r), ∫ x in cube (0 : Vec d) r, vecDot (ψ.grad x) (φ.grad x) =
    -∫ x in cube (0 : Vec d) r, vecDot (F x) (φ.grad x)

theorem exists_solvesLaplace (r : ℤ) (ξ : Vec d) (j : ShellField d) :
    ∃ ψ, SolvesLaplace r (fun x ↦ matVecMul (j x) ξ) ψ :=
  have hd := cube_isDomain (0 : Vec d) r
  have ⟨v, _, hv⟩ := Prelim.Shell.solutionGrad_from_cellRepresentative
    (compare_cube_domain (0 : Vec d) r).1 hd (isUniformlyElliptic_one _)
    (oneShellForcing hd.2.1 j ξ) _ (coeFn_oneShellForcing hd.2.1 j ξ)
  ⟨v, hv⟩

/-- **The length of `shellOsc`** is the oscillation of the solution. -/
theorem norm_shellOsc (h : l ≤ r) {ξ : Vec d} {j : ShellField d}
    {ψ : H10Function (cube (0 : Vec d) r)}
    (hψ : SolvesLaplace r (fun x ↦ matVecMul (j x) ξ) ψ) :
    ‖shellOsc h ξ j‖ = cubeOscillation (cube (0 : Vec d) l) l ψ.toFun :=
  (exists_oscillationCLM (d := d) h).choose_spec _ _ (coeFn_oneShellForcing _ j ξ) ψ hψ

theorem continuous_shellOsc (h : l ≤ r) (ξ : Vec d) : Continuous (shellOsc h ξ) :=
  (exists_oscillationCLM (d := d) h).choose.continuous.comp
    (continuous_oneShellForcing_shell (cube_isDomain (0 : Vec d) r).2.1
      (cube_isDomain (0 : Vec d) r).1.measurableSet ξ)

/-- **Linearity.** If the forcing is a combination of shells on `□_r`, the oscillation of the
solution is the length of the combination of the vectors. -/
theorem norm_sum_smul_shellOsc (h : l ≤ r) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (ξ : Vec d)
    (J : ι → ShellField d) {F : Vec d → Vec d}
    (hF : ∀ x ∈ cube (0 : Vec d) r, F x = ∑ i ∈ s, c i • matVecMul (J i x) ξ)
    {ψ : H10Function (cube (0 : Vec d) r)} (hψ : SolvesLaplace r F ψ) :
    ‖∑ i ∈ s, c i • shellOsc h ξ (J i)‖ = cubeOscillation (cube (0 : Vec d) l) l ψ.toFun := by
  have hd := cube_isDomain (0 : Vec d) r
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (exists_oscillationCLM (d := d) h).choose := ⟨_, rfl⟩
  have h1 : ∑ i ∈ s, c i • shellOsc h ξ (J i) =
      Φ (∑ i ∈ s, c i • oneShellForcing hd.2.1 (J i) ξ) := by
    simp only [map_sum, map_smul, shellOsc, hΦ]
  rw [h1, hΦ]
  refine (exists_oscillationCLM (d := d) h).choose_spec _ F ?_ ψ hψ
  have h2 : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) r), ∀ i ∈ s,
      (c i • oneShellForcing hd.2.1 (J i) ξ : HilbertVectorL2 (cube (0 : Vec d) r)) x =
        c i • HilbertVec.ofVec (matVecMul (J i x) ξ) := by
    refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
    filter_upwards [coeFn_oneShellForcing hd.2.1 (J i) ξ,
      Lp.coeFn_smul (c i) (oneShellForcing hd.2.1 (J i) ξ)] with x h3 h4
    rw [h4, Pi.smul_apply, h3]
  filter_upwards [h2, Lp.coeFn_finsetSum s fun i ↦ c i • oneShellForcing hd.2.1 (J i) ξ,
    ae_restrict_mem hd.1.measurableSet] with x h3 h4 hx
  rw [h4, Finset.sum_apply, Finset.sum_congr rfl h3, hF x hx]
  change _ = HilbertVec.ofVecL d _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul (HilbertVec.ofVecL d) _ _).symm

/-- Two combinations of shells with the same forcing on `□_r` have the same vector. -/
theorem shellOsc_eq_sum (h : l ≤ r) {ι : Type*} (s : Finset ι) (ξ : Vec d) (J : ι → ShellField d)
    {j : ShellField d}
    (hF : ∀ x ∈ cube (0 : Vec d) r, matVecMul (j x) ξ = ∑ i ∈ s, matVecMul (J i x) ξ) :
    shellOsc h ξ j = ∑ i ∈ s, shellOsc h ξ (J i) := by
  have hd := cube_isDomain (0 : Vec d) r
  have h1 : oneShellForcing hd.2.1 j ξ = ∑ i ∈ s, oneShellForcing hd.2.1 (J i) ξ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_oneShellForcing hd.2.1 j ξ, (ae_ball_iff s.countable_toSet).2
      fun i _ ↦ coeFn_oneShellForcing hd.2.1 (J i) ξ,
      Lp.coeFn_finsetSum s fun i ↦ oneShellForcing hd.2.1 (J i) ξ,
      ae_restrict_mem hd.1.measurableSet] with x h2 h3 h4 hx
    rw [h2, h4, Finset.sum_apply, Finset.sum_congr rfl h3, hF x hx]
    exact map_sum (HilbertVec.ofVecL d) _ _
  simp only [shellOsc, h1, map_sum]

/-- **Means.** The mean of the vectors of a random shell is the vector of the mean shell. -/
theorem integral_shellOsc (h : l ≤ r) {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {g : Ω → ShellField d} (hg : Measurable g) (ξ : Vec d)
    (hG : MemLp (fun ω ↦ oneShellForcing (cube_isDomain (0 : Vec d) r).2.1 (g ω) ξ) 2 Q)
    {f : ShellField d}
    (hf : ∀ x i m, Integrable (fun ω ↦ g ω x i m) Q ∧ f x i m = ∫ ω, g ω x i m ∂Q) :
    ∫ ω, shellOsc h ξ (g ω) ∂Q = shellOsc h ξ f := by
  have hd := cube_isDomain (0 : Vec d) r
  obtain ⟨T, -, hT⟩ := Prelim.Shell.exists_solutionZeroTrace_id_gradientCLM hd
    (isUniformlyElliptic_one (cube (0 : Vec d) r))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (exists_oscillationCLM (d := d) h).choose := ⟨_, rfl⟩
  have hi := hG.integrable one_le_two
  have h1 := integral_oneShellGrad_eq hd hg ξ hG hf
  have hTg (j : ShellField d) : oneShellGrad hd j ξ = T (oneShellForcing hd.2.1 j ξ) := (hT _).symm
  simp only [hTg] at h1
  rw [T.integral_comp_comm hi] at h1
  obtain ⟨D, hD⟩ : ∃ D, D = (∫ ω, oneShellForcing hd.2.1 (g ω) ξ ∂Q) - oneShellForcing hd.2.1 f ξ :=
    ⟨_, rfl⟩
  have hTD : T D = 0 := by rw [hD, map_sub, h1, sub_self]
  have hD0 : D =ᵐ[volume.restrict (cube (0 : Vec d) r)] fun x ↦ HilbertVec.ofVec (D x).toVec :=
    .of_forall fun x ↦ (HilbertVec.ofVec_toVec _).symm
  obtain ⟨v, hv, hw⟩ := Prelim.Shell.solutionGrad_from_cellRepresentative
    (compare_cube_domain (0 : Vec d) r).1 hd (isUniformlyElliptic_one _) D _ hD0
  have hv0 : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) r), v.grad x = 0 := by
    filter_upwards [hv, coeFn_hilbertVectorL2ToVectorL2 (T D),
      Lp.coeFn_zero (HilbertVec d) 2 (volume.restrict (cube (0 : Vec d) r))] with x h2 h3 h4
    rw [← h2, solutionGrad, ← hT D, zero_add, h3, hTD, h4]
    rfl
  obtain ⟨C, -, hC⟩ := exists_cubeOscillation_le_grad d
  have hsub : cube (0 : Vec d) l ⊆ cube 0 r := chainA_cube_subset 0 h
  have h2 : cubeOscillation (cube (0 : Vec d) l) l v.toFun ≤ 0 := by
    refine (hC 0 l (v.toH1Function.restrict (cube_isDomain (0 : Vec d) l).1 hsub)).trans_eq ?_
    have h3 : normalizedL2On (cube (0 : Vec d) l) (fun x ↦ vecNorm (v.grad x)) = 0 := by
      rw [normalizedL2On, volumeAverage, integral_eq_zero_of_ae, mul_zero, Real.sqrt_zero]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv0] with x hx
      rw [hx, vecNorm]
      simp
    exact mul_eq_zero_of_right _ h3
  have h3 : Φ D = 0 := by
    have := (exists_oscillationCLM (d := d) h).choose_spec D _ hD0 v hw
    rw [← hΦ] at this
    exact norm_le_zero_iff.1 (this.trans_le h2)
  rw [hD, map_sub, sub_eq_zero, ← Φ.integral_comp_comm hi] at h3
  simpa only [shellOsc, hΦ] using h3

omit [NeZero d] in
private theorem volumeAverage_smul {ρ : ℝ} (hρ : 0 < ρ) (U : Set (Vec d)) (f : Vec d → ℝ) :
    volumeAverage (ρ • U) f = volumeAverage U fun x ↦ f (ρ • x) := by
  have h1 := Book.Ch01.setIntegral_smul_set_eq_comp_smul_of_pos hρ U f
  have h2 := Book.Ch01.setIntegral_smul_set_eq_comp_smul_of_pos hρ U fun _ ↦ (1 : ℝ)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h1 h2
  rw [volumeAverage, volumeAverage, h1, h2, mul_inv]
  have : ρ ^ d ≠ 0 := (pow_pos hρ d).ne'
  field_simp

omit [NeZero d] in
private theorem exists_dilated {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) {U V : Set (Vec d)} (hV : V = ρ • U)
    (u : H10Function V) : ∃ v : H10Function U, (∀ x, v.toFun x = c * ρ⁻¹ * u.toFun (ρ • x)) ∧
      ∀ x, v.grad x = c • u.grad (ρ • x) := by
  subst hV
  refine ⟨(c * ρ⁻¹) • u.unscale hρ, fun x ↦ ?_, fun x ↦ ?_⟩
  · change (c * ρ⁻¹) • (u.toH1Function.unscale hρ).toFun x = _
    rw [H1Function.unscale_toFun, smul_eq_mul]
  · change (c * ρ⁻¹) • (u.toH1Function.unscale hρ).grad x = _
    rw [H1Function.unscale_grad, smul_smul, mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]

/-- **Scaling.** The vector of `3^{γk} 𝐣(3^{-k} ·)` on `□_l ⊆ □_r` is as long as `3^{γk}` times the
vector of `𝐣` on `□_{l-k} ⊆ □_{r-k}`. -/
theorem norm_shellOsc_scaledField (h : l ≤ r) (γ : ℝ) (k : ℤ) (ξ : Vec d) (j : ShellField d) :
    ‖shellOsc h ξ (scaledField γ k 0 j)‖ =
      (3 : ℝ) ^ (γ * k) * ‖shellOsc (sub_le_sub_right h k) ξ j‖ := by
  obtain ⟨u, hu⟩ := exists_solvesLaplace (r - k) ξ j
  have hρ : (0 : ℝ) < 3 ^ (-k) := by positivity
  have hcube (i : ℤ) : cube (0 : Vec d) (i - k) = (3 : ℝ) ^ (-k) • cube (0 : Vec d) i := by
    rw [sub_eq_add_neg, zero_cube_dilation]
  obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℝ) ^ (γ * k) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ by positivity
  obtain ⟨v, hv, hvg⟩ := exists_dilated hρ c (hcube r) u
  have hj (x : Vec d) : matVecMul (scaledField γ k 0 j x) ξ =
      c • matVecMul (j ((3 : ℝ) ^ (-k) • x)) ξ := by
    rw [scaledField_apply, sub_zero, ← hc, ← zpow_neg]
    exact Matrix.smul_mulVec _ _ _
  have hsol : SolvesLaplace r (fun x ↦ matVecMul (scaledField γ k 0 j x) ξ) v := by
    intro φ
    obtain ⟨φ', -, hφ'⟩ := exists_dilated (inv_pos.2 hρ) 1 (U := cube (0 : Vec d) (r - k))
      (V := cube (0 : Vec d) r) (by rw [hcube r, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]) φ
    have hφ (x : Vec d) : φ.grad x = φ'.grad ((3 : ℝ) ^ (-k) • x) := by
      rw [hφ', one_smul, inv_smul_smul₀ hρ.ne']
    have h1 := hu φ'
    simp only [hcube r, Book.Ch01.setIntegral_smul_set_eq_comp_smul_of_pos hρ, smul_eq_mul] at h1
    have h2 := mul_left_cancel₀ (pow_pos hρ d).ne' (h1.trans (mul_neg _ _).symm)
    simp only [hvg, hj, hφ, vecDot_smul_left, integral_const_mul, h2, mul_neg]
  rw [norm_shellOsc h hsol, norm_shellOsc _ hu, cubeOscillation, cubeOscillation, hcube l,
    volumeAverage_smul hρ, normalizedL2On, normalizedL2On, volumeAverage_smul hρ]
  have hav : volumeAverage (cube (0 : Vec d) l) v.toFun = c * ((3 : ℝ) ^ (-k))⁻¹ *
      volumeAverage (cube (0 : Vec d) l) fun x ↦ u.toFun ((3 : ℝ) ^ (-k) • x) := by
    rw [funext hv, volumeAverage, volumeAverage, integral_const_mul]
    ring
  have hsq (x : Vec d) : (v.toFun x - volumeAverage (cube (0 : Vec d) l) v.toFun) ^ 2 =
      (c * ((3 : ℝ) ^ (-k))⁻¹) ^ 2 * (u.toFun ((3 : ℝ) ^ (-k) • x) -
        volumeAverage (cube (0 : Vec d) l) fun x ↦ u.toFun ((3 : ℝ) ^ (-k) • x)) ^ 2 := by
    rw [hav, hv]
    ring
  simp only [hsq]
  have hI (g : Vec d → ℝ) (a : ℝ) : volumeAverage (cube (0 : Vec d) l) (fun x ↦ a * g x) =
      a * volumeAverage (cube (0 : Vec d) l) g := by
    rw [volumeAverage, volumeAverage, integral_const_mul]
    ring
  rw [hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← hc]
  have h3 : (3 : ℝ) ^ (-(l - k)) = 3 ^ (-l) * (3 ^ (-k))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ three_ne_zero]
    congr 1
    ring
  rw [h3]
  ring

end QuenchedIntermittency.ShellTiltLaw
