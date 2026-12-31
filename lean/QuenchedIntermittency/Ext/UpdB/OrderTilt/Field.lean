module

public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Shell.Tail
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Local
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import QuenchedIntermittency.Separation.CameronMartin.Field
import QuenchedIntermittency.Separation.CameronMartin.Shells

/-! # The mean of the tilted shell

Section 11, Step 1(ii). The mean `f^{(K)}` of the shell `j_0` under the exponential tilt by
`K 𝖷^{(r)}` is a shell field: it is antisymmetric and `C²`, it is supported in `□_{r+2}` because the
shell has finite range of dependence, and its size is at most `C K`. For `K ≤ 1` the last bound is
the one for covariance fields, applied to the density minus one; for `K ≥ 1` it is the entropy
inequality for the size of the shell at a point.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.Root AnomalousScaling.SubGaussian
open QuenchedIntermittency.Separation
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTilt

section Density

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {b : ℝ}

/-- The density of an exponential tilt is square integrable, at distance
`(exp (4 b² K²) - 1)^{1/2}` from one. -/
theorem memLp_tilt_density (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ) (hb : 0 < b)
    (h : psi2Norm X μ ≤ ENNReal.ofReal b) (K : ℝ) :
    let G ω := Real.exp (K * X ω) / ∫ ω, Real.exp (K * X ω) ∂μ
    MemLp G 2 μ ∧ ∫ ω, G ω ∂μ = 1 ∧ ∫ ω, (G ω - 1) ^ 2 ∂μ ≤ Real.exp (4 * b ^ 2 * K ^ 2) - 1 := by
  intro G
  let m := ∫ ω, Real.exp (K * X ω) ∂μ
  have hX := hs.aemeasurable_fst
  have hi (t : ℝ) := integrable_exp_mul_of_psi2Norm hX hb.le h t
  have h0 : ∫ ω, X ω ∂μ = 0 := by
    have := hs.integral_eq
    rw [integral_neg] at this
    linarith only [this]
  have h1 : 1 ≤ m := one_le_mgf ((memLp_two_of_psi2Norm hX hb.le h).1.integrable one_le_two) h0
    (hi K)
  have hm : m ≠ 0 := by positivity
  have h2 : ∫ ω, Real.exp (2 * K * X ω) ∂μ ≤ Real.exp (4 * b ^ 2 * K ^ 2) := by
    rw [show 4 * b ^ 2 * K ^ 2 = b ^ 2 * (2 * K) ^ 2 by ring]
    change mgf X μ (2 * K) ≤ _
    rw [← exp_cgf (hi _)]
    exact Real.exp_le_exp.2 (cgf_le_sq_mul_sq hs hb h _)
  have hsq (ω : Ω) : G ω ^ 2 = (m ^ 2)⁻¹ * Real.exp (2 * K * X ω) := by
    change (Real.exp (K * X ω) / m) ^ 2 = _
    rw [div_pow, ← Real.exp_nat_mul, div_eq_inv_mul]
    push_cast
    ring_nf
  have hGi : Integrable G μ := (hi K).div_const m
  have hG1 : ∫ ω, G ω ∂μ = 1 := by
    change ∫ ω, Real.exp (K * X ω) / m ∂μ = 1
    rw [integral_div]
    exact div_self hm
  have hG2 : Integrable (fun ω ↦ G ω ^ 2) μ :=
    ((hi (2 * K)).const_mul _).congr (.of_forall fun ω ↦ (hsq ω).symm)
  refine ⟨(memLp_two_iff_integrable_sq hGi.aestronglyMeasurable).2 hG2, hG1, ?_⟩
  have hex : ∫ ω, (G ω - 1) ^ 2 ∂μ = ∫ ω, G ω ^ 2 ∂μ - 1 := by
    have h3 (ω : Ω) : (G ω - 1) ^ 2 = G ω ^ 2 - (2 * G ω - 1) := by ring
    simp only [h3]
    have e₁ : Integrable (fun ω ↦ 2 * G ω) μ := hGi.const_mul 2
    have e₂ : Integrable (fun ω ↦ 2 * G ω - 1) μ := e₁.sub (integrable_const 1)
    rw [integral_sub hG2 e₂, integral_sub e₁ (integrable_const 1), integral_const_mul, hG1,
      integral_const, probReal_univ, one_smul]
    ring
  rw [hex]
  simp only [hsq]
  rw [integral_const_mul]
  have h4 : (m ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have h5 : 0 ≤ ∫ ω, Real.exp (2 * K * X ω) ∂μ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact sub_le_sub_right ((mul_le_of_le_one_left h5 h4).trans h2) 1

end Density

variable {d : ℕ}

private theorem matrixOperatorNorm_le_of_entry (A : Mat d) {c : ℝ} (h : ∀ i j, |A i j| ≤ c) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * c := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_)
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem shellWeight_le_of_entry (f : ShellField d) (x : Vec d) {c : ℝ} (hc : 0 ≤ c)
    (h₀ : ∀ i j, |f x i j| ≤ c)
    (h₁ : ∀ v, vecNorm v ≤ 1 → ∀ i j, |ShellField.deriv f x v i j| ≤ c)
    (h₂ : ∀ v, vecNorm v ≤ 1 → ∀ w, vecNorm w ≤ 1 → ∀ i j,
      |ShellField.secondDeriv f x v w i j| ≤ c) :
    shellWeight 0 f x ≤ 3 * (d : ℝ) ^ 2 * c := by
  have hc' : 0 ≤ (d : ℝ) ^ 2 * c := by positivity
  have a₀ := matrixOperatorNorm_le_of_entry _ h₀
  have a₁ := (Provider.Stream.matrixDerivativeNorm_le_iff (ShellField.deriv f x) _).2
    ⟨hc', fun v hv ↦ matrixOperatorNorm_le_of_entry _ (h₁ v hv)⟩
  have a₂ := (ShellField.matrixSecondDerivativeNorm_le_iff (ShellField.secondDeriv f x) _).2
    ⟨hc', fun v hv ↦ (Provider.Stream.matrixDerivativeNorm_le_iff _ _).2
      ⟨hc', fun w hw ↦ matrixOperatorNorm_le_of_entry _ (h₂ v hv w hw)⟩⟩
  unfold shellWeight
  rw [zpow_zero, mul_zero, zpow_zero, one_mul, one_mul]
  linarith only [a₀, a₁, a₂]

private theorem abs_entry_le_shellWeight (g : ShellField d) (x : Vec d) (i j : Fin d) :
    |g x i j| ≤ shellWeight 0 g x ∧
    (∀ v, vecNorm v ≤ 1 → |ShellField.deriv g x v i j| ≤ shellWeight 0 g x) ∧
    ∀ v, vecNorm v ≤ 1 → ∀ w, vecNorm w ≤ 1 →
      |ShellField.secondDeriv g x v w i j| ≤ shellWeight 0 g x := by
  have a₀ := matrixOperatorNorm_nonneg (g x)
  have a₁ := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv g x)
  have a₂ := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv g x)
  unfold shellWeight
  rw [zpow_zero, mul_zero, zpow_zero, one_mul, one_mul]
  refine ⟨?_, fun v hv ↦ ?_, fun v hv w hw ↦ ?_⟩
  · linarith only [abs_entry_le_matrixOperatorNorm (g x) i j, a₁, a₂]
  · linarith only [abs_entry_le_matrixOperatorNorm (ShellField.deriv g x v) i j, a₀, a₂,
      ((Provider.Stream.matrixDerivativeNorm_le_iff (ShellField.deriv g x) _).1 le_rfl).2 v hv]
  · linarith only [abs_entry_le_matrixOperatorNorm (ShellField.secondDeriv g x v w) i j, a₀, a₁,
      ((Provider.Stream.matrixDerivativeNorm_le_iff _ _).1 (((ShellField.matrixSecondDerivativeNorm_le_iff
        (ShellField.secondDeriv g x) _).1 le_rfl).2 v hv)).2 w hw]

/-- The size `|j(x)| + |∇j(x)| + |∇²j(x)|` of the shell at a point is sub-Gaussian. -/
theorem psi2Norm_shellWeight_le (M : ABKModel d) (x : Vec d) :
    Measurable (fun j : ShellField d ↦ shellWeight 0 j x) ∧
      psi2Norm (fun j ↦ shellWeight 0 j x) (ShellField.zeroShellLaw M.P).toMeasure ≤ 2 := by
  have hW (j : ShellField d) : shellSize M.gamma 0 {x} j = ENNReal.ofReal (shellWeight 0 j x) := by
    simp [shellSize]
  have h0 (j : ShellField d) : 0 ≤ shellWeight 0 j x := by
    unfold shellWeight
    have a₀ := matrixOperatorNorm_nonneg (j x)
    have a₁ := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j x)
    have a₂ := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j x)
    positivity
  have hm : Measurable fun j : ShellField d ↦ shellWeight 0 j x := by
    convert (measurable_shellSize M.gamma 0 {x}).ennreal_toReal using 2 with j
    rw [hW, ENNReal.toReal_ofReal (h0 j)]
  refine ⟨hm, ?_⟩
  have hp : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  change psi2Norm _ (M.P.toMeasure.map fun ω ↦ ω 0) ≤ _
  rw [psi2Norm_map hp hm]
  refine psi2Norm_le_two_of_gaussian_tail (hm.comp hp).aestronglyMeasurable fun t ht ↦ ?_
  have hz : ({x} : Set (Vec d)) ⊆ ⋃ _i : Fin 1, closure (cube x 0) := by
    refine Set.singleton_subset_iff.2 (Set.mem_iUnion.2 ⟨0, subset_closure ?_⟩)
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  have := measure_lt_shellSize_le M 0 (fun _ : Fin 1 ↦ x) hz ht
  rw [Nat.cast_one, one_mul] at this
  refine (measure_mono fun ω hω ↦ ?_).trans this
  change ENNReal.ofReal t < shellSize M.gamma 0 {x} (ω 0)
  rw [hW]
  have hω' : t < ‖shellWeight 0 (ω 0) x‖ := hω
  rw [Real.norm_of_nonneg (h0 _)] at hω'
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [ht, hω'])).2 hω'

/-- The mean of a function of the shell under a tilt, as a mean over the sequence of shells. -/
theorem integral_tilted_zeroShellLaw (M : ABKModel d) {X φ : ShellField d → ℝ} (hX : Measurable X)
    (hφ : Measurable φ) (K : ℝ) :
    ∫ j, φ j ∂(ShellField.zeroShellLaw M.P).toMeasure.tilted (fun j ↦ K * X j) =
      ∫ ω : ℤ → ShellField d, φ (ω 0) * (Real.exp (K * X (ω 0)) /
        ∫ j, Real.exp (K * X j) ∂(ShellField.zeroShellLaw M.P).toMeasure) ∂M.P.toMeasure := by
  rw [integral_tilted]
  have hm : Measurable fun j ↦ (Real.exp (K * X j) /
      ∫ j, Real.exp (K * X j) ∂(ShellField.zeroShellLaw M.P).toMeasure) • φ j :=
    ((hX.const_mul K).exp.div_const _).smul hφ
  refine (integral_map (φ := fun ω : ℤ → ShellField d ↦ ω 0) (μ := M.P.toMeasure)
    (measurable_pi_apply 0).aemeasurable hm.aestronglyMeasurable).trans ?_
  exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)

/-- **The tilted mean of the shell.** The mean of the shell under the exponential tilt by `K 𝖷^{(r)}`
is a shell field of size at most `C K` which vanishes outside `□_{r+2}`. -/
theorem exists_tiltedField (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ProbabilityMeasure (ShellField d)), IsModelZeroShellLaw cstar ρ →
      ∀ r : ℕ, Real.sqrt d ≤ 3 ^ r → ∀ K : ℝ, 0 ≤ K →
      let ν := ρ.toMeasure.tilted fun j ↦ K * truncatedStrain cstar r j
      ∃ f : ShellField d,
        (∀ x i m, Integrable (fun j : ShellField d ↦ j x i m) ν ∧ f x i m = ∫ j, j x i m ∂ν) ∧
        (∀ x, shellWeight 0 f x ≤ C * K) ∧
        (∀ x ∉ cube (0 : Vec d) (r + 2), f x = 0) ∧
        tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r + 2) := by
  obtain ⟨β, hβ, hpsi⟩ := exists_psi2Norm_truncatedStrain_le d cstar hcstar
  obtain ⟨A, hA, hcov⟩ := qicm_exists_covField
  let c := 1 + 2 * β ^ 2
  let q := 4 * β ^ 2
  have hc : 0 < c := by positivity
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨A * Real.sqrt (q * Real.exp q) + 3 * (d : ℝ) ^ 2 * (4 * c), by positivity, ?_⟩
  intro ρ hρ r hr K hK ν
  obtain ⟨M, hM, -, rfl⟩ := hρ.2
  let ρ := ShellField.zeroShellLaw M.P
  let X := truncatedStrain (d := d) cstar r
  have hs : IdentDistrib X (fun j ↦ -X j) ρ.toMeasure ρ.toMeasure :=
    identDistrib_truncatedStrain_neg M cstar r
  have hXb := ((hpsi M M.gamma hM).2 r).1
  obtain ⟨hG2, hG1, hGs⟩ := memLp_tilt_density hs hβ hXb K
  let G (j : ShellField d) := Real.exp (K * X j) / ∫ j, Real.exp (K * X j) ∂ρ.toMeasure
  have hXm : Measurable X := measurable_truncatedStrain cstar r
  have hGm : Measurable G := (hXm.const_mul K).exp.div_const _
  have hG0 (j : ShellField d) : 0 ≤ G j :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure ρ.toMeasure :=
    ⟨measurable_pi_apply 0, rfl⟩
  have hmap {ψ : ShellField d → ℝ} (hψ : Measurable ψ) :
      ∫ j, ψ j ∂ρ.toMeasure = ∫ ω, ψ (ω 0) ∂M.P.toMeasure := by
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hψ.aestronglyMeasurable]
  -- means under the tilt as means over the shells
  have hν {φ : ShellField d → ℝ} (hφ : Measurable φ) :
      ∫ j, φ j ∂ν = ∫ ω, φ (ω 0) * G (ω 0) ∂M.P.toMeasure :=
    integral_tilted_zeroShellLaw M hXm hφ K
  have he (x : Vec d) (i m : Fin d) := ShellField.measurable_eval_entry (d := d) x i m
  have hG2' := hG2.comp_measurePreserving hmp
  obtain ⟨f₁, h₁, h₁d, h₁s, -⟩ := hcov d M 0 _ hG2'
  obtain ⟨f₂, h₂, -, -, h₂w⟩ := hcov d M 0 _ (hG2'.sub (memLp_const 1))
  have hW (x : Vec d) := psi2Norm_shellWeight_le M x
  have hWν (x : Vec d) : Integrable (fun j ↦ shellWeight 0 j x) ν ∧
      ∫ j, |shellWeight 0 j x| ∂ν ≤ c * (1 + K) * 2 :=
    integral_abs_tilted_le hs hβ hXb (hW x).1.aemeasurable two_pos
      ((hW x).2.trans_eq (ENNReal.ofReal_ofNat 2).symm) hK
  have hWP (x : Vec d) : MemLp (fun ω : ℤ → ShellField d ↦ shellWeight 0 (ω 0) x) 2
      M.P.toMeasure :=
    (memLp_two_of_psi2Norm (hW x).1.aemeasurable zero_le_two
      ((hW x).2.trans_eq (ENNReal.ofReal_ofNat 2).symm)).1.comp_measurePreserving hmp
  have hjP (x : Vec d) (i m : Fin d) : MemLp (fun ω : ℤ → ShellField d ↦ ω 0 x i m) 2
      M.P.toMeasure :=
    (hWP x).mono ((he x i m).comp hmp.measurable).aestronglyMeasurable (.of_forall fun ω ↦
      (abs_entry_le_shellWeight (ω 0) x i m).1.trans (le_abs_self _))
  have h₁₂ : f₂ = f₁ := by
    ext x i m
    rw [h₁, h₂]
    simp only [Pi.sub_apply, mul_sub, mul_one]
    have e₁ : Integrable (fun ω : ℤ → ShellField d ↦ ω 0 x i m * G (ω 0)) M.P.toMeasure :=
      (hjP x i m).integrable_mul hG2'
    refine (integral_sub e₁ ((hjP x i m).integrable one_le_two)).trans (sub_eq_self.2 ?_)
    have := qicm_integral_shell_mul_eq_zero M hM .empty (Y := fun _ ↦ 1) measurable_const
      (fun y hy ↦ hy.elim) (x := x) i m
    simpa only [mul_one] using this
  have hval (x : Vec d) (i m : Fin d) : f₁ x i m = ∫ j, j x i m ∂ν := by
    rw [h₁, hν (he x i m)]
    rfl
  have hzero (x : Vec d) (hx : 2 * (3 : ℝ) ^ r < ‖x‖) : f₁ x = 0 := by
    have h3 : (0 : ℝ) < 3 ^ r := by positivity
    have hU := isDomain_oneShellBall (0 : Vec d) h3
    refine qicm_field_eq_zero M hM hU.1.measurableSet (X := G) ?_ (fun x i m ↦ ?_) fun y hy ↦ ?_
    · refine Measurable.div_const (Measurable.exp (Measurable.const_mul (Measurable.const_mul
        (measurable_oneShellMatrix_of_values hU (center_mem_euclideanBall 0 h3) 0 0 _
          fun y hy ↦ ?_) _) _)) _
      exact measurable_iff_comap_le.2 (le_iSup₂ (f := fun y (_ : y ∈ euclideanBall (0 : Vec d)
        (3 ^ r)) ↦ MeasurableSpace.comap (fun g : ShellField d ↦ g y) inferInstance) y hy)
    · rw [h₁]
      exact (hmap (ψ := fun j ↦ j x i m * G j) ((he x i m).mul hGm)).symm
    · have hm := euclideanBall_subset_metricBall h3 hy
      rw [Metric.mem_ball, dist_zero_right] at hm
      have hsup : ‖x - y‖ ≤ vecNorm (x - y) :=
        (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2 fun i ↦ compare_abs_le_vecNorm _ i
      linarith only [norm_sub_norm_le x y, hsup, hm, hx, hr]
  have hrad : 2 * (3 : ℝ) ^ r < (3 : ℝ) ^ ((r : ℤ) + 2) / 2 := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    have h3 : (0 : ℝ) < 3 ^ r := by positivity
    norm_num
    linarith only [h3]
  refine ⟨f₁, fun x i m ↦ ⟨?_, hval x i m⟩, fun x ↦ ?_, fun x hx ↦ hzero x ?_, ?_⟩
  · exact (hWν x).1.mono (he x i m).aestronglyMeasurable (.of_forall fun j ↦
      (abs_entry_le_shellWeight j x i m).1.trans (le_abs_self _))
  · rw [add_mul]
    rcases le_total K 1 with hK1 | hK1
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hwx := h₂w x
      rw [h₁₂, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hwx
      refine hwx.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq : ∫ ω, (G (ω 0) - 1) ^ 2 ∂M.P.toMeasure ≤
          q * Real.exp q * K ^ 2 := by
        have h5 : ∫ ω, (G (ω 0) - 1) ^ 2 ∂M.P.toMeasure =
            ∫ j, (G j - 1) ^ 2 ∂ρ.toMeasure :=
          (hmap (ψ := fun j ↦ (G j - 1) ^ 2) ((hGm.sub_const 1).pow_const 2)).symm
        rw [h5]
        refine hGs.trans ?_
        have hu : 0 ≤ q * K ^ 2 := by positivity
        have h6 := Real.add_one_le_exp (-(q * K ^ 2))
        have h7 : Real.exp (q * K ^ 2) * Real.exp (-(q * K ^ 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (q * K ^ 2)).le
        have h9 : Real.exp (q * K ^ 2) ≤ Real.exp q := Real.exp_le_exp.2
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hK hK1))
        have h10 := mul_le_mul_of_nonneg_left h9 hu
        change Real.exp (q * K ^ 2) - 1 ≤ _
        linarith only [h7, h8, h10]
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have hbd {φ : (ℤ → ShellField d) → ℝ} (hφ : ∀ ω, |φ ω| ≤ shellWeight 0 (ω 0) x) :
          |∫ ω, φ ω * G (ω 0) ∂M.P.toMeasure| ≤ 4 * c * K := by
        have hi : Integrable (fun ω : ℤ → ShellField d ↦ shellWeight 0 (ω 0) x * G (ω 0))
          M.P.toMeasure := (hWP x).integrable_mul hG2'
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le hi (.of_forall fun ω ↦ ?_)).trans ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG0 _)]
          exact mul_le_mul_of_nonneg_right (hφ ω) (hG0 _)
        · rw [← hν (hW x).1]
          refine (integral_mono (hWν x).1 (hWν x).1.abs fun j ↦ le_abs_self _).trans
            ((hWν x).2.trans ?_)
          have := mul_le_mul_of_nonneg_left hK1 hc.le
          linarith only [this]
      refine (shellWeight_le_of_entry f₁ x (c := 4 * c * K) (by positivity)
        (fun i m ↦ ?_) (fun v hv i m ↦ ?_) (fun v hv w hw i m ↦ ?_)).trans_eq (by ring)
      · rw [h₁]
        exact hbd fun ω ↦ (abs_entry_le_shellWeight (ω 0) x i m).1
      · rw [h₁d]
        exact hbd fun ω ↦ (abs_entry_le_shellWeight (ω 0) x i m).2.1 v hv
      · rw [h₁s]
        exact hbd fun ω ↦ (abs_entry_le_shellWeight (ω 0) x i m).2.2 v hv w hw
  · rw [mem_cube_iff_norm_sub_lt, sub_zero, not_lt] at hx
    exact hrad.trans_le hx
  · refine (closure_minimal (t := {x : Vec d | ‖x‖ ≤ 2 * (3 : ℝ) ^ r}) (fun x hx ↦ ?_)
      (isClosed_le continuous_norm continuous_const)).trans fun x hx ↦ ?_
    · exact not_lt.1 fun hn ↦ hx (hzero x hn)
    · rw [mem_cube_iff_norm_sub_lt, sub_zero]
      exact (show ‖x‖ ≤ _ from hx).trans_lt hrad

end QuenchedIntermittency.OrderTilt
