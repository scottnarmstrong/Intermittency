module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.PathMoments.Occupation.Duality
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import LagrangianIntermittency.Frozen.cubeError_eighth_moment_le
import LagrangianIntermittency.Frozen.dissipation_cube_le
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Similarity.Share.Cells

/-!
# The energy of `u_m[ξ]` in `□_m` (`sections/08-two.tex:23–27`)

`∫_P f = 2 D_P |P|` for `P ⊆ □_m`, the resulting pathwise bound
`D^L_2(m,n;ξ,ω) ≤ 2·9^d τ_n D_{□_m}` on `Ω_♮`, and (`e.two.energy`) `‖D_{□_m}/σ̄_m‖_{L²(P)} ≤ 2` for
`γ ≤ γ_D(d, c⋆)`, in particular `E[D_{□_m}] ≤ 2 σ̄_m`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling IntermittentField Set
  SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- The integral of the density `f = 2ν |∇u_m[ξ]|²` over a set `P ⊆ □_m` is `2 D_P |P|`
(08:41). -/
theorem ljtwo_lintegral_density (M : ABKModel d) (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d)
    {P : Set (Vec d)} (hP : P ⊆ cube 0 m) :
    ∫⁻ x in P, ljtwo_density M m ξ ω x =
      ENNReal.ofReal (2 * dissipation M m P ξ ω) * volume P := by
  have := neZero_of_model M
  have hfin : volume P ≠ ⊤ := ((measure_mono hP).trans_lt (volume_cube_lt_top 0 m)).ne
  rcases eq_or_ne (volume P) 0 with h0 | h0
  · rw [h0, mul_zero, setLIntegral_measure_zero _ _ h0]
  set g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hg
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top 0 m).ne
  have h2 : MemLp g 2 (volume.restrict (cube 0 m)) := (memLp_const ξ).add (Lp.memLp _)
  have hint : IntegrableOn (fun x ↦ M.nu * vecNormSq (g x)) P := by
    refine (Integrable.const_mul ?_ M.nu).mono_measure (Measure.restrict_mono hP le_rfl)
    unfold vecNormSq vecDot
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hi : MemLp (fun x ↦ g x i) 2 (volume.restrict (cube 0 m)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp' h2
    exact hi.integrable_mul hi
  have hf : ∀ x, ljtwo_density M m ξ ω x =
      ENNReal.ofReal (2 * (M.nu * vecNormSq (g x))) := fun x ↦ by
    rw [← mul_assoc]
    rfl
  have hnn : ∀ x, 0 ≤ 2 * (M.nu * vecNormSq (g x)) := fun x ↦ by
    refine mul_nonneg zero_le_two (mul_nonneg M.nu_pos.le ?_)
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hV : (volume P).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, hfin⟩
  have hD : dissipation M m P ξ ω =
      (volume P).toReal⁻¹ * ∫ x in P, M.nu * vecNormSq (g x) := rfl
  simp only [hf]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2) (ae_of_all _ hnn),
    integral_const_mul]
  conv_rhs => arg 2; rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul' ENNReal.toReal_nonneg, hD]
  congr 1
  field_simp

/-- The pathwise upper bound of 08:42 and 08:70: since `w ≤ 1` in `e.two.occupation`,
`D^L_2(m,n;ξ,ω) ≤ 2·9^d τ_n D_{□_m}` for `ω ∈ Ω_♮` (and so for `S^L_2`, `ljtwo_quenched_eq`). -/
theorem ljtwo_quenched_le (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    quenchedLagDissipationFn M hd hγ 2 m n ξ ω ≤
      ENNReal.ofReal (2 * 9 ^ d * diffusiveTime M n * dissipation M m (cube 0 m) ξ ω) := by
  have hvol (k : ℤ) : volume (cube (0 : Vec d) k) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := by
    rw [← AnomalousScaling.TwoLevel.chain_volume_cube (0 : Vec d) k,
      ENNReal.ofReal_toReal (volume_cube_lt_top 0 k).ne]
  have h9 : (3 : ℝ) ^ m = 9 * 3 ^ (m - 2) := by
    rw [zpow_sub₀ three_ne_zero, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
    ring
  have hτ : 0 ≤ diffusiveTime M n :=
    (div_pos (zpow_pos three_pos _) (Annealed.sigmaBar M n).2).le
  have hD : 0 ≤ dissipation M m (cube 0 m) ξ ω := by
    have h := Share.dissipation_div_sigmaBar_nonneg M m (cube 0 m) ξ ω
    exact (div_nonneg_iff.1 h).elim And.left fun h ↦
      absurd h.2 (not_le.2 (Annealed.sigmaBar M m).2)
  rw [ljtwo_quenched_eq_occupation M hd hγ m n ξ hω]
  refine (mul_le_mul_right ((lintegral_mono fun x ↦
    mul_le_of_le_one_right' (ljtwo_weight_le_one _ _ _ _ x)).trans_eq
      (ljtwo_lintegral_density M m ξ ω subset_rfl)) _).trans_eq ?_
  have hv : (0 : ℝ) < ((3 : ℝ) ^ (m - 2)) ^ d := pow_pos (zpow_pos three_pos _) _
  rw [hvol, hvol, ← ENNReal.ofReal_div_of_pos hv,
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hD),
    ← ENNReal.ofReal_mul (div_nonneg hτ hv.le), h9, mul_pow]
  congr 1
  field_simp

/-- **The energy bound** (`e.two.energy`): there is `γ_D(d, c⋆) ≤ 1/32` such that for `γ ≤ γ_D`,
every `m` and unit `ξ`, `‖D_{□_m}/σ̄_m‖_{L²(P)} ≤ 2`, and in particular
`E[D_{□_m}] ≤ 2 σ̄_m`. -/
theorem ljtwo_energy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γD : ℝ, 0 < γD ∧ γD ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γD →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
      AEMeasurable (fun ω ↦ dissipation M m (cube 0 m) ξ ω / sigmaBar M m) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ dissipation M m (cube 0 m) ξ ω / sigmaBar M m) 2 M.P.toMeasure ≤ 2 ∧
      ∫⁻ ω, ENNReal.ofReal (dissipation M m (cube 0 m) ξ ω) ∂M.P.toMeasure ≤
        ENNReal.ofReal (2 * sigmaBar M m) := by
  obtain ⟨C, c, hC, hc, -, hmom⟩ := cubeError_eighth_moment_le d hd cstar hcstar
  have hs : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨min (min (c / 4) ((√2 - 1) ^ 2 / (8 * C ^ 2))) (1 / 32),
    lt_min (lt_min (by positivity) (div_pos (pow_pos (sub_pos.2 hs) 2) (by positivity)))
      (by norm_num), min_le_right _ _, fun γ hγ hγD M hM hRot m ξ hξ ↦ ?_⟩
  have h4 : γ ≤ c / 4 := hγD.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h8 : γ ≤ (√2 - 1) ^ 2 / (8 * C ^ 2) :=
    hγD.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hEm, hE⟩ := hmom γ hγ (by linarith) M hM hRot m 0 m le_rfl 4 (by norm_num)
    ((le_div_iff₀ hγ).2 (by linarith))
  set E := fun ω ↦ cubeError M m 0 m (1 / 8) ω with hEdef
  set X := fun ω ↦ dissipation M m (cube 0 m) ξ ω / sigmaBar M m with hX
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hXm : AEMeasurable X M.P.toMeasure :=
    ((liratio_measurable_dissipation M m m 0 ξ subset_rfl).div_const _).aemeasurable
  have hX0 (ω) : 0 ≤ X ω := Share.dissipation_div_sigmaBar_nonneg M m _ ξ ω
  have hXle (ω) : X ω ≤ (1 + √2 * E ω) ^ 2 :=
    (div_le_iff₀' hσ).2 (dissipation_cube_le d hd cstar hcstar γ M hM hRot m ξ hξ ω)
  -- the `L⁴` norm of `1 + √2 ℰ`
  have h2C : 2 * √2 * C * √γ ≤ √2 - 1 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (sub_nonneg.2 hs.le) two_ne_zero).1 ?_
    have := (le_div_iff₀ (show (0 : ℝ) < 8 * C ^ 2 by positivity)).1 h8
    rw [mul_pow, mul_pow, mul_pow, hs2, Real.sq_sqrt hγ.le]
    linarith
  have hF4 : eLpNorm (fun ω ↦ 1 + √2 * E ω) 4 M.P.toMeasure ≤ ENNReal.ofReal √2 := by
    have h1 : eLpNorm (fun _ ↦ (1 : ℝ)) 4 M.P.toMeasure = 1 := by
      rw [eLpNorm_const _ four_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, enorm_one]
    have h2 : eLpNorm (fun ω ↦ √2 * E ω) 4 M.P.toMeasure ≤ ENNReal.ofReal (√2 - 1) := by
      have h := eLpNorm_const_smul (√2) E 4 M.P.toMeasure
      change eLpNorm (√2 • E) 4 _ ≤ _
      rw [h, Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
      rw [ENNReal.ofReal_ofNat] at hE
      refine (mul_le_mul_right hE _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ h2C)
      rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      ring
    refine (eLpNorm_add_le (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ √2 * E ω)
      (by norm_num)).trans ?_
    rw [h1]
    refine (add_le_add_right h2 1).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hs.le)]
    congr 1
    ring
  have hL2 : eLpNorm X 2 M.P.toMeasure ≤ 2 := by
    refine (eLpNorm_mono_real (g := fun ω ↦ ‖1 + √2 * E ω‖ ^ (2 : ℝ))
      hXm.aestronglyMeasurable fun ω ↦ ?_).trans ?_
    · rw [Real.norm_of_nonneg (hX0 ω), Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact hXle ω
    rw [eLpNorm_norm_rpow _ (aestronglyMeasurable_const.fun_add
      (hEm.const_mul _).aestronglyMeasurable) two_pos, ENNReal.ofReal_ofNat,
      show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.rpow_two]
    refine (pow_le_pow_left' hF4 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hs2, ENNReal.ofReal_ofNat]
  refine ⟨hXm, hL2, ?_⟩
  have h1 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤ 2 := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := M.P.toMeasure) (f := X) (p := 1) (q := 2)
      one_le_two
    rw [eLpNorm_one_eq_lintegral_enorm hXm.aestronglyMeasurable] at h
    simp only [Real.enorm_of_nonneg (hX0 _)] at h
    exact h.trans hL2
  have hD (ω) : ENNReal.ofReal (dissipation M m (cube 0 m) ξ ω) =
      ENNReal.ofReal (sigmaBar M m) * ENNReal.ofReal (X ω) := by
    rw [← ENNReal.ofReal_mul hσ.le, hX, mul_div_cancel₀ _ hσ.ne']
  simp only [hD]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (2 : ℝ),
    ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_ofNat]
  exact mul_le_mul_right h1 _

end LagrangianIntermittency.PathMoments
