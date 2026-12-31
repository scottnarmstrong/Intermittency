module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.freshSolutionFun
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.normalizedSize
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Local.Response.Geometry
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Maximal.Order.Small
import Homogenization.PDE.DirichletRHS
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-! From the fresh comparison sum to the local response difference. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay DivergenceFormProcess.Form
open scoped ENNReal Pointwise BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Local.Response

variable {d : ℕ}

private theorem fresh_zero_aux [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (σ : ℝ)
    (ha : IsUniformlyElliptic U (fun _ ↦ σ • (1 : Mat d))) (e : Vec d) :
    solutionZeroTrace U ⟨hU.isOpen, hU.2.1.isBounded⟩
      (fun _ ↦ σ • (1 : Mat d)) ha e 0 = 0 := by
  symm
  apply (eq_solution_iff U _ _ _ _ _ _).2
  intro v
  have : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  obtain ⟨v₀, -, hv⟩ := ZeroTraceSobolev.exists_h10Function hU v
  let G := fun u : ZeroTraceSobolev U ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u)
  have hvG : G v =ᵐ[volume.restrict U] v₀.toH1Function.grad := by
    filter_upwards [v₀.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)] with x h₁ h₂
    rw [h₂, ← hv, h₁]
    rfl
  have hzero : (∫ x in U, vecDot (σ • e) (G v x)) = 0 := by
    refine (integral_congr_ae (hvG.mono fun _ hx ↦ congrArg (vecDot (σ • e)) hx)).trans ?_
    exact integral_vecDot_const_zeroTraceGrad_eq_zero v₀ (σ • e)
  have hG0 : G 0 = 0 := by simp [G]
  change (∫ x in U, vecDot (matVecMul (σ • (1 : Mat d)) (e + G 0 x)) (G v x)) =
    -∫ x in U, vecDot ((0 : VectorL2 U) x) (G v x)
  rw [hG0]
  have hz : (∫ x in U, vecDot ((0 : VectorL2 U) x) (G v x)) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
    rw [hx, Pi.zero_apply, vecDot_zero_left]
  rw [hz, neg_zero, ← hzero]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
  rw [hx, Pi.zero_apply, add_zero, smul_matVecMul, show matVecMul (1 : Mat d) e = e from Matrix.one_mulVec e]

/-- With no fresh shells the zero-trace correction vanishes. -/
theorem freshSolutionZeroTrace_zero_gap (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) : freshSolutionZeroTrace M z m 0 ω e = 0 := by
  have := neZero_of_model M
  have hU : IsOpenBoundedConvexDomain (cube z m) := by
    rw [Prelim.cube_eq_axisCube]
    exact isOpenBoundedConvexDomain_axisCube _ _
  unfold freshSolutionZeroTrace
  dsimp only
  have hforce : (fun y : Vec d ↦ matVecMul (ShellField.sum (Finset.Ioc (m - (0 : ℕ)) m) ω y) e) = 0 := by
    funext y
    simp only [Nat.cast_zero, sub_zero, Finset.Ioc_self, ShellField.sum_empty, ShellField.zero_apply,
      Pi.zero_apply]
    exact Matrix.zero_mulVec e
  have hfzero (hf : MemLp (fun y : Vec d ↦ matVecMul (ShellField.sum (Finset.Ioc (m - (0 : ℕ)) m) ω y) e) 2
      (volume.restrict (cube z m))) : hf.toLp _ = 0 := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z m))] with x hx h0
    rw [hx, h0]
    exact congrFun hforce x
  rw [hfzero]
  exact fresh_zero_aux hU _ _ e

private theorem osc_congr {U : Set (Vec d)} {f g : Vec d → ℝ} (j : ℤ)
    (hfg : f =ᵐ[volume.restrict U] g) : oscillationScaled j U f = oscillationScaled j U g := by
  have havg : volumeAverage U f = volumeAverage U g := by
    rw [volumeAverage, volumeAverage, integral_congr_ae hfg]
  rw [oscillationScaled, oscillationScaled, havg]
  congr 1
  apply Schauder.normalizedL2On_congr_ae
  filter_upwards [hfg] with x hx
  rw [hx]

/-- Equation (7.31). The difference between the harmonic response and its fresh-shell comparison has
oscillation of order √(q γ), including the zero-gap case. -/
theorem fresh_response_oscillation_le_of_inputs (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (osc_defect : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      AEMeasurable (fun ω ↦ Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
        (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (Algsuperdiff.Section4.Provider.ExcessDecay.oscillationScaled j (cube x j)
          (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y - vecDot (η ω) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * (1 + ((m₀ - j : ℤ) : ℝ)) * Real.sqrt (q * γ)) *
        (∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (η ω)) ^ (2 * q)
          ∂M.P.toMeasure) ^ (1 / (2 * q)))
    (fresh_sum :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ A Cζ Cη : ℝ, 1 ≤ A → 1 ≤ Cζ → 1 ≤ Cη →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z₀ x : Vec d) (m₀ L j : ℤ), 1 ≤ m₀ - L →
      m₀ - L ≤ 3 * (J : ℤ) * blockLength γ →
      (3 * (J : ℝ) * blockLength γ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      L ≤ j → (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
      ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
      ∀ (ζ : (ℤ → ShellField d) → ℝ), (∀ ω, 0 ≤ ζ ω) →
      @Measurable _ _ (sigmaLE M L) _ ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ^ (2 : ℝ) ∂M.P.toMeasure) ≤ ENNReal.ofReal (Cζ ^ t) →
      ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      (∫⁻ ω, ENNReal.ofReal (vecNorm (η ω - ξ)) ^ (32 * t) ∂M.P.toMeasure) ^ (1 / (32 * t)) ≤
        ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) * (ENNReal.ofReal
        (oscillationScaled j (cube x j) (fun y ↦ harmonicCubeFun M z₀ m₀ ω (η ω) y -
          freshSolutionFun M z₀ m₀ (m₀ - L).toNat ω ξ y - vecDot (η ω - ξ) y))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / J) +
          C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n m : ℤ) (g : ℕ), n + 2 ≤ m - (g : ℤ) →
    (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ z : Vec d, z ∈ cube 0 (m - 2) →
    (∃ k : Fin d → ℤ, z = fun i ↦ (3 : ℝ) ^ (m - (g : ℤ) - 2) * k i) →
    ∀ e : Vec d, vecNorm e = 1 → ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    (∫⁻ ω, (ENNReal.ofReal (oscillationScaled (m - (g : ℤ)) (cube z (m - (g : ℤ)))
      (fun y ↦ harmonicCubeFun M 0 m ω e y - freshSolutionFun M 0 m g ω e y))) ^ q
      ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨Ca, hCa, ha⟩ := osc_defect
  obtain ⟨Cf, hCf, hf⟩ := fresh_sum
  let C₀ := max Ca Cf
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hCa.trans (le_max_left ..)
  have hCap : 0 < Ca := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hCa)
  have hCfp : 0 < Cf := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hCf)
  have hC₀p : 0 < C₀ := hCap.trans_le (le_max_left ..)
  have hC₀a : C₀⁻¹ ≤ Ca⁻¹ := inv_anti₀ hCap (le_max_left ..)
  have hC₀f : C₀⁻¹ ≤ Cf⁻¹ := inv_anti₀ hCfp (le_max_right ..)
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA
  obtain ⟨Ba, ga, hBa, hga, hga', ha⟩ := ha A hA
  obtain ⟨Bf, gf, hBf, hgf, hgf', hf⟩ := hf A 1 1 hA le_rfl le_rfl
  obtain ⟨gs, hgs, hs⟩ := AZCondensed.Maximal.order_small_bounds (1 / (3 * (J : ℝ))) (by
    have : 0 < J := by omega
    positivity)
  refine ⟨Ba + Bf * (1 + Real.sqrt A / (3 * (J : ℝ))), min (min ga gf) (min gs C₀⁻¹),
    ?_, lt_min (lt_min hga hgf) (lt_min hgs (inv_pos.mpr hC₀p)),
    (min_le_right ..).trans (min_le_right ..), ?_⟩
  · exact hBa.trans (le_add_of_nonneg_right (by positivity))
  intro γ hγ hγmax p hp hpr M hM hrot n m g _ hg z hz hzgrid e he q hq hqmax
  have hγa := hγmax.trans ((min_le_left ..).trans (min_le_left _ _))
  have hγf := hγmax.trans ((min_le_left ..).trans (min_le_right _ _))
  have hγs := hγmax.trans ((min_le_right ..).trans (min_le_left _ _))
  have hγquarter : γ ≤ 1 / 4 := by
    refine hγa.trans (hga'.trans ?_)
    have h : (4 : ℝ) ≤ Ca := (by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left ..).trans hCa)
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hh1 : 1 ≤ (blockLength γ : ℝ) := by exact_mod_cast (show 1 ≤ blockLength γ by omega)
  have hprod : 0 < γ * (blockLength γ : ℝ) := by positivity
  have hpr' : p ^ 2 * (γ * blockLength γ) ≤ 1 := by
    rw [← mul_assoc]
    exact hpr.trans (inv_le_one_of_one_le₀ (by linarith only [hC₀, le_max_left (256 : ℝ) (3 * J)]))
  have hprange : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hprod.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hprod)]
    have hsq : (p * Real.sqrt (γ * blockLength γ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod.le, one_pow]
      exact hpr'
    exact (sq_le_sq₀ (by positivity) zero_le_one).1 hsq
  have hsmall := (hs γ hγ (le_min hγs hγquarter) p hp hprange).2
  have hhpow : (blockLength γ : ℝ) ≤ (blockLength γ : ℝ) ^ 4 := le_self_pow₀ hh1 (by norm_num)
  have hJp : 0 < (3 * (J : ℝ)) := by
    have : 0 < J := by omega
    positivity
  have hgap : 3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hγ)]
    calc
      _ = (3 * (J : ℝ)) * ((blockLength γ : ℝ) * Real.sqrt γ) := by ring
      _ ≤ (3 * (J : ℝ)) * ((blockLength γ : ℝ) ^ 4 * Real.sqrt (p * γ)) := by gcongr; nlinarith only [hp, hγ]
      _ ≤ 3 * (J : ℝ) * (1 / (3 * (J : ℝ))) := mul_le_mul_of_nonneg_left hsmall hJp.le
      _ = 1 := by field_simp
  have hqsmall : (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (q * q) ≤
      Real.sqrt A / (3 * (J : ℝ)) * Real.sqrt (q * γ) := by
    have hqpos : 0 ≤ q := by linarith
    have hsq : Real.sqrt (q * γ) ≤ Real.sqrt A * Real.sqrt (p * γ) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ A)]
      apply Real.sqrt_le_sqrt
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqmax hγ.le
    have h1 : (blockLength γ : ℝ) ^ 4 * Real.sqrt (q * γ) ≤ Real.sqrt A / (3 * (J : ℝ)) := by
      calc
        _ ≤ (blockLength γ : ℝ) ^ 4 * (Real.sqrt A * Real.sqrt (p * γ)) := by gcongr
        _ = Real.sqrt A * ((blockLength γ : ℝ) ^ 4 * Real.sqrt (p * γ)) := by ring
        _ ≤ Real.sqrt A * (1 / (3 * (J : ℝ))) := by gcongr
        _ = _ := by ring
    rw [Real.sqrt_mul_self hqpos]
    calc
      _ = ((blockLength γ : ℝ) ^ 4 * Real.sqrt (q * γ)) * Real.sqrt (q * γ) := by
        calc
          _ = (blockLength γ : ℝ) ^ 4 * (q * γ) := by ring
          _ = _ := by rw [mul_assoc (a := (blockLength γ : ℝ) ^ 4),
            Real.mul_self_sqrt (by positivity : 0 ≤ q * γ)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  by_cases hg0 : g = 0
  · subst g
    simp only [Nat.cast_zero, sub_zero] at hzgrid ⊢
    obtain rfl := response_center_eq_zero_of_grid hz hzgrid
    have h := (ha γ hγ hγa p hp (hpr.trans hC₀a) M hM hrot 0 0 m m (by omega)
      (by simp; positivity) (Or.inr ⟨rfl, rfl⟩) (fun _ ↦ e) aemeasurable_const q hq hqmax).2
    simp only [sub_self, Int.cast_zero, add_zero, he, ENNReal.ofReal_one, ENNReal.one_rpow,
      lintegral_const, measure_univ, mul_one] at h
    have heq : ∀ ω : ℤ → ShellField d, oscillationScaled m (cube (0 : Vec d) m)
        (fun y ↦ harmonicCubeFun M 0 m ω e y - freshSolutionFun M 0 m 0 ω e y) =
        oscillationScaled m (cube 0 m) (fun y ↦ harmonicCubeFun M 0 m ω e y - vecDot e y) := by
      intro ω
      apply osc_congr
      unfold freshSolutionFun
      rw [freshSolutionZeroTrace_zero_gap, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (cube (0 : Vec d) m))] with x hx
      rw [hx, Pi.zero_apply, add_zero]
    simp_rw [heq]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · let L := m - (g : ℤ)
    have hL : L < m := by omega
    have hg' : (m - L).toNat = g := by simp [L]
    have h := hf γ hγ hγf p hp (hpr.trans hC₀f) M hM hrot 0 z m L L (by omega)
      (by simpa [L] using hg) hgap le_rfl (Or.inl ⟨hz, hL⟩) q q hq le_rfl hqmax
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) measurable_const
      (by simp) (by simp) (fun _ ↦ e) aemeasurable_const e he (by
        simp [vecNorm, ENNReal.zero_rpow_of_pos (show 0 < 32 * q by positivity),
          ENNReal.zero_rpow_of_pos (show 0 < q⁻¹ * 32⁻¹ by positivity)])
    simp only [hg', sub_self, vecDot_zero_left, sub_zero, ENNReal.ofReal_one, one_mul,
      Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn := mul_le_mul_of_nonneg_left hqsmall (show 0 ≤ Bf by linarith)
    nlinarith only [hn, mul_nonneg (show 0 ≤ Ba by linarith) (Real.sqrt_nonneg (q * γ))]

end AZCondensed.Local.Response
