module

public import ScalarMultifractal.One.Pair.CellLaw
public import ScalarMultifractal.One.Pair.TraceLimit
public import ScalarMultifractal.One.Pair.WindowEnergy
public import ScalarMultifractal.One.Blocks.Tests
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Defs.Seminorms
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import QuenchedIntermittency.Flat.Every.Osc
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_slopeEnergyMeasure
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply

/-! # A block at zero viscosity (Section 14.1, Step 2e)

Source: `sections/14b-one.tex:103-126`. If the comparison of Step 2d holds in a cell `Q` along a
subsequence of `ν_n ↓ 0`, then the normalized measure `p_Q` is in the closed set `F_S`. The slopes are
divided by their lengths, and only the lower bound of `|ζ|` by the energy of `Q` is used. -/

public section

open MeasureTheory Filter Topology Set Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace ScalarMultifractal.One.Pair

open Blocks Levels.Parent

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem quad_smul (c : ℝ) (B : Mat d) (ζ : Vec d) :
    vecDot (c • ζ) (matVecMul B (c • ζ)) = c ^ 2 * vecDot ζ (matVecMul B ζ) := by
  simp only [vecDot, matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **One viscosity.** The energies of the windows for the unit vector `e = ζ / |ζ|`. -/
private theorem sum_quad_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {s₀ J : ℕ} {r : ℤ} {q ρ : Vec d} {φ f G : Vec d → ℝ}
    (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (hQ : cube q r ⊆ cube 0 0)
    (hφ : Continuous φ) (hφ01 : ∀ x, φ x ∈ Icc 0 1) (hφ0 : ∀ x ∉ cube 0 (-2), φ x = 0)
    (hf : Continuous f) (hf01 : ∀ x, f x ∈ Icc 0 1) (hG : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hfG : ∀ y ∈ cube q r, f ((3 : ℝ) ^ (-r) • (y - q)) ≤ G y)
    (hunits : ∀ i < J, ∀ χ : Vec d → ℝ, Continuous χ → ∀ ζ : Vec d,
      ν.1 * ∫ y in cube (windowCentre s₀ r q ρ i) (r - s₀),
          χ ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r q ρ i)) * vecNormSq
          (solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
            (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField ν.1 (r - s₀) ω)
            (coeffField_isUniformlyElliptic ν.2 (r - s₀) ω
              (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 y) =
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r q ρ i) (r - s₀))).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) ν)
            (freshEnv M.gamma (windowCentre s₀ r q ρ i) (r - s₀) ω) χ) ζ))
    {Kσ cz β : ℝ} (hcz : 0 < cz)
    (hratio : sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r + 2) ≤
      Kσ * sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r - s₀))
    {a : Fin d} {ζ : Vec d}
    (hpos : 0 < Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube q r) ω))
    (hlow : cz * Real.sqrt (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
      Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube q r) ω) /
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r + 2)) ≤ vecNorm ζ)
    (hclose : ∀ i < J, (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r q ρ i) (r - s₀))).toReal)⁻¹ *
          ∫ p in cube (windowCentre s₀ r q ρ i) (r - s₀ - 2), ν.1 * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
              (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 p -
            solutionGrad (cube (windowCentre s₀ r q ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)) (coeffField ν.1 (r - s₀) ω)
              (coeffField_isUniformlyElliptic ν.2 (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r q ρ i) (r - s₀)).2.1) ζ 0 p) ≤
        β / 16 * vecNorm ζ ^ 2) :
    0 < vecNorm ζ ∧
    (viscousMeasure { M with nu := ν.1, nu_pos := ν.2 } ω none).real (cube q r) *
        ∑ i ∈ Finset.range J, vecDot ((vecNorm ζ)⁻¹ • ζ) (matVecMul
          (ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) ν)
            (freshEnv M.gamma (windowCentre s₀ r q ρ i) (r - s₀) ω)
            fun z ↦ φ z * f (windowMap s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i z)) ((vecNorm ζ)⁻¹ • ζ)) ≤
      2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2 * ∑ c, ivmeasC_A M ν ω G c c +
        J * β / 8 * (viscousMeasure { M with nu := ν.1, nu_pos := ν.2 } ω none).real (cube q r) := by
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  have hσ (m : ℤ) : 0 < sigmaBar M' m := (Annealed.sigmaBar M' m).2
  set T := Matrix.trace (energyTensor M' 0 (cube q r) ω)
  set N := vecNorm ζ
  have hN : 0 < N := lt_of_lt_of_le (mul_pos hcz (Real.sqrt_pos.2
    (div_pos (mul_pos (hσ 0) hpos) (hσ _)))) hlow
  refine ⟨hN, ?_⟩
  have hvol (i : ℕ) : (volume (cube (windowCentre s₀ r q ρ i) (r - s₀))).toReal = ((3 : ℝ) ^ (r - s₀)) ^ d :=
    TwoLevel.chain_volume_cube _ _
  set W := ((3 : ℝ) ^ (r - s₀)) ^ d with hWdef
  have hW : 0 < W := by positivity
  set σw := sigmaBar M' (r - s₀)
  have hσw : 0 < σw := hσ _
  let B (i : ℕ) : Mat d := ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) ν)
    (freshEnv M.gamma (windowCentre s₀ r q ρ i) (r - s₀) ω)
    fun z ↦ φ z * f (windowMap s₀ ((3 : ℝ) ^ (-r) • (ρ - q)) i z)
  have hG' := sum_window_energy_le M' ω (ρ := ρ) hs hQ hφ hφ01 hφ0 hf hf01 hG hG0 hfG a ζ
  have hAnn (c : Fin d) : 0 ≤ ivmeasC_A M ν ω G c c := by
    have h := integral_mul_energyDensity M ν ω G c
    refine nonneg_of_mul_nonneg_right ?_ (hσ 0)
    rw [← h]
    exact integral_nonneg fun y ↦ mul_nonneg (hG0 y) (energyDensity_nonneg M' ω _ y)
  have h1 : ∑ i ∈ Finset.range J, σw * W * vecDot ζ (matVecMul (B i) ζ) ≤
      2 * (sigmaBar M' 0 * ivmeasC_A M ν ω G a a) + 2 * (J * (σw * W * (β / 16 * N ^ 2))) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)) (hG'.trans (add_le_add ?_ ?_))
    · have h := hunits i (Finset.mem_range.1 hi) _ (hφ.mul (hf.comp (continuous_windowMap s₀
        ((3 : ℝ) ^ (-r) • (ρ - q)) i))) ζ
      rw [hvol] at h
      exact h.symm
    · rw [integral_mul_energyDensity M ν ω G a]
    · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine (Finset.sum_le_card_nsmul _ _ (σw * W * (β / 16 * N ^ 2)) fun i hi ↦ ?_).trans_eq
        (by rw [Finset.card_range, nsmul_eq_mul])
      have h := hclose i (Finset.mem_range.1 hi)
      rw [hvol, inv_mul_le_iff₀ (mul_pos hσw hW)] at h
      exact h
  rw [← Finset.mul_sum] at h1
  -- the lower bound of the slope
  have hN2 : cz ^ 2 * (sigmaBar M' 0 * T) ≤ Kσ * σw * N ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hlow 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_pos (hσ 0) hpos).le (hσ _).le), ← mul_div_assoc,
      div_le_iff₀ (hσ _)] at h
    calc _ ≤ N ^ 2 * sigmaBar M' (r + 2) := h
      _ ≤ N ^ 2 * (Kσ * σw) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have hmass := viscousMeasure_none_cube M' ω hQ
  have hVQ : (volume (cube q r)).toReal = (3 ^ s₀) ^ d * W := by
    rw [TwoLevel.chain_volume_cube, hWdef, ← mul_pow, zpow_sub₀ (by norm_num), zpow_natCast]
    congr 1; field_simp
  rw [hVQ] at hmass
  rw [hmass]
  have hsum : ∑ i ∈ Finset.range J, vecDot (N⁻¹ • ζ) (matVecMul (B i) (N⁻¹ • ζ)) =
      N⁻¹ ^ 2 * ∑ i ∈ Finset.range J, vecDot ζ (matVecMul (B i) ζ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ quad_smul _ _ _
  change (3 ^ s₀) ^ d * W * T * ∑ i ∈ Finset.range J, vecDot (N⁻¹ • ζ) (matVecMul (B i) (N⁻¹ • ζ)) ≤ _
  rw [hsum]
  set X := ∑ i ∈ Finset.range J, vecDot ζ (matVecMul (B i) ζ)
  set Y := ivmeasC_A M ν ω G a a
  have hY : Y ≤ ∑ c, ivmeasC_A M ν ω G c c :=
    Finset.single_le_sum (f := fun c ↦ ivmeasC_A M ν ω G c c) (fun c _ ↦ hAnn c) (Finset.mem_univ a)
  set P : ℝ := (3 ^ s₀) ^ d
  have hP : 0 < P := by positivity
  have hKσ : 0 ≤ Kσ := by
    refine nonneg_of_mul_nonneg_left ((hσ (r + 2)).le.trans hratio) hσw
  -- multiply `h1` by `P T / (σw N²)`
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ P * T / (σw * N ^ 2) by positivity)
  have h3 : P * T / (σw * N ^ 2) * (σw * W * X) = P * W * T * (N⁻¹ ^ 2 * X) := by field_simp
  have h4 : P * T / (σw * N ^ 2) * (2 * (J * (σw * W * (β / 16 * N ^ 2)))) = J * β / 8 * (P * W * T) := by
    field_simp; ring
  have h5 : P * T / (σw * N ^ 2) * (2 * (sigmaBar M' 0 * Y)) ≤ 2 * Kσ * P / cz ^ 2 * Y := by
    have hc : T * sigmaBar M' 0 / (σw * N ^ 2) ≤ Kσ / cz ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc _ = 2 * P * Y * (T * sigmaBar M' 0 / (σw * N ^ 2)) := by ring
      _ ≤ 2 * P * Y * (Kσ / cz ^ 2) :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity) (hAnn a))
      _ = _ := by ring
  rw [mul_add, h3, h4] at h2
  refine h2.trans (add_le_add_left (h5.trans (mul_le_mul_of_nonneg_left hY ?_)) _)
  positivity

omit [NeZero d] in
/-- Continuous approximations of the indicator of a closed set. -/
private theorem exists_approx {F : Set (Vec d)} (hF : IsClosed F) :
    ∃ g : ℕ → Vec d → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, g n x ∈ Icc 0 1) ∧
      (∀ n, ∀ x ∈ F, g n x = 1) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (F.indicator 1 x)) := by
  refine ⟨fun n x ↦ hF.apprSeq n x, fun n ↦ NNReal.continuous_coe.comp (hF.apprSeq n).continuous,
    fun n x ↦ ⟨NNReal.coe_nonneg _, ?_⟩, fun n x hx ↦ ?_, fun x ↦ ?_⟩
  · exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x
  · exact congrArg NNReal.toReal (HasOuterApproxClosed.apprSeq_apply_eq_one hF n hx)
  · have h := (NNReal.continuous_coe.tendsto _).comp (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) x)
    refine h.trans_eq (congrArg 𝓝 ?_)
    by_cases hx : x ∈ F <;> simp [hx]

omit [NeZero d] in
/-- The test functions `φ` and `G` tend to the indicators of `U` and of the closure of `Q`. -/
private theorem sum_setIntegral_le {τ : Measure (Vec d)} [IsFiniteMeasure τ] {κ : ℕ → Measure (Vec d)}
    [∀ i, IsFiniteMeasure (κ i)] {U Q : Set (Vec d)} (hU : IsOpen U)
    (hQ0 : τ (frontier Q) = 0) {F : ℕ → Vec d → ℝ} {f₀ : Vec d → ℝ} (hF : ∀ i, Continuous (F i))
    (hF01 : ∀ i x, F i x ∈ Icc 0 1) (hf₀ : Continuous f₀) (hf₀1 : ∀ x, f₀ x ∈ Icc 0 1) {J : ℕ} {T K c : ℝ}
    (h : ∀ φ G : Vec d → ℝ, Continuous φ → (∀ x, φ x ∈ Icc 0 1) → (∀ x ∉ U, φ x = 0) → Continuous G →
      (∀ x, 0 ≤ G x) → (∀ x ∈ Q, f₀ x ≤ G x) →
      T * ∑ i ∈ Finset.range J, ∫ x, φ x * F i x ∂κ i ≤ K * ∫ x, G x ∂τ + c) :
    T * ∑ i ∈ Finset.range J, ∫ x in U, F i x ∂κ i ≤ K * ∫ x in Q, f₀ x ∂τ + c := by
  obtain ⟨g, hg, hg01, hg1, hgt⟩ := exists_approx hU.isClosed_compl
  obtain ⟨g', hg', hg01', hg1', hgt'⟩ := exists_approx (isClosed_closure (s := Q))
  have hdom {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : ‖a * b‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg ha.1 hb.1)]
    exact (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)
  have h1 (i : ℕ) : Tendsto (fun n ↦ ∫ x, (1 - g n x) * F i x ∂κ i) atTop (𝓝 (∫ x in U, F i x ∂κ i)) := by
    rw [← integral_indicator hU.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((continuous_const.sub (hg n)).mul (hF i)).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ .of_forall fun x ↦ hdom ⟨by linarith [(hg01 n x).2], by linarith [(hg01 n x).1]⟩ (hF01 i x))
      (.of_forall fun x ↦ ?_)
    refine (((hgt x).const_sub 1).mul_const (F i x)).trans_eq (congrArg 𝓝 ?_)
    by_cases hx : x ∈ U <;> simp [hx]
  have h2 : Tendsto (fun n ↦ ∫ x, g' n x * f₀ x ∂τ) atTop (𝓝 (∫ x in Q, f₀ x ∂τ)) := by
    have hcl : closure Q =ᵐ[τ] Q := by
      refine eventuallyEqSet_iff.2 ((measure_eq_zero_iff_ae_notMem.1 hQ0).mono fun x hx ↦
        ⟨fun h ↦ ?_, fun h ↦ subset_closure h⟩)
      exact interior_subset (not_not.1 fun hi ↦ hx ⟨h, hi⟩)
    rw [← setIntegral_congr_set hcl, ← integral_indicator isClosed_closure.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hg' n).mul hf₀).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ .of_forall fun x ↦ hdom (hg01' n x) (hf₀1 x)) (.of_forall fun x ↦ ?_)
    refine ((hgt' x).mul_const (f₀ x)).trans_eq (congrArg 𝓝 ?_)
    by_cases hx : x ∈ closure Q <;> simp [hx]
  refine le_of_tendsto_of_tendsto' ((tendsto_finsetSum _ fun i _ ↦ h1 i).const_mul T)
    ((h2.const_mul K).add_const c) fun n ↦ ?_
  refine h (fun x ↦ 1 - g n x) (fun x ↦ g' n x * f₀ x) (continuous_const.sub (hg n))
    (fun x ↦ ⟨by linarith [(hg01 n x).2], by linarith [(hg01 n x).1]⟩) (fun x hx ↦ ?_)
    ((hg' n).mul hf₀) (fun x ↦ mul_nonneg (hg01' n x).1 (hf₀1 x).1) fun x hx ↦ ?_
  · rw [hg1 n x hx, sub_self]
  · rw [hg1' n x (subset_closure hx), one_mul]

omit [NeZero d] in
private theorem vecNorm_normalize {ζ : Vec d} (h : 0 < vecNorm ζ) : vecNorm ((vecNorm ζ)⁻¹ • ζ) = 1 := by
  have h2 : vecNormSq ((vecNorm ζ)⁻¹ • ζ) = 1 := by
    have h3 : vecNormSq ((vecNorm ζ)⁻¹ • ζ) = (vecNorm ζ)⁻¹ ^ 2 * vecNormSq ζ := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h3, ← vecNorm_sq_eq_vecNormSq, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow]
  rw [← vecNorm_sq_eq_vecNormSq] at h2
  exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 h2

omit [NeZero d] in
/-- The part `M^S` of a window is below the part in `A_*`. -/
private theorem slopeEnergyMeasure_dimRestrict_le {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {S : Set (EReal × EReal)} (hS : MeasurableSet S)
    (e : Vec d) : slopeEnergyMeasure e (dimRestrict S A hA) ≤
      (slopeEnergyMeasure e A).restrict (cube 0 (-2)) := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  have hD := measurableSet_dimSet hA hS
  rw [slopeEnergyMeasure_apply (posSemidef_dimRestrict hA hS) e hE, dimRestrict_apply hA hS hE,
    ← slopeEnergyMeasure_apply hA e (hE.inter hD), Measure.restrict_apply hE]
  exact measure_mono (inter_subset_inter_right _ inter_subset_left)

/-- **Step 2e.** The comparison along infinitely many `ν_n` gives `p_Q ∈ F_S`. -/
theorem cellLaw_mem_commonSet (M : ABKModel d) {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (hsupp : ∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ closure (cube 0 0)))
    {S : Set (EReal × EReal)} (hS : MeasurableSet S) {Z : Set (VectorMeasure (Vec d) (Mat d))}
    {s₀ J : ℕ} {r : ℤ} {z : Fin d → ℤ} {ρ : Vec d} (hJ : 0 < J)
    (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) (hQ : cube (latticePt r z) r ⊆ cube 0 0)
    (hconv : ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ν n) ω χ) atTop (𝓝 (∫ᵛ x, χ x ∂•μ ω)))
    (hwin : ∀ i < J, ∀ χ : Vec d → ℝ, Continuous χ →
      Tendsto (fun n ↦ ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) (ν n))
        (freshEnv M.gamma (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀) ω) χ) atTop
        (𝓝 (∫ᵛ x, χ x ∂•μ (freshEnv M.gamma (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀) ω))))
    (hunits : ∀ i < J, ∀ (ν : {v : ℝ // 0 < v}) (χ : Vec d → ℝ), Continuous χ → ∀ ζ : Vec d,
      ν.1 * ∫ y in cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀),
          χ ((3 : ℝ) ^ (-(r - s₀)) • (y - windowCentre s₀ r (latticePt r z) ρ i)) * vecNormSq
          (solutionGrad (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))
            (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀)) (coeffField ν.1 (r - s₀) ω)
            (coeffField_isUniformlyElliptic ν.2 (r - s₀) ω
              (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀)).2.1) ζ 0 y) =
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))).toReal *
          vecDot ζ (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) ν)
            (freshEnv M.gamma (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀) ω) χ) ζ))
    {Kσ cz β : ℝ} (hcz : 0 < cz) (hβ : 0 < β)
    (hratio : ∀ n, sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r + 2) ≤
      Kσ * sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r - s₀))
    (hface : traceMeasure (μ ω) (hμ ω) (frontier (cube (latticePt r z) r)) = 0)
    (hpos : 0 < (traceMeasure (μ ω) (hμ ω)).real (cube (latticePt r z) r))
    (hcomp : ∃ᶠ n in atTop, ∃ (a : Fin d) (ζ : Vec d),
      0 < Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0
        (cube (latticePt r z) r) ω) ∧
      cz * Real.sqrt (sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } 0 *
        Matrix.trace (energyTensor { M with nu := (ν n).1, nu_pos := (ν n).2 } 0
          (cube (latticePt r z) r) ω) /
          sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r + 2)) ≤ vecNorm ζ ∧
      ∀ i < J, (sigmaBar { M with nu := (ν n).1, nu_pos := (ν n).2 } (r - s₀) *
          (volume (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))).toReal)⁻¹ *
          ∫ p in cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀ - 2), (ν n).1 * vecNormSq (
            solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField (ν n).1 0 ω)
              (coeffField_isUniformlyElliptic (ν n).2 0 ω (cube_isDomain 0 0).2.1)
              (Pi.single a 1) 0 p -
            solutionGrad (cube (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))
              (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀))
              (coeffField (ν n).1 (r - s₀) ω)
              (coeffField_isUniformlyElliptic (ν n).2 (r - s₀) ω
                (cube_isDomain (windowCentre s₀ r (latticePt r z) ρ i) (r - s₀)).2.1) ζ 0 p) ≤
        β / 16 * vecNorm ζ ^ 2)
    (hZ : ∀ i < J, windowPart M.gamma S μ hμ s₀ r (latticePt r z) ρ i ω ∈ Z)
    (hmass : ∀ ξ : Vec d, β * vecNormSq ξ ≤ vecDot ξ (matVecMul
      ((J : ℝ)⁻¹ • ∑ i : Fin J, windowPart M.gamma S μ hμ s₀ r (latticePt r z) ρ i ω univ) ξ))
    {K : ℝ} (hK : 2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2 ≤ K) :
    cellLaw (traceMeasure (μ ω) (hμ ω)) r z ∈ commonSet Z s₀ J K (J * β) := by
  classical
  set q := latticePt r z with hq
  set τ := traceMeasure (μ ω) (hμ ω)
  set p := (3 : ℝ) ^ (-r) • (ρ - q) with hp
  let env (i : ℕ) := freshEnv M.gamma (windowCentre s₀ r q ρ i) (r - s₀) ω
  -- one limit direction
  obtain ⟨φ₁, hφ₁, hgood⟩ := extraction_of_frequently_atTop hcomp
  choose a ζ hT hlow hclose using hgood
  have hNpos (n : ℕ) : 0 < vecNorm (ζ n) := by
    refine lt_of_lt_of_le (mul_pos hcz (Real.sqrt_pos.2 (div_pos (mul_pos ?_ (hT n)) ?_))) (hlow n)
    · exact (Annealed.sigmaBar _ _).2
    · exact (Annealed.sigmaBar _ _).2
  obtain ⟨e, he, φ₂, hφ₂, hlim⟩ := QuenchedIntermittency.Flat.qievery_isCompact_sphere.tendsto_subseq
    fun n ↦ vecNorm_normalize (hNpos n)
  have he' : vecNorm e = 1 := he
  have hφ := hφ₁.comp hφ₂
  let b : Bool := decide (0 < p 0)
  have hmap (i : ℕ) : windowMap s₀ (if b then Pi.single 0 1 else 0) i = windowMap s₀ p i :=
    funext fun x ↦ by rw [windowMap, windowMap, windowShift_eq]
  have hc0 : closure (cube (0 : Vec d) (-2)) ⊆ closure (cube 0 0) :=
    closure_mono (TwoLevel.chainA_cube_subset _ (by norm_num))
  have hpsd (i : ℕ) (_ : i < J) : ∀ E, MeasurableSet E →
      (windowPart M.gamma S μ hμ s₀ r q ρ i ω E).PosSemidef := posSemidef_dimRestrict (hμ (env i)) hS
  have hsup (i : ℕ) (_ : i < J) : ∀ E, MeasurableSet E → windowPart M.gamma S μ hμ s₀ r q ρ i ω E =
      windowPart M.gamma S μ hμ s₀ r q ρ i ω (E ∩ closure (cube (0 : Vec d) 0)) := fun E hE ↦
    dimRestrict_inter (hμ (env i)) hS hE isClosed_closure.measurableSet
      (subset_closure.trans hc0)
  refine ⟨witness s₀ J (if b then Pi.single 0 1 else 0) e
    fun i ↦ windowPart M.gamma S μ hμ s₀ r q ρ i ω, ⟨b, e, _, he', hZ, rfl⟩, ?_, fun f hf hf01 ↦ ?_⟩
  · -- the mass
    have h1 : (witness s₀ J (if b then Pi.single 0 1 else 0) e
        fun i ↦ windowPart M.gamma S μ hμ s₀ r q ρ i ω).real univ = ∑ i ∈ Finset.range J,
          vecDot e (matVecMul (windowPart M.gamma S μ hμ s₀ r q ρ i ω univ) e) := by
      rw [measureReal_def, witness, Measure.finsetSum_apply, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpi := hpsd i (Finset.mem_range.1 hi)
        rw [Measure.map_apply (continuous_windowMap _ _ _).measurable .univ, preimage_univ,
          slopeEnergyMeasure_apply hpi e .univ, ENNReal.toReal_ofReal]
        exact (hpi _ .univ).dotProduct_mulVec_nonneg e
      · intro i hi
        rw [Measure.map_apply (continuous_windowMap _ _ _).measurable .univ, preimage_univ,
          slopeEnergyMeasure_apply (hpsd i (Finset.mem_range.1 hi)) e .univ]
        exact ENNReal.ofReal_ne_top
    have h2 := hmass e
    rw [← vecNorm_sq_eq_vecNormSq, he', one_pow, mul_one] at h2
    have h3 : vecDot e (matVecMul ((J : ℝ)⁻¹ • ∑ i : Fin J,
        windowPart M.gamma S μ hμ s₀ r q ρ i ω univ) e) = (J : ℝ)⁻¹ * ∑ i ∈ Finset.range J,
          vecDot e (matVecMul (windowPart M.gamma S μ hμ s₀ r q ρ i ω univ) e) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ windowPart M.gamma S μ hμ s₀ r q ρ i ω univ) J]
      change e ⬝ᵥ Matrix.mulVec _ e = _ * ∑ i ∈ _, e ⬝ᵥ Matrix.mulVec _ e
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, smul_eq_mul]
    rw [h3, ← div_eq_inv_mul, le_div_iff₀' (Nat.cast_pos.2 hJ)] at h2
    rw [h1]
    exact h2
  -- the inequality in the limit, for the test functions
  let κ (i : ℕ) : Measure (Vec d) := slopeEnergyMeasure e (μ (env i))
  have hκ (i : ℕ) : IsFiniteMeasure (κ i) := isFiniteMeasure_slopeEnergyMeasure (μ (env i)) e
  have hquad : Continuous fun x : Vec d × Mat d ↦ vecDot x.1 (matVecMul x.2 x.1) := by
    unfold vecDot matVecMul
    fun_prop
  have hfΦ : Continuous fun y : Vec d ↦ f ((3 : ℝ) ^ (-r) • (y - q)) := by fun_prop
  have hlimit : τ.real (cube q r) * ∑ i ∈ Finset.range J, ∫ x in cube 0 (-2), f (windowMap s₀ p i x) ∂κ i ≤
      2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2 * ∫ y in cube q r, f ((3 : ℝ) ^ (-r) • (y - q)) ∂τ +
        J * β / 8 * τ.real (cube q r) := by
    refine sum_setIntegral_le (τ := τ) (κ := κ) (U := cube 0 (-2)) (Q := cube q r)
      (F := fun i x ↦ f (windowMap s₀ p i x)) (f₀ := fun y ↦ f ((3 : ℝ) ^ (-r) • (y - q))) (J := J)
      (T := τ.real (cube q r)) (K := 2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2)
      (c := J * β / 8 * τ.real (cube q r)) (cube_isDomain 0 (-2)).1 hface
      (fun i ↦ hf.comp (continuous_windowMap s₀ p i)) (fun i x ↦ hf01 _) hfΦ (fun x ↦ hf01 _)
      fun φ G hφc hφ01 hφ0 hG hG0 hfG ↦ ?_
    have hTlim := (tendsto_viscousMeasure_cube M (hμ ω) (hsupp ω) hconv (measurableSet_cube q r)
      hface).comp hφ.tendsto_atTop
    have hGlim : Tendsto (fun n ↦ ∑ c, ivmeasC_A M (ν (φ₁ (φ₂ n))) ω G c c) atTop
        (𝓝 (∫ x, G x ∂τ)) := by
      rw [integral_traceMeasure (hμ ω) (hsupp ω) hG]
      exact tendsto_finsetSum _ fun c _ ↦ (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hconv G hG) c) c).comp
        hφ.tendsto_atTop
    have hquadlim : Tendsto (fun n ↦ ∑ i ∈ Finset.range J, vecDot ((vecNorm (ζ (φ₂ n)))⁻¹ • ζ (φ₂ n))
        (matVecMul (ivmeasC_A M (ivscale_viscosity M.gamma (r - s₀) (ν (φ₁ (φ₂ n)))) (env i)
          fun x ↦ φ x * f (windowMap s₀ p i x)) ((vecNorm (ζ (φ₂ n)))⁻¹ • ζ (φ₂ n)))) atTop
        (𝓝 (∑ i ∈ Finset.range J, ∫ x, φ x * f (windowMap s₀ p i x) ∂κ i)) := by
      refine tendsto_finsetSum _ fun i hi ↦ ?_
      have hc : Continuous fun x ↦ φ x * f (windowMap s₀ p i x) :=
        hφc.mul (hf.comp (continuous_windowMap s₀ p i))
      rw [integral_slopeEnergyMeasure (hμ (env i)) (hsupp (env i)) e hc]
      exact (hquad.tendsto (e, _)).comp (hlim.prodMk_nhds
        ((hwin i (Finset.mem_range.1 hi) _ hc).comp hφ.tendsto_atTop))
    refine le_of_tendsto_of_tendsto' (hTlim.mul hquadlim)
      ((hGlim.const_mul _).add (hTlim.const_mul _)) fun n ↦ ?_
    exact (sum_quad_le M (ν (φ₁ (φ₂ n))) ω hs hQ hφc hφ01 hφ0 hf hf01 hG hG0 hfG
      (fun i hi ↦ hunits i hi _) hcz (hratio _) (hT _) (hlow _) (hclose _)).2
  -- the witness is below the windows, and the law of the cell appears
  have h1 : ∫ x, f x ∂witness s₀ J (if b then Pi.single 0 1 else 0) e
      (fun i ↦ windowPart M.gamma S μ hμ s₀ r q ρ i ω) ≤
      ∑ i ∈ Finset.range J, ∫ x in cube 0 (-2), f (windowMap s₀ p i x) ∂κ i := by
    rw [integral_witness hpsd hsup hf]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    have hc : Continuous fun x ↦ f (windowMap s₀ p i x) := hf.comp (continuous_windowMap s₀ p i)
    simp only [hmap]
    rw [← integral_slopeEnergyMeasure (hpsd i hi') (hsup i hi') e hc]
    refine integral_mono_measure (slopeEnergyMeasure_dimRestrict_le (hμ (env i)) hS e)
      (.of_forall fun x ↦ (hf01 _).1) (Integrable.of_bound hc.aestronglyMeasurable 1
        (.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (hf01 _).1]
    exact (hf01 _).2
  have hcell (y : Vec d) : cellMap r z y = (3 : ℝ) ^ (-r) • (y - q) := by
    funext i
    simp only [cellMap, hq, latticePt, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zpow_neg]
    field_simp
  have h2 : τ.real (cube q r) * ∫ x, f x ∂cellLaw τ r z =
      ∫ y in cube q r, f ((3 : ℝ) ^ (-r) • (y - q)) ∂τ := by
    rw [cellLaw, integral_smul_measure, integral_map (measurable_cellMap r z).aemeasurable
      hf.aestronglyMeasurable, ENNReal.toReal_inv, smul_eq_mul]
    simp only [hcell]
    exact mul_inv_cancel_left₀ hpos.ne' _
  have h3 : 0 ≤ ∫ x, f x ∂cellLaw τ r z := integral_nonneg fun x ↦ (hf01 x).1
  rw [← h2] at hlimit
  have h4 : ∑ i ∈ Finset.range J, ∫ x in cube 0 (-2), f (windowMap s₀ p i x) ∂κ i ≤
      2 * Kσ * (3 ^ s₀) ^ d / cz ^ 2 * (∫ x, f x ∂cellLaw τ r z) + J * β / 8 := by
    refine le_of_mul_le_mul_left (hlimit.trans_eq ?_) hpos
    ring
  have h5 := mul_le_mul_of_nonneg_right hK h3
  have h6 : 0 < J * β := mul_pos (Nat.cast_pos.2 hJ) hβ
  linarith

end ScalarMultifractal.One.Pair
