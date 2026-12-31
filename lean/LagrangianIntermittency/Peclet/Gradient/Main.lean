module

public import LagrangianIntermittency.Peclet.Gradient.Half
public import LagrangianIntermittency.Peclet.Gradient.Iter
public import LagrangianIntermittency.Peclet.Gradient.Leb
public import LagrangianIntermittency.Peclet.Gradient.Scale
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Lemma 5.1: the interior gradient estimate (`05-peclet.tex:8-19`)

Let `b : □_1 → ℝ^{d×d}` be antisymmetric with `b(0) = 0` and `|b(x) - b(y)| ≤ θ |x - y|^α`, and let
`v ∈ H¹(□_1)` solve `-∇·(Id + b)∇v = 0`. Then for a.e. `x ∈ □_0`
`|∇v(x)| ≤ C e^{C/α} (1 + θ)^{1 + d/(2α)} ‖v - (v)_{□_1}‖_{L̲²(□_1)}`, `C = C(d)`.

Proof: Caccioppoli (`Half`), the dyadic Campanato iteration on `B_{2^{-l} t₀}(x)`, `t₀ = ½ (1+θ)^{-1/α}`
(`Step`, `Iter`), and Lebesgue points (`Leb`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support AnomalousScaling
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported Filter Topology

namespace LagrangianIntermittency

variable {d : ℕ}

private theorem ligrad_normalized_sq {W : Set (Vec d)} {F : Vec d → Vec d}
    (hW : 0 < (volume W).toReal) (hF : MemVectorL2 W F) :
    vectorNormalizedL2On W F ^ 2 = (volume W).toReal⁻¹ * ∫ x in W, vecNormSq (F x) := by
  have h := congrArg (· ^ 2) (sqrt_integral_vecNormSq_eq_sqrt_volume_mul_vectorNormalizedL2On hW hF)
  simp only [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ vecNormSq_nonneg (F x)),
    Real.sq_sqrt hW.le] at h
  rw [h]
  field_simp

/-- **Lemma 5.1 (interior gradient estimate)**, with `C = C(d)` quantified before `α` and `θ`. -/
theorem ligrad_gradient_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∀ θ : ℝ, 0 ≤ θ → ∀ b : Vec d → Mat d,
    (∀ x ∈ cube (0 : Vec d) 1, matTranspose (b x) = -b x) → b 0 = 0 →
    (∀ x ∈ cube (0 : Vec d) 1, ∀ y ∈ cube (0 : Vec d) 1,
      matrixOperatorNorm (b x - b y) ≤ θ * vecNorm (x - y) ^ α) →
    ∀ v : H1Function (cube (0 : Vec d) 1),
      IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) (cube (0 : Vec d) 1) v 0 →
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), vecNorm (v.grad x) ≤
        C * Real.exp (C / α) * (1 + θ) ^ (1 + (d : ℝ) / (2 * α)) *
          normalizedL2On (cube (0 : Vec d) 1) fun y ↦ v y - volumeAverage (cube 0 1) v := by
  obtain ⟨A, hA0, hAhalf⟩ := ligrad_energy_half d
  obtain ⟨κ, hκ, hleb⟩ := ligrad_lebesgue d
  set c : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  refine ⟨(Real.sqrt κ)⁻¹ * A + 2 * c + 1, by positivity, ?_⟩
  intro α hα hα1 θ hθ b hskew hb0 hH v hv
  classical
  have hUd : IsOpenBoundedConvexDomain (cube (0 : Vec d) 1) := isOpenBoundedConvexDomain_cube_zero 1
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) 1)) := hUd.isFiniteMeasure_restrict_volume
  -- the field extended by zero is measurable
  set b₁ : Vec d → Mat d := (cube (0 : Vec d) 1).piecewise b 0 with hb₁
  have hmeas : Measurable b₁ :=
    (ligrad_continuousOn hα hH).measurable_piecewise continuousOn_const hUd.isOpen.measurableSet
  have hb₁U : ∀ x ∈ cube (0 : Vec d) 1, b₁ x = b x := fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hv₁ : IsDivFormWeakSolutionOn (fun x ↦ 1 + b₁ x) (cube (0 : Vec d) 1) v 0 := by
    intro φ
    rw [← hv φ]
    exact setIntegral_congr_fun hUd.isOpen.measurableSet fun x hx ↦ by
      simp only [hb₁U x hx]
  have hskew₁ : ∀ x ∈ cube (0 : Vec d) 1, matTranspose (b₁ x) = -b₁ x := fun x hx ↦ by
    rw [hb₁U x hx]; exact hskew x hx
  have h0 : (0 : Vec d) ∈ cube (0 : Vec d) 1 := by rw [mem_cube_iff_norm_sub_lt]; simp
  have hd1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have hbθ : ∀ x ∈ cube (0 : Vec d) 1, matrixOperatorNorm (b₁ x) ≤ 3 / 2 * Real.sqrt d * θ := by
    intro x hx
    rw [hb₁U x hx]
    have h1 := hH x hx 0 h0
    rw [hb0, sub_zero, sub_zero] at h1
    have hv1 := ligrad_vecNorm_le_of_mem_cube hx
    have h2 : vecNorm x ^ α ≤ 3 / 2 * Real.sqrt d :=
      (Real.rpow_le_rpow (vecNorm_nonneg _) hv1 hα.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) hα1).trans_eq (Real.rpow_one _))
    nlinarith [mul_le_mul_of_nonneg_left h2 hθ]
  have hx₀U : ∀ x₀ ∈ cube (0 : Vec d) 0, x₀ ∈ cube (0 : Vec d) 1 := fun x₀ hx₀ ↦
    ligrad_ball_subset_cube hx₀ (t := 1 / 2) (by norm_num) (by norm_num)
      (center_mem_euclideanBall x₀ (by norm_num))
  have hf := (integrableOn_vecNormSq_of_memVectorL2 (v.grad_memVectorL2)).integrable_indicator
    (isOpenBoundedConvexDomain_cube_zero (d := d) 1).isOpen.measurableSet
  have hf0 : ∀ x, 0 ≤ (cube (0 : Vec d) 1).indicator (fun x ↦ vecNormSq (v.grad x)) x := fun x ↦
    Set.indicator_nonneg (fun y _ ↦ vecNormSq_nonneg _) x
  filter_upwards [ae_restrict_of_ae (hleb hf hf0), ae_restrict_mem
    (isOpenBoundedConvexDomain_cube_zero (d := d) 0).isOpen.measurableSet] with x₀ hLeb hx₀
  have hG : MemVectorL2 (cube (0 : Vec d) 1) v.grad := v.grad_memVectorL2
  have hx₀' := hx₀U x₀ hx₀
  have ht0 : 0 < ligradScale α θ := ligradScale_pos hθ α
  have ht0le : ligradScale α θ ≤ 1 / 2 := ligradScale_le hα hθ
  set t₀ := ligradScale α θ with ht₀
  have hball0 : euclideanBall x₀ t₀ ⊆ cube (0 : Vec d) 1 :=
    ligrad_ball_subset_cube hx₀ ht0.le (ht0le.trans (by norm_num))
  have hball1 : euclideanBall x₀ (1 / 2) ⊆ cube (0 : Vec d) 1 :=
    ligrad_ball_subset_cube hx₀ (by norm_num) (by norm_num)
  have hHb : ∀ x ∈ euclideanBall x₀ t₀,
      matrixOperatorNorm (b₁ x - b₁ x₀) ≤ θ * vecNorm (x - x₀) ^ α := fun x hx ↦ by
    rw [hb₁U x (hball0 hx), hb₁U x₀ hx₀']
    exact hH x (hball0 hx) x₀ hx₀'
  have hit := fun l ↦ ligrad_iterate ht0 hα hα1 hθ (ligradScale_mul_rpow_le hα hθ) hball0 hmeas
    (hskew₁ x₀ hx₀') hHb hv₁ l
  set N := normalizedL2On (cube (0 : Vec d) 1) fun y ↦ v y - volumeAverage (cube 0 1) v with hN
  have hN0 : 0 ≤ N := normalizedL2On_nonneg _ _
  have hEhalf := hAhalf hx₀ hmeas hθ hskew₁ hbθ v hv₁
  -- from `1/2` to `t₀`
  have hω0 : 0 < (volume (smallContrastUnitBall d)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero (0 : Vec d) one_pos))
  have hwb : ∀ t : ℝ, 0 < t → 0 < (volume (euclideanBall x₀ t)).toReal := fun t ht ↦ by
    rw [volume_euclideanBall_toReal_eq_unit_mul_pow x₀ ht]; positivity
  have hEt0 : vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad ≤
      (1 + θ) ^ ((d : ℝ) / (2 * α)) * vectorNormalizedL2On (euclideanBall x₀ (1 / 2)) v.grad := by
    have hsub : euclideanBall x₀ t₀ ⊆ euclideanBall x₀ (1 / 2) := by
      rcases ht0le.lt_or_eq with h | h
      · exact euclideanBall_subset_euclideanBall ht0.le h
      · rw [h]
    have h := vectorNormalizedL2On_le_of_subset hsub (hwb _ (by norm_num)) (hwb _ ht0)
      (memHilbertVectorL2_hilbertifyVecField (hG.mono_measure (Measure.restrict_mono hball1 le_rfl)))
    rwa [volume_euclideanBall_toReal_eq_unit_mul_pow x₀ (by norm_num : (0 : ℝ) < 1 / 2),
      volume_euclideanBall_toReal_eq_unit_mul_pow x₀ ht0, mul_div_mul_left _ _ hω0.ne',
      ligradScale_sqrt_ratio hα hθ d] at h
  set R : ℝ := Real.exp (c * (2 / α)) * vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad with hR
  have hR0 : 0 ≤ R := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hK : ∀ l : ℕ, (volume (euclideanBall x₀ (t₀ / 2 ^ l))).toReal⁻¹ *
      ∫ y in euclideanBall x₀ (t₀ / 2 ^ l),
        (cube (0 : Vec d) 1).indicator (fun x ↦ vecNormSq (v.grad x)) y ≤ R ^ 2 := by
    intro l
    have htl : 0 < t₀ / 2 ^ l := by positivity
    have hsubl : euclideanBall x₀ (t₀ / 2 ^ l) ⊆ cube (0 : Vec d) 1 :=
      ligrad_ball_subset_cube hx₀ htl.le
        ((div_le_self ht0.le (one_le_pow₀ (by norm_num))).trans (ht0le.trans (by norm_num)))
    have hint : ∫ y in euclideanBall x₀ (t₀ / 2 ^ l),
        (cube (0 : Vec d) 1).indicator (fun x ↦ vecNormSq (v.grad x)) y =
        ∫ y in euclideanBall x₀ (t₀ / 2 ^ l), vecNormSq (v.grad y) :=
      setIntegral_congr_fun (isOpen_euclideanBall _ _).measurableSet fun y hy ↦
        Set.indicator_of_mem (hsubl hy) _
    rw [hint, ← ligrad_normalized_sq (hwb _ htl)
      (hG.mono_measure (Measure.restrict_mono hsubl le_rfl))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hit l) 2
  have hlebR := hLeb (fun l : ℕ ↦ t₀ / 2 ^ l) (R ^ 2) (fun l ↦ by positivity)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
    hK
  rw [Set.indicator_of_mem hx₀'] at hlebR
  have hvn : vecNorm (v.grad x₀) ≤ R / Real.sqrt κ := by
    refine (pow_le_pow_iff_left₀ (vecNorm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, div_pow, Real.sq_sqrt hκ.le, le_div_iff₀ hκ]
    linarith
  have h1θ : 0 < 1 + θ := by linarith
  set P : ℝ := (1 + θ) ^ ((d : ℝ) / (2 * α)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos h1θ _
  have hE1 : vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad ≤ P * (A * (1 + θ) * N) :=
    hEt0.trans (mul_le_mul_of_nonneg_left hEhalf hP0.le)
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hexp : Real.exp (c * (2 / α)) ≤ Real.exp (((Real.sqrt κ)⁻¹ * A + 2 * c + 1) / α) := by
    refine Real.exp_le_exp.2 ?_
    rw [show c * (2 / α) = 2 * c / α by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (inv_nonneg.2 hsk.le) hA0]) hα.le
  have hrew : (1 + θ) ^ (1 + (d : ℝ) / (2 * α)) = (1 + θ) * P := by
    rw [Real.rpow_add h1θ, Real.rpow_one]
  rw [hrew]
  refine hvn.trans ?_
  have hX : 0 ≤ (1 + θ) * P * N := by positivity
  calc R / Real.sqrt κ = (Real.sqrt κ)⁻¹ * (Real.exp (c * (2 / α)) *
          vectorNormalizedL2On (euclideanBall x₀ t₀) v.grad) := by rw [hR]; ring
    _ ≤ (Real.sqrt κ)⁻¹ * (Real.exp (c * (2 / α)) * (P * (A * (1 + θ) * N))) := by
        gcongr
    _ = ((Real.sqrt κ)⁻¹ * A) * Real.exp (c * (2 / α)) * ((1 + θ) * P * N) := by ring
    _ ≤ ((Real.sqrt κ)⁻¹ * A + 2 * c + 1) * Real.exp (((Real.sqrt κ)⁻¹ * A + 2 * c + 1) / α) *
          ((1 + θ) * P * N) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hexp (Real.exp_pos _).le
          (by positivity)) hX
    _ = _ := by ring
