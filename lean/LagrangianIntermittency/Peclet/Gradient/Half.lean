module

public import LagrangianIntermittency.Peclet.Gradient.Cacc
public import LagrangianIntermittency.Peclet.Gradient.Geo
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The Caccioppoli step of Lemma 5.1 on balls `B_{1/2}(x₀)`, `x₀ ∈ □_0` (`05-peclet.tex:14-16`)

`‖∇v‖_{L̲²(B_{1/2}(x₀))} ≤ A (1 + θ) ‖v - (v)_{□_1}‖_{L̲²(□_1)}` for a weak solution of
`-∇·(Id + b)∇v = 0` in `□_1` with `b` skew and `|b| ≤ (3√d/2) θ`, where `A = A(d)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section4.Support AnomalousScaling
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

namespace LagrangianIntermittency

variable {d : ℕ}

/-- Subtracting a constant from an `H¹` function on a bounded open convex set. -/
theorem ligrad_exists_sub_const {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U) (v : H1Function U)
    (c : ℝ) : ∃ u : H1Function U, (∀ x, u x = v x - c) ∧ u.grad = v.grad := by
  let k : H1Function U := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (f := fun _ ↦ c)
    contDiff_const
  refine ⟨v - k, fun x ↦ by simp [k, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
    H1Function.ofContDiffOnIsSobolevRegularDomain], ?_⟩
  funext x
  simp [k, H1Function.ofContDiffOnIsOpenBoundedConvexDomain,
    H1Function.ofContDiffOnIsSobolevRegularDomain]
  rfl

/-- **Caccioppoli on `B_{1/2}(x₀)`**: the constant `A` depends only on `d`. -/
theorem ligrad_energy_half (d : ℕ) [NeZero d] : ∃ A : ℝ, 0 ≤ A ∧ ∀ {x₀ : Vec d},
    x₀ ∈ cube (0 : Vec d) 0 → ∀ {b : Vec d → Mat d}, Measurable b → ∀ {θ : ℝ}, 0 ≤ θ →
    (∀ x ∈ cube (0 : Vec d) 1, matTranspose (b x) = -b x) →
    (∀ x ∈ cube (0 : Vec d) 1, matrixOperatorNorm (b x) ≤ 3 / 2 * Real.sqrt d * θ) →
    ∀ v : H1Function (cube (0 : Vec d) 1),
      IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) (cube (0 : Vec d) 1) v 0 →
      vectorNormalizedL2On (euclideanBall x₀ (1 / 2)) v.grad ≤
        A * (1 + θ) * normalizedL2On (cube (0 : Vec d) 1) fun y ↦ v y - volumeAverage (cube 0 1) v := by
  set U : Set (Vec d) := cube (0 : Vec d) 1 with hUdef
  set VU : ℝ := (volume U).toReal with hVU
  set ω : ℝ := (volume (smallContrastUnitBall d)).toReal with hω
  set Kc : ℝ := |2 * Homogenization.quantitativeBallCutoffGradientConst d| with hKc
  set c₁ : ℝ := 3 / 2 * Real.sqrt d with hc₁
  have hd1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  have hc₁1 : 1 ≤ c₁ := by rw [hc₁]; linarith
  refine ⟨2 * Real.sqrt d * Kc * c₁ * Real.sqrt (VU / (ω * (1 / 2) ^ d)), by positivity, ?_⟩
  intro x₀ hx₀ b hb θ hθ hskew hbθ v hv
  have hUd : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_cube_zero _
  have : IsFiniteMeasure (volumeMeasureOn U) := hUd.isFiniteMeasure_restrict_volume
  set B := euclideanBall x₀ (1 / 2) with hB
  have hBU : B ⊆ U := ligrad_ball_subset_cube hx₀ (by norm_num) (by norm_num)
  have hball1 : euclideanBall x₀ 1 ⊆ U := ligrad_ball_subset_cube hx₀ zero_le_one le_rfl
  let φ := Homogenization.QuantitativeBallCutoff.canonical x₀ (1 / 2) 1 (by norm_num) (by norm_num)
  have hφs : tsupport φ.toFun ⊆ U := φ.support_subset.trans hball1
  obtain ⟨u, hu, hug⟩ := ligrad_exists_sub_const hUd v (volumeAverage U v)
  have hweak : IsDivFormWeakSolutionOn (fun x ↦ 1 + b x) U u 0 := by
    intro ψ
    have := hv ψ
    simpa only [hug] using this
  have hcacc := ligrad_caccioppoli hUd hb (M := c₁ * θ) (by positivity) hskew
    (fun x hx ↦ by simpa [hc₁, mul_assoc] using hbθ x hx) φ.smooth φ.hasCompactSupport hφs
    (fun x ↦ abs_le.2 ⟨by linarith [φ.nonneg x], φ.le_one x⟩) (K := Kc)
    (fun x ↦ (φ.gradient_bound x).trans (by
      refine le_trans (le_of_eq ?_) (le_abs_self _)
      norm_num; ring)) hweak
  rw [hug] at hcacc
  have hG : MemVectorL2 U v.grad := v.grad_memVectorL2
  have hAint : IntegrableOn (fun x ↦ φ.toFun x ^ 2 * vecNormSq (v.grad x)) U :=
    (integrableOn_vecNormSq_of_memVectorL2 hG).bdd_mul (φ.smooth.continuous.pow 2).aestronglyMeasurable
      (c := 1) (Filter.Eventually.of_forall fun x ↦ by
        have := φ.nonneg x; have := φ.le_one x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hBle : ∫ x in B, vecNormSq (v.grad x) ≤ ∫ x in U, φ.toFun x ^ 2 * vecNormSq (v.grad x) :=
    calc ∫ x in B, vecNormSq (v.grad x) = ∫ x in B, φ.toFun x ^ 2 * vecNormSq (v.grad x) :=
          setIntegral_congr_fun (isOpen_euclideanBall _ _).measurableSet fun x hx ↦ by
            rw [φ.eq_one_on_inner x hx]; ring
      _ ≤ _ := setIntegral_mono_set hAint (Filter.Eventually.of_forall fun x ↦
            mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)) (Filter.Eventually.of_forall hBU)
  have hvolB : (volume B).toReal = ω * (1 / 2) ^ d :=
    volume_euclideanBall_toReal_eq_unit_mul_pow x₀ (by norm_num)
  have hω0 : 0 < ω := lt_of_le_of_ne ENNReal.toReal_nonneg
    (Ne.symm (Homogenization.Book.Ch01.volume_euclideanBall_toReal_ne_zero (0 : Vec d) one_pos))
  have hBpos : 0 < (volume B).toReal := by rw [hvolB]; positivity
  have h0 : (0 : Vec d) ∈ U := by rw [hUdef, mem_cube_iff_norm_sub_lt]; simp
  have hVUpos : 0 < VU := ENNReal.toReal_pos (hUd.isOpen.measure_pos volume ⟨0, h0⟩).ne'
    hUd.isBoundedDomain.isBounded.measure_lt_top.ne
  have hsq := sqrt_integral_vecNormSq_eq_sqrt_volume_mul_vectorNormalizedL2On hBpos
    (hG.mono_measure (Measure.restrict_mono hBU le_rfl))
  set E := vectorNormalizedL2On B v.grad with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hI : ∫ x in B, vecNormSq (v.grad x) ∂volume = (volume B).toReal * E ^ 2 := by
    have := congrArg (· ^ 2) hsq
    simp only [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ vecNormSq_nonneg (v.grad x)),
      Real.sq_sqrt hBpos.le] at this
    exact this
  set N := normalizedL2On U fun y ↦ v y - volumeAverage U v with hN
  have hN2 : ∫ x in U, u x ^ 2 = VU * N ^ 2 := by
    rw [hN, normalizedL2On_sq, volumeAverage, ← hVU, ← mul_assoc, mul_inv_cancel₀ hVUpos.ne', one_mul]
    exact setIntegral_congr_fun hUd.isOpen.measurableSet fun x _ ↦ by simp only [hu x]
  rw [hN2] at hcacc
  have hN0 : 0 ≤ N := normalizedL2On_nonneg _ _
  have hEsq : (volume B).toReal * E ^ 2 ≤ 4 * d * Kc ^ 2 * (1 + c₁ * θ) ^ 2 * (VU * N ^ 2) := by
    rw [← hI]; exact hBle.trans hcacc
  have hVb : (volume B).toReal = ω * (1 / 2) ^ d := hvolB
  have hR0 : 0 ≤ 2 * Real.sqrt d * Kc * c₁ * Real.sqrt (VU / (ω * (1 / 2) ^ d)) * (1 + θ) * N := by
    positivity
  refine (pow_le_pow_iff_left₀ hE0 hR0 two_ne_zero).1 ?_
  have hRsq : (2 * Real.sqrt d * Kc * c₁ * Real.sqrt (VU / (ω * (1 / 2) ^ d)) * (1 + θ) * N) ^ 2 =
      4 * d * Kc ^ 2 * c₁ ^ 2 * (1 + θ) ^ 2 * (VU / (ω * (1 / 2) ^ d)) * N ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      Real.sq_sqrt (div_nonneg hVUpos.le (by positivity : (0 : ℝ) ≤ ω * (1 / 2) ^ d))]
    ring
  rw [hRsq]
  have hVb0 : 0 < ω * (1 / 2) ^ d := by positivity
  rw [hVb] at hEsq
  have h1 : (1 + c₁ * θ) ^ 2 ≤ c₁ ^ 2 * (1 + θ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hconst : 0 ≤ 4 * (d : ℝ) * Kc ^ 2 * (VU * N ^ 2) := by positivity
  have h2 : E ^ 2 ≤ 4 * d * Kc ^ 2 * (1 + c₁ * θ) ^ 2 * (VU * N ^ 2) / (ω * (1 / 2) ^ d) := by
    rw [le_div_iff₀ hVb0]; linarith
  refine h2.trans ?_
  rw [div_le_iff₀ hVb0]
  calc 4 * d * Kc ^ 2 * (1 + c₁ * θ) ^ 2 * (VU * N ^ 2)
      = (4 * d * Kc ^ 2 * (VU * N ^ 2)) * (1 + c₁ * θ) ^ 2 := by ring
    _ ≤ (4 * d * Kc ^ 2 * (VU * N ^ 2)) * (c₁ ^ 2 * (1 + θ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hconst
    _ = _ := by field_simp
