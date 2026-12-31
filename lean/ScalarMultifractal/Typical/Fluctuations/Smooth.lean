module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import ScalarMultifractal.Typical.Fluctuations.ScalarTest
public import ScalarMultifractal.Typical.Height.Inviscid
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Variance.Main.Cells
import MatrixChaos.Frozen.exists_isSlBrownian
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Typical.Fluctuations.Brownian
import ScalarMultifractal.Typical.Fluctuations.Energy
import ScalarMultifractal.Typical.Fluctuations.EnergyMoments
import ScalarMultifractal.Typical.Fluctuations.MatrixTest
import ScalarMultifractal.Typical.Fluctuations.SecondMoment
import ScalarMultifractal.Typical.Fluctuations.Startup
import ScalarMultifractal.Typical.Fluctuations.Tests
import ScalarMultifractal.Typical.Height.Gradient

/-! # Smooth tests of the density of a direction (Proposition 10.11, Step 2)

Source: `sections/10b-heights.tex:135-139`. For a smooth compactly supported `f`, the cell average
of `Y f(z_H(Y))` is close in mean to the Gaussian mean of `f`: the energy is replaced by the
gradient (Lemma 10.10), the average over the cells by the Brownian mean (Lemma 10.9), and the
Brownian mean is a Gaussian integral. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
  IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The chain of comparisons for one realization. -/
private theorem chain_le {I : Set (Fin d → ℤ)} (hI : I.Finite) {F : ℝ → ℝ} {y x u v : I → ℝ}
    {C K e m : ℝ}
    (hF : ∀ a b, |F a - F b| ≤ C * |a - b|) (hu : ∀ i, |u i - F (x i)| ≤ K * v i) :
    |(cellAvg I fun i ↦ F (y i)) - m| ≤
      C * cellAvg I (fun i ↦ |y i - x i|) + (|cellAvg I u - e| + (|e - m| + K * cellAvg I v)) := by
  have := hI.fintype
  have h1 : |cellAvg I (fun i ↦ F (y i)) - cellAvg I u| ≤ C * cellAvg I (fun i ↦ |y i - x i|) + K *
    cellAvg I v := by
    simp only [crvar2_cellAvg_eq]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ by positivity)]
    calc _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, (C * |y i - x i| + K * v i) := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) (by positivity)
          refine (abs_sub_le _ (F (x i)) _).trans (add_le_add (hF _ _) ?_)
          rw [abs_sub_comm]
          exact hu i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have h2 := abs_sub_le (cellAvg I fun i ↦ F (y i)) (cellAvg I u) m
  have h3 := abs_sub_le (cellAvg I u) e m
  linarith

/-- The expectation of the chain of comparisons. -/
private theorem lintegral_chain_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T D₁ D₂ V : Ω → ℝ}
    {C K δ a b s : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hD₁ : ∀ ω, 0 ≤ D₁ ω)
    (hV : ∀ ω, 0 ≤ V ω) (i₁ : Integrable D₁ P)
    (i₂ : Integrable D₂ P) (h1 : ∫ ω, D₁ ω ∂P ≤ a) (h2 : ∫ ω, |D₂ ω| ∂P ≤ b)
    (h3 : ∫⁻ ω, ENNReal.ofReal (V ω) ∂P ≤ ENNReal.ofReal s)
    (hs : 0 ≤ s) (h : ∀ ω, T ω ≤ C * D₁ ω + (|D₂ ω| + (δ + K * V ω))) :
    ∫⁻ ω, ENNReal.ofReal (T ω) ∂P ≤ ENNReal.ofReal (C * a + (b + (δ + K * s))) := by
  have ha : 0 ≤ a := (integral_nonneg hD₁).trans h1
  have hb : 0 ≤ b := (integral_nonneg fun ω ↦ abs_nonneg (D₂ ω)).trans h2
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (C * D₁ ω) +
         (ENNReal.ofReal |D₂ ω| + (ENNReal.ofReal δ + ENNReal.ofReal K * ENNReal.ofReal (V ω))))
         ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have := hD₁ ω
        have := hV ω
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add hδ (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h ω)
    _ = ENNReal.ofReal (∫ ω, C * D₁ ω ∂P) + (ENNReal.ofReal (∫ ω, |D₂ ω| ∂P) + (ENNReal.ofReal δ +
          ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (V ω) ∂P)) := by
        rw [lintegral_add_left' (i₁.const_mul C).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
          lintegral_add_left' i₂.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal,
            lintegral_add_left measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one,
          ofReal_integral_eq_lintegral_ofReal (i₁.const_mul C)
            (.of_forall fun ω ↦ mul_nonneg hC (hD₁ ω)),
          ofReal_integral_eq_lintegral_ofReal i₂.abs (.of_forall fun ω ↦ abs_nonneg _)]
    _ ≤ ENNReal.ofReal (C * a) +
      (ENNReal.ofReal b + (ENNReal.ofReal δ + ENNReal.ofReal K * ENNReal.ofReal s)) := by
        rw [integral_const_mul]
        exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hC))
          (add_le_add (ENNReal.ofReal_le_ofReal h2) (add_le_add le_rfl (mul_le_mul' le_rfl h3)))
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add hδ (by positivity),
          ← ENNReal.ofReal_add hb (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The Brownian mean of the test function of the matrices. -/
private theorem brownian_mean_sub_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hd : 2 ≤ d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {ξ : Vec d} {H K m : ℝ}
    (hH : 0 ≤ H)
    (hK : 0 ≤ K) {F : ℝ → ℝ} (hF : Continuous F) {B : ℝ} (hB : ∀ y, 0 ≤ y → |F y| ≤ B)
    {g : Mat d → ℝ}
    (hg : ∀ A : Mat d, |g A - F (Real.exp (-H) * vecNorm (matVecMul A ξ) ^ 2)| ≤
      K * MatrixChaos.frobNorm A ^ 2)
    (ig : Integrable (fun ω₀ ↦ g (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀)) P₀)
    (hm : ∫ ω, F (Real.exp (-H) * vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ H.toNNReal ω) ξ) ^
      2) ∂P₀ = m) :
    |∫ ω₀, g (MatrixChaos.brownianSL hG₀ H.toNNReal ω₀) ∂P₀ - m| ≤ K * (d * Real.exp H) := by
  obtain ⟨i1, h1⟩ := MatrixChaos.integral_frobNorm_rpow_brownianSL_le hd hG₀
    (le_refl (2 : ℝ)) H.toNNReal
  simp only [Real.rpow_two] at i1 h1
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have i2 : Integrable (fun ω ↦
    F (Real.exp (-H) * vecNorm (matVecMul (MatrixChaos.brownianSL hG₀ H.toNNReal ω) ξ) ^ 2))
    P₀ := by
    refine Integrable.of_bound (C := B) ?_ (.of_forall fun ω ↦ hB _ (by positivity))
    exact ((hF.measurable.comp ((measurable_sq_column ξ).const_mul _)).comp_aemeasurable
      (MatrixChaos.brownianSL hG₀ H.toNNReal).aemeasurable).aestronglyMeasurable
  rw [← hm, ← integral_sub ig i2]
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono (ig.sub i2).abs (i1.const_mul K) fun ω ↦ hg _).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) hK
  rw [Real.coe_toNNReal _ hH]
  norm_num

/-- The arithmetic of the errors. -/
private theorem error_le {C₁ C₂ C₃ C₄ d' H S T q : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (h4 : 0 ≤ C₄) (hd : 0 ≤ d') (hH : 0 ≤ H)
    (hS : 0 ≤ S) (hq : 0 ≤ q) (hT : q + T ≤ S + q) (hT0 : 0 ≤ T) :
    C₁ * (C₂ * Real.exp (C₂ * H) * (q + T)) +
      (C₃ * (C₁ * Real.exp (66 * H)) * Real.exp (C₃ * H) * S +
      (C₁ * Real.exp (-(5 * H)) * (d' * Real.exp H) + C₁ * Real.exp (-(5 * H)) *
        (C₄ * Real.exp (2 * H)))) ≤
      (C₁ * C₂ + C₃ * C₁ + C₂ + C₃ + C₁ * d' + C₁ * C₄ + 66) *
        Real.exp ((C₁ * C₂ + C₃ * C₁ + C₂ + C₃ + C₁ * d' + C₁ * C₄ + 66) * H) * (S + q) +
      (C₁ * C₂ + C₃ * C₁ + C₂ + C₃ + C₁ * d' + C₁ * C₄ + 66) * Real.exp (-(2 * H)) := by
  set K := C₁ * C₂ + C₃ * C₁ + C₂ + C₃ + C₁ * d' + C₁ * C₄ + 66 with hK
  have p1 : 0 ≤ C₁ * C₂ := by positivity
  have p2 : 0 ≤ C₃ * C₁ := by positivity
  have p3 : 0 ≤ C₁ * d' := by positivity
  have p4 : 0 ≤ C₁ * C₄ := by positivity
  have e1 : Real.exp (C₂ * H) ≤ Real.exp (K * H) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hH)
  have e2 : Real.exp (66 * H) * Real.exp (C₃ * H) ≤ Real.exp (K * H) := by
    rw [← Real.exp_add, ← add_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hH)
  have e3 : Real.exp (-(5 * H)) * Real.exp H ≤ Real.exp (-(2 * H)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (-(5 * H)) * Real.exp (2 * H) ≤ Real.exp (-(2 * H)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hSq : 0 ≤ S + q := by positivity
  have k1 : C₁ * C₂ * (Real.exp (C₂ * H) * (q + T)) ≤ C₁ * C₂ * (Real.exp (K * H) * (S + q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul e1 hT (by positivity) (Real.exp_pos _).le) p1
  have k2 : C₃ * C₁ * (Real.exp (66 * H) * Real.exp (C₃ * H) * S) ≤ C₃ * C₁ *
    (Real.exp (K * H) * (S + q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul e2 (by linarith) hS (Real.exp_pos _).le) p2
  have k3 := mul_le_mul_of_nonneg_left e3 p3
  have k4 := mul_le_mul_of_nonneg_left e4 p4
  have k5 : (C₁ * C₂ + C₃ * C₁) * (Real.exp (K * H) * (S + q)) ≤ K * (Real.exp (K * H) * (S + q)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k6 : (C₁ * d' + C₁ * C₄) * Real.exp (-(2 * H)) ≤ K * Real.exp (-(2 * H)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

/-- **Smooth tests of the density of a direction**, with an explicit error. -/
theorem exists_smooth_test (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) :
    ∃ (j : ℕ) (C R γ₀ : ℝ), 0 < C ∧ 0 < R ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ N : ℕ, 2 + j * blockLength κ γ ≤ (N : ℤ) →
        let h : ℝ := blockLength κ γ
        let H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3
        let c : ℝ := 2 / ((d : ℝ) + 2)
        0 < H → 1 ≤ Real.sqrt (2 * c * H) → R * Real.sqrt (2 * c * H) ≤ c * H →
          ∀ ξ : {ξ : Vec d // vecNorm ξ = 1},
        ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            logTest f (c * H) (Real.sqrt (2 * c * H))
              (Height.cellDensity (some ξ) (Height.cellTensor μ (-(N : ℤ)) y ω))) -
              ∫ x, f x ∂gaussianReal 0 1| ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.exp (C * H) *
            (((1 + H) / h + (γ * h) ^ (1 / 2 : ℝ) + (3 : ℝ) ^ (-(d * h) / 2)) + γ ^ (1 / 8 : ℝ)) +
            C * Real.exp (-(2 * H))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ω₀, m₀, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd (σS2 := 1 / 2)
    (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₀, R₀, hC₀, hR₀, T₀⟩ := exists_logTest_bounds hf hfc
  obtain ⟨C₁, R₁, hC₁, hR₁, T₁⟩ := exists_matrix_test (d := d) (by omega) hf hfc
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := energy_gradient d hd cstar hcstar κ hκ
  obtain ⟨J₁, H3⟩ := single_cell_averages d hd cstar hcstar κ hκ
  obtain ⟨C₃, γ₃, hC₃, hγ₃, H3⟩ := H3 (max J₁ 1) (2 * max J₁ 1 + 2)
    (2 * max J₁ 1 + 2 + max J₁ 1 + 1) (le_max_left _ _) (le_max_right _ _)
    le_rfl rfl
  obtain ⟨C₄, γ₄, hC₄, hγ₄, H4⟩ := exists_inviscid_frob_sq d hd cstar hcstar κ hκ
  obtain ⟨γ₅, hγ₅, -, H5⟩ := Height.exists_threshold hκ.1 1 1 one_pos
  set C₅ := max C₀ C₁
  have hC₅ : 0 < C₅ := hC₀.trans_le (le_max_left _ _)
  refine ⟨2 * max J₁ 1 + 2 + max J₁ 1 + 1, C₅ * C₂ + C₃ * C₅ + C₂ + C₃ + C₅ * d + C₅ * C₄ + 66,
    max R₀ R₁, min γ₂ (min γ₃ (min γ₄ γ₅)),
    by positivity, by positivity, by positivity, fun γ hγ hle M hM hrot μ hμ N hN ↦ ?_⟩
  intro h H c hH hσ hR ξ
  simp only [le_min_iff] at hle
  obtain ⟨l2, l3, l4, l5⟩ := hle
  have hh : 1 ≤ h := (H5 γ hγ l5).1
  have hhZ : 1 ≤ blockLength κ γ := by exact_mod_cast (H5 γ hγ l5).1
  have hN2 : 2 ≤ N := by
    have : 0 ≤ ((2 * max J₁ 1 + 2 + max J₁ 1 + 1 : ℕ) : ℤ) * blockLength κ γ := by positivity
    omega
  have hc : 0 < c := by positivity
  have hc2 : 2 * c ≤ 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    simp only [c]
    rw [← mul_div_assoc, div_le_one (by positivity)]
    linarith
  set σ := Real.sqrt (2 * c * H)
  obtain ⟨t1, -, t3, t4⟩ :=
    T₀ (c * H) σ hσ ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hR)
  obtain ⟨g, g1, g2, g3⟩ :=
    T₁ H (c * H) σ hH.le hσ ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hR)
    (by have := mul_le_mul_of_nonneg_right hc2 hH.le; linarith) ξ.1 ξ.2
  have gt : testNorm g ≠ ∞ := (g2.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨a1, a2⟩ := H2 γ hγ l2 M hM hrot μ hμ N hN2 ξ.1 ξ.2
  obtain ⟨b1, b2, b3⟩ := H3 γ hγ l3 M hM hrot N hN hG₀ g g1 gt
  have hg3 (A : Mat d)
    : |g A - logTest f (c * H) σ (Real.exp (-H) * vecNorm (matVecMul A ξ.1) ^ 2)| ≤
      C₅ * Real.exp (-(5 * H)) * MatrixChaos.frobNorm A ^ 2 :=
    (g3 A).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le) (sq_nonneg _))
  have b4 := brownian_mean_sub_le hd hG₀ hH.le (by positivity) t1.continuous t4 hg3 b1
    (integral_logTest_brownianSL hd hG₀ ξ.2 hH hf.continuous)
  have hfin := finite_cellIndex d (-(N : ℤ)) (-2)
  have := hfin.fintype
  have key := lintegral_chain_le (P := M.P.toMeasure) (C := C₅)
    (K := C₅ * Real.exp (-(5 * H))) hC₅.le (by positivity) (abs_nonneg _)
    (fun ω ↦ by rw [crvar2_cellAvg_eq]; positivity) (fun ω ↦ by rw [crvar2_cellAvg_eq]; positivity)
      a1 b2 a2 b3
    (H4 γ hγ l4 M hM hrot N hN2) (by positivity) fun ω ↦ chain_le hfin
      (F := logTest f (c * H) σ)
        (y := fun y ↦ Height.cellDensity (some ξ) (Height.cellTensor μ (-(N : ℤ)) y ω))
        (m := ∫ x, f x ∂gaussianReal 0 1)
      (fun a b ↦ (t3 a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
        fun y ↦ hg3 _
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn : (testNorm g).toReal ≤ C₅ * Real.exp (66 * H) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) g2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hS : 0 ≤ (1 + H) / h + (γ * h) ^ (1 / 2 : ℝ) + (3 : ℝ) ^ (-(d * h) / 2) := by positivity
  refine le_trans ?_ (error_le hC₅.le hC₂.le hC₃.le hC₄.le (Nat.cast_nonneg d) hH.le hS (by
    positivity : 0 ≤ γ ^ (1 / 8 : ℝ)) (T := H / h) ?_
    (by positivity))
  · refine add_le_add le_rfl (add_le_add ?_ (add_le_add b4 le_rfl))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC₃.le) (Real.exp_pos _).le) hS
  · have h1 : H / h ≤ (1 + H) / h := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : 0 ≤ (γ * h) ^ (1 / 2 : ℝ) := by positivity
    have h3 : 0 ≤ (3 : ℝ) ^ (-(d * h) / 2) := by positivity
    linarith

end ScalarMultifractal.Typical.Fluctuations
