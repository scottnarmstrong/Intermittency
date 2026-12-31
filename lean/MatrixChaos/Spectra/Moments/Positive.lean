module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.closedCube
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Moments.Limit
import MatrixChaos.Spectra.Moments.Recursion
import MatrixChaos.Spectra.Moments.Uniform
import MatrixChaos.Spectra.Version.SmoothCont
import MatrixChaos.Kernel.K2

/-! The moments of the trace mass of a cube at positive orders below `2d/v`: the first part of
Lemma 12.6(ii) (`12-spectra.tex:107`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- Exponential rates at an integer depth within one of `log (1/r)` are powers of `r`. -/
theorem exp_mul_le_rpow (c : ℝ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : |(n : ℝ) + Real.log r| ≤ 1) :
    Real.exp (c * n) ≤ Real.exp |c| * r ^ (-c) := by
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := (le_abs_self (c * ((n : ℝ) + Real.log r))).trans_eq (abs_mul _ _)
  have h' := mul_le_mul_of_nonneg_left hn (abs_nonneg c)
  linarith

/-- An open cube of twice the side contains the closed cube. -/
private theorem closedCube_subset_openCube (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ closedCube a r hr ⊆ U ∧
      U ⊆ closedCube (a - WithLp.toLp 2 fun _ => r / 2) (2 * r) (mul_pos two_pos hr) := by
  refine ⟨WithLp.ofLp ⁻¹' Metric.ball (fun i : Fin d => a i + r / 2) r,
    Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)), ?_, ?_⟩
  · exact preimage_mono (Metric.closedBall_subset_ball (by linarith))
  · have h : (fun i : Fin d => (a - WithLp.toLp 2 fun _ => r / 2 : EuclideanSpace ℝ (Fin d)) i + 2 * r / 2) =
        fun i => a i + r / 2 := by
      funext i
      simp only [PiLp.sub_apply]
      ring
    rw [closedCube, h, mul_div_cancel_left₀ r two_ne_zero]
    exact preimage_mono Metric.ball_subset_closedBall

/-- The unnormalized moments of the trace mass of a small cube at a positive order. -/
theorem lintegral_energyLimit_cube_rpow_le (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {q : ℝ} (hq : 0 < q)
    (hqv : q < 2 * d / energyExponent d σS2 β) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens → ∀ a r, ∀ hr : 0 < r, r ≤ 1 →
          ∫⁻ ω, ν ω (closedCube a r hr) ^ q ∂P ≤
            ENNReal.ofReal (C * r ^ (d * q - energyK (energyExponent d σS2 β) q)) := by
  obtain ⟨Cu, hCu, hu⟩ := exists_uniform_traceMass_moment hd hS hΩ hβ k₀ hq hqv
  obtain ⟨Cw, hCw, hw⟩ := lintegral_restartWeight_rpow_le (β := β) hd hS hΩ k₀ hq
    (by linarith [Real.sqrt_nonneg (d : ℝ)] : 1 ≤ 2 * Real.sqrt (d : ℝ) + 1)
  let N : ℝ≥0∞ := (2 ^ d : ℕ)
  let c := energyK (energyExponent d σS2 β) q - d * q
  let F := N ^ q * (N * Cu)
  have hF : F ≠ ⊤ := by finiteness
  refine ⟨Cw * Real.exp |c| * (F.toReal + 1), by positivity, ?_⟩
  intro φ hφ Ω _ P _ X hX ν dens hν a r hr hr1
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨E, hE⟩ := exists_isSmoothContVersion hd hS.le hΩ hne hφ hX β
  have hL : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.le hr1)
  let n := ⌊-Real.log r⌋₊
  have hn1 : (n : ℝ) ≤ -Real.log r := Nat.floor_le hL
  have hn2 : -Real.log r < n + 1 := Nat.lt_floor_add_one _
  have hrn : r ≤ Real.exp (-(n : ℝ)) := by
    rw [← Real.log_le_iff_le_exp hr]
    linarith
  obtain ⟨U, hU, hQU, hUQ⟩ := closedCube_subset_openCube a hr
  let b := a - WithLp.toLp 2 fun _ : Fin d => r / 2
  let Q := closedCube b (2 * r) (mul_pos two_pos hr)
  have hQ : MeasurableSet Q := measurableSet_tiltCube _ _
  have hQb : Bornology.IsBounded Q := isBounded_tiltCube _ _
  obtain ⟨ER, hER⟩ := exists_isSmoothContVersion hd hS.le hΩ hne hφ
    (Separable.isSepNoise_restart hX (n : ℝ≥0) (hφ.satisfiesK1 hd).1) β
  let lam := 2 * Real.sqrt d + 1
  have hball : Q ⊆ Metric.ball b (lam * Real.exp (-(n : ℝ))) := by
    refine tiltCube_subset_ball _ _ ?_
    have h := mul_le_mul_of_nonneg_left hrn (Real.sqrt_nonneg (d : ℝ))
    have h' := Real.exp_pos (-(n : ℝ))
    simp only [lam]
    linarith
  have hstep (m : ℕ) : ∫⁻ ω, traceMass σS2 σΩ2 β E (n + m : ℕ) ω U ^ q ∂P ≤
      ENNReal.ofReal (Cw * Real.exp (c * n)) * F := by
    have h := lintegral_past_mul_prod_traceMass (hX := hX) (ι := Unit) hd hS hΩ hφ n hER.1.2.2 m
      (Q := fun _ => Q) (fun _ => hQ) (fun _ => hQb) (fun i j hij => (hij rfl).elim)
      ((measurable_restartWeight (Kernel.k2_apply_zero hφ) hE (by positivity : 0 < lam) n b).pow_const
        q) (fun _ => q)
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    calc
      _ ≤ ∫⁻ ω, restartWeight σS2 σΩ2 β E lam n b ω ^ q *
          traceMass σS2 σΩ2 β ER m ω (dilate (n : ℝ≥0) Q) ^ q ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [traceMass_restart_le (hφ.satisfiesK1 hd) (Kernel.k2_apply_zero hφ) n
          hE.1.2.2 hER.1.2.2 m hQ hball] with ω hω
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, Nat.cast_add]
        exact ENNReal.rpow_le_rpow ((measure_mono hUQ).trans hω) hq.le
      _ = _ := h
      _ ≤ _ := by
        refine mul_le_mul' (hw φ hφ P X hX E hE n b) ?_
        simp only [Q, dilate_closedCube]
        refine lintegral_traceMass_cube_le hER.1.2.2 m hq (fun z => hu φ hφ P _ _ ER hER m z) _ _ ?_
        have h := mul_le_mul_of_nonneg_left hrn (Real.exp_nonneg (n : ℝ))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
        simp only [NNReal.coe_natCast]
        linarith
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ q := fun x y h => ENNReal.rpow_le_rpow h hq.le
  calc
    _ ≤ ∫⁻ ω, liminf (fun m : ℕ => traceMass σS2 σΩ2 β E (n + m : ℕ) ω U ^ q) atTop ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_energyLimit_le_liminf_traceMass hν hE] with ω hω
      have h := (measure_mono hQU).trans (hω U hU (hQb.subset hUQ))
      rw [← liminf_nat_add _ n] at h
      refine (ENNReal.rpow_le_rpow h hq.le).trans_eq ?_
      rw [hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt]
      simp only [Function.comp_def, add_comm n]
    _ ≤ liminf (fun m : ℕ => ∫⁻ ω, traceMass σS2 σΩ2 β E (n + m : ℕ) ω U ^ q ∂P) atTop :=
      lintegral_liminf_le fun m =>
        (measurable_traceMass_apply hE.1.2.2 _ hU.measurableSet).pow_const q
    _ ≤ ENNReal.ofReal (Cw * Real.exp (c * n)) * F :=
      (liminf_le_liminf (.of_forall hstep)).trans_eq (liminf_const _)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := exp_mul_le_rpow c hr (n := n) (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [show d * q - energyK (energyExponent d σS2 β) q = -c by simp only [c]; ring,
        ENNReal.toReal_ofReal F.toReal_nonneg]
      calc
        _ ≤ Cw * (Real.exp |c| * r ^ (-c)) * F.toReal := by gcongr
        _ ≤ Cw * (Real.exp |c| * r ^ (-c)) * (F.toReal + 1) := by
          have : 0 ≤ r ^ (-c) := Real.rpow_nonneg hr.le _
          gcongr
          linarith
        _ = _ := by ring

end MatrixChaos.Spectra
