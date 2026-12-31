module

public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.BallMoments.Directional
import MatrixChaos.Comparisons.BallMoments.Scaling
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Frozen.tendsto_energyM_energyLimit
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.Matrix

/-! Proof of `MatrixChaos.energyLimit_ball_moment_bounds`: Theorem 5.4(iv), (e.cmp.ball): two-sided bounds
`c₁ ℓ^{2d - a_E}` and `C₁ ℓ^{2d - a_E}` for the second moments of `𝓜_∞(B_ℓ)` when `a_E < d`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ENNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ}

private theorem trace_sq_eq_sum_squares {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [pow_two, Matrix.trace, diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show A j i = A i j by simpa only [star_trivial] using hA.apply i j]

private theorem directional_sq_le_trace_sq (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) :
    (e ⬝ᵥ (A *ᵥ e)) ^ 2 ≤ (A ^ 2).trace := by
  have he' : ∑ i, e i ^ 2 = 1 := by simpa only [dotProduct, pow_two] using he
  calc
    _ ≤ (∑ i, e i ^ 2) * ∑ i, (A *ᵥ e) i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ∑ i, (A *ᵥ e) i ^ 2 := by rw [he', one_mul]
    _ ≤ ∑ i, ∑ j, A i j ^ 2 := Finset.sum_le_sum fun i _ => by
      simpa only [mulVec, dotProduct, he', mul_one] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) e)
    _ = _ := (trace_sq_eq_sum_squares hA).symm

private theorem trace_sq_le_diagonal_squares {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : (A ^ 2).trace ≤ (d : ℝ) * ∑ i, A i i ^ 2 := by
  have hentry (i j) : A i j ^ 2 ≤ A i i * A j j := by
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
    simpa only [star_eq_conjTranspose, mul_apply, conjTranspose_apply, star_trivial, ← pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => B k i) (fun k => B k j)
  calc
    _ = ∑ i, ∑ j, A i j ^ 2 := trace_sq_eq_sum_squares hA.isHermitian
    _ ≤ ∑ i, ∑ j, A i i * A j j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i, A i i) ^ 2 := by rw [pow_two, Finset.sum_mul_sum]
    _ ≤ _ := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => A i i))

/-- Theorem 5.4(iv), (e.cmp.ball): in the setting of Theorem 4.5 with (K2) (and `κ₀ = 1`), if
`a_E < d` there are `0 < c₁ ≤ C₁ < ∞`, depending only on `(d, 𝖢, β, k₀)`, such that for every
`e ∈ S^{d-1}` and `ℓ ∈ (0, 1/2)`, with `B_ℓ := B(0, ℓ)`,
`c₁ ℓ^{2d - a_E} ≤ E[(e · 𝓜_∞(B_ℓ) e)²] ≤ E[tr(𝓜_∞(B_ℓ)²)] ≤ C₁ ℓ^{2d - a_E}`. -/
theorem energyLimit_ball_moment_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (haE : energyExponent d σS2 β < d) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 / 2 →
        Integrable (fun ω =>
          (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2) P ∧
        Integrable (fun ω =>
          (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) P ∧
        c₁ * ℓ ^ (2 * d - energyExponent d σS2 β) ≤
          ∫ ω, (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2 ∂P ∧
        ∫ ω, (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2 ∂P ≤
          ∫ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace ∂P ∧
        ∫ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace ∂P ≤
          C₁ * ℓ ^ (2 * d - energyExponent d σS2 β) := by
  let a := energyExponent d σS2 β
  have ha2 : a < 2 * d := haE.trans_le (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨c, hc, h⟩ := Comparisons.energyLimit_directional_moment_bounds hd hS hΩ hβ k₀ ha2
  obtain ⟨I, hI, hscale⟩ := Comparisons.exists_ball_pair_power_scaling (by omega) haE
  let C := max (c * I) ((d : ℝ) ^ 2 * I)
  refine ⟨c * I, C, mul_pos hc hI, le_max_left _ _, ?_⟩
  intro φ hk Ω mΩ P hP X hX ν dens hν e he ℓ hℓ hℓ'
  let B := ball (0 : EuclideanSpace ℝ (Fin d)) ℓ
  let ρ := (volume.restrict B).prod (volume.restrict B)
  let A := fun ω => symRadonApply (ν ω) (dens ω) B
  let R := ℓ ^ (2 * (d : ℝ) - a)
  have hR : 0 < R := Real.rpow_pos_of_pos hℓ _
  have hsep : ∀ᵐ p ∂ρ, ‖p.1 - p.2‖ < 1 := Comparisons.ae_ball_pair_norm_sub_lt_one hℓ'
  have hspatial : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a)) ∂ρ = ENNReal.ofReal (I * R) :=
    hscale ℓ hℓ
  have hcut : ∫⁻ p in {p | ‖p.1 - p.2‖ < 1}, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a))
      ∂ρ = ENNReal.ofReal (I * R) := by
    let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {p | ‖p.1 - p.2‖ < 1}
    change (∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a)) ∂ρ.restrict S) = _
    rw [Measure.restrict_eq_self_of_ae_mem (s := S) hsep]
    exact hspatial
  have hmin : ∫⁻ p, ENNReal.ofReal ((min ‖p.1 - p.2‖ 1) ^ (-a)) ∂ρ =
      ENNReal.ofReal (I * R) :=
    (lintegral_congr_ae (hsep.mono fun _ hp => by rw [min_eq_left hp.le])).trans hspatial
  have hdir (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) :
      Integrable (fun ω => (v ⬝ᵥ (A ω *ᵥ v)) ^ 2) P ∧
        c * I * R ≤ ∫ ω, (v ⬝ᵥ (A ω *ᵥ v)) ^ 2 ∂P ∧
        ∫ ω, (v ⬝ᵥ (A ω *ᵥ v)) ^ 2 ∂P ≤ I * R := by
    obtain ⟨hint, hlo, hhi⟩ := h φ hk P X hX ν dens hν B measurableSet_ball isBounded_ball v hv
    dsimp only at hint hlo hhi
    rw [hcut, ← ENNReal.ofReal_mul hc.le, ← mul_assoc] at hlo
    rw [hmin] at hhi
    have hs : Integrable (fun ω => (v ⬝ᵥ (A ω *ᵥ v)) ^ 2) P :=
      (lintegral_ofReal_ne_top_iff_integrable
        (hint.aemeasurable.pow_const 2).aestronglyMeasurable
        (.of_forall fun _ => sq_nonneg _)).mp (hhi.trans_lt ENNReal.ofReal_lt_top).ne
    have hreal := ofReal_integral_eq_lintegral_ofReal hs (.of_forall fun _ => sq_nonneg _)
    rw [← hreal] at hlo hhi
    exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).1 hlo,
      (ENNReal.ofReal_le_ofReal_iff (mul_pos hI hR).le).1 hhi⟩
  have hdiag (i : Fin d) : Integrable (fun ω => A ω i i ^ 2) P ∧
      ∫ ω, A ω i i ^ 2 ∂P ≤ I * R := by
    have hunit : (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
    have hm := hdir (Pi.single i 1) hunit
    simp only [single_one_dotProduct, mulVec_single_one, col_apply] at hm
    exact ⟨hm.1, hm.2.2⟩
  have hpos (ω : Ω) : (A ω).PosSemidef := by
    let _ := (hν.1 ω).locallyFinite
    exact (hν.1 ω).posSemidef_symRadonApply measurableSet_ball measure_ball_lt_top.ne
  obtain ⟨q, -, hq⟩ := tendsto_energyM_energyLimit hd hS hΩ hk hX hβ ha2
  have hLp := (hq B measurableSet_ball isBounded_ball ν dens hν).1
  have hAm : AEMeasurable A P :=
    show AEMeasurable (fun ω => Matrix.of.symm (A ω)) P from
      .of_eval fun i => .of_eval fun j => (hLp i j).aestronglyMeasurable.aemeasurable
  have hme : AEStronglyMeasurable (fun ω => ((A ω) ^ 2).trace) P := by
    have hcA : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => (M ^ 2).trace) := by
      simpa only [pow_two, id_eq] using (continuous_id.matrix_mul continuous_id).matrix_trace
    exact (hcA.measurable.comp_aemeasurable hAm).aestronglyMeasurable
  have hdom : Integrable (fun ω => (d : ℝ) * ∑ i, A ω i i ^ 2) P :=
    (integrable_finsetSum _ fun i _ => (hdiag i).1).const_mul _
  have htrace (ω : Ω) : 0 ≤ ((A ω) ^ 2).trace := by
    rw [trace_sq_eq_sum_squares (hpos ω).isHermitian]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr : Integrable (fun ω => ((A ω) ^ 2).trace) P :=
    hdom.mono' hme (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (htrace ω)]
      exact trace_sq_le_diagonal_squares (hpos ω))
  obtain ⟨heint, helo, -⟩ := hdir e he
  refine ⟨heint, htr, helo, integral_mono heint htr
    (fun ω => directional_sq_le_trace_sq (A ω) (hpos ω).isHermitian e he), ?_⟩
  calc
    _ ≤ ∫ ω, (d : ℝ) * ∑ i, A ω i i ^ 2 ∂P :=
      integral_mono htr hdom fun ω => trace_sq_le_diagonal_squares (hpos ω)
    _ = (d : ℝ) * ∑ i, ∫ ω, A ω i i ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hdiag i).1]
    _ ≤ (d : ℝ) * ∑ _i : Fin d, I * R :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hdiag i).2) (Nat.cast_nonneg d)
    _ = (d : ℝ) ^ 2 * I * R := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ C * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le

end MatrixChaos.Provider
