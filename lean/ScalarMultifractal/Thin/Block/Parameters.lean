module

public import AnomalousScaling.Frozen.Defs.blockLength
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.Thin.Block.Form
import IntermittentField.Exponents.Conventions.Real
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Box
import ScalarMultifractal.SigmaOne.Law.Bands

/-! # The choice of the parameters (Section 9.2, (Q2))

Source: `sections/09-thin.tex:71`. For large `L` the two bands of (e.th.band) have probability at least
`100·3^d β`, `β = e^{-(J(x₀)+v₀/2)L}`, for every unit slope family: in the vector case for
`J = J` and `x_± > -1`, in the scalar case for `J = J_e`. These are the hypotheses of Lemma 9.6. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter
open AnomalousScaling IntermittentField ScalarMultifractal.SigmaOne.Law
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- `tr(S Sᵗ Y)` in terms of the density matrix `∑_a S_a S_aᵗ`. -/
private theorem quadForm_eq_trace (S : ι → Vec d) (Y : Mat d) :
    quadForm S Y = Matrix.trace ((∑ a, Matrix.vecMulVec (S a) (S a)) * Y) := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (trace_vecMulVec_mul_eq (S a) Y).symm

private theorem density_posSemidef (S : ι → Vec d) :
    (∑ a, Matrix.vecMulVec (S a) (S a)).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ ↦ by
    simpa using Matrix.posSemidef_vecMulVec_self_star (S a)

private theorem density_trace (S : ι → Vec d) :
    Matrix.trace (∑ a, Matrix.vecMulVec (S a) (S a)) = slopeSq S := by
  rw [Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Matrix.trace_vecMulVec (S a) (S a)

private theorem gramRate_posSemidef (t : ℝ≥0) (A : Mat d) : (gramRate t A).PosSemidef := by
  have h : (A.transpose * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact h.smul (Real.exp_pos _).le

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Mat d}

/-- The choice of `L` from the lower bounds of the band probabilities. -/
private theorem eventually_band_of_rate
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {J₀ θ v₀ : ℝ} (hθ : 0 < θ)
    (hv : 0 < v₀) (C₀ : ℝ) {σ₁ σ₂ : ℝ}
    (h : ∀ σ, σ = σ₁ ∨ σ = σ₂ → ∃ B : ℝ → ℝ, ∀ᶠ L : ℝ in atTop, ∀ S : ι → Vec d, slopeSq S = 1 →
      ENNReal.ofReal (Real.exp (-((J₀ + v₀ / 8) * L))) ≤
        P₀ ({ω | Real.exp ((σ - θ / 2) * L) <
              quadForm S (gramRate L.toNNReal (MatrixChaos.brownianSL hG₀ L.toNNReal ω)) ∧
            quadForm S (gramRate L.toNNReal (MatrixChaos.brownianSL hG₀ L.toNNReal ω)) <
              Real.exp ((σ + θ / 2) * L)} ∩
          {ω | Matrix.trace (gramRate L.toNNReal (MatrixChaos.brownianSL hG₀ L.toNNReal ω)) ≤ B L})) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = σ₁ ∨ σ = σ₂ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((J₀ + v₀ / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B} := by
  obtain ⟨B₁, h₁⟩ := h σ₁ (Or.inl rfl)
  obtain ⟨B₂, h₂⟩ := h σ₂ (Or.inr rfl)
  have hlim {a : ℝ} (ha : 0 < a) (c : ℝ) : ∀ᶠ L : ℝ in atTop, c ≤ a * L :=
    (tendsto_id.const_mul_atTop ha).eventually_ge_atTop c
  filter_upwards [h₁, h₂, eventually_gt_atTop 0, hlim hθ C₀,
    hlim (show 0 < 3 * v₀ / 8 by positivity) (Real.log (100 * 3 ^ d))] with L h₁ h₂ hL hC h₃
  refine ⟨hL, hC, max 1 (max (B₁ L) (B₂ L)), lt_max_of_lt_left one_pos, fun S hS σ hσ ↦ ?_⟩
  have hexp : 100 * 3 ^ d * Real.exp (-((J₀ + v₀ / 2) * L)) ≤ Real.exp (-((J₀ + v₀ / 8) * L)) := by
    have h₄ := (Real.log_le_iff_le_exp (by positivity)).1 h₃
    refine (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  have hY (ω : Ω₀) : Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
      MatrixChaos.brownianSL hG₀ L.toNNReal ω) =
      gramRate L.toNNReal (MatrixChaos.brownianSL hG₀ L.toNNReal ω) := by
    rw [gramRate, Real.coe_toNNReal L hL.le]
  have hfrob (ω : Ω₀) := MatrixChaos.frobNorm_le_trace
    (gramRate_posSemidef L.toNNReal (MatrixChaos.brownianSL hG₀ L.toNNReal ω))
  simp only [hY]
  refine (ENNReal.ofReal_le_ofReal hexp).trans ?_
  rcases hσ with rfl | rfl
  · exact (h₁ S hS).trans (measure_mono fun ω hω ↦ ⟨hω.1.1.le, hω.1.2.le,
      ((hfrob ω).trans hω.2).trans ((le_max_left _ _).trans (le_max_right _ _))⟩)
  · exact (h₂ S hS).trans (measure_mono fun ω hω ↦ ⟨hω.1.1.le, hω.1.2.le,
      ((hfrob ω).trans hω.2).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)

/-- **(Q2) in the vector case.** For all large `L` the hypotheses of Lemma 9.6 on the bands hold with
`β = e^{-(J(x₀)+v₀/2)L}` for the exponents `x_± = x₀ ± 4θ`, and `θL ≥ C₀`. -/
theorem eventually_band_vector [NeZero d] (hd : 2 ≤ d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {x₀ θ v₀ : ℝ} (hθ : 0 < θ) (hv : 0 < v₀)
    (hx₀ : -1 ≤ x₀) (hm : -1 ≤ x₀ - 4 * θ) (hp : -1 ≤ x₀ + 4 * θ)
    (hJm : sigmaOneRate hd (x₀ - 4 * θ) hm < sigmaOneRate hd x₀ hx₀ + v₀ / 8)
    (hJp : sigmaOneRate hd (x₀ + 4 * θ) hp < sigmaOneRate hd x₀ hx₀ + v₀ / 8) (C₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((sigmaOneRate hd x₀ hx₀ + v₀ / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B} := by
  refine eventually_band_of_rate hG₀ hθ hv C₀ fun σ hσ ↦ ⟨fun L ↦ Real.exp ((σ + θ) * L), ?_⟩
  have hσ' : ∃ h : -1 ≤ σ, sigmaOneRate hd σ h < sigmaOneRate hd x₀ hx₀ + v₀ / 8 := by
    rcases hσ with rfl | rfl
    exacts [⟨hm, hJm⟩, ⟨hp, hJp⟩]
  obtain ⟨hσ₁, hσ₂⟩ := hσ'
  filter_upwards [eventually_le_measure_band hd hG₀ hσ₁ hθ hσ₂] with L hL S hS
  simp only [quadForm_eq_trace]
  exact hL _ (density_posSemidef S) ((density_trace S).trans hS)

/-- **(Q2) in the scalar case.** The same for one slope, with the rate `J_e(x) = (d+2)/8 (x + 2/(d+2))²`. -/
theorem eventually_band_scalar (hd : 2 ≤ d)
    (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {x₀ θ v₀ J₀ : ℝ} (hθ : 0 < θ) (hv : 0 < v₀)
    (hJm : ((d : ℝ) + 2) / 8 * (x₀ - 4 * θ - -(2 / ((d : ℝ) + 2))) ^ 2 < J₀ + v₀ / 8)
    (hJp : ((d : ℝ) + 2) / 8 * (x₀ + 4 * θ - -(2 / ((d : ℝ) + 2))) ^ 2 < J₀ + v₀ / 8) (C₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : Unit → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((J₀ + v₀ / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B} := by
  refine eventually_band_of_rate hG₀ hθ hv C₀ fun σ hσ ↦ ?_
  have hσ' : ((d : ℝ) + 2) / 8 * (σ - -(2 / ((d : ℝ) + 2))) ^ 2 < J₀ + v₀ / 8 := by
    rcases hσ with rfl | rfl
    exacts [hJm, hJp]
  obtain ⟨B, hB⟩ := exists_eventually_le_measure_band_vecMulVec hd hG₀ hθ hσ'
  refine ⟨B, ?_⟩
  filter_upwards [hB] with L hL S hS
  have hS1 : vecNorm (S ()) = 1 := by
    have h : vecNormSq (S ()) = 1 := by simpa [slopeSq] using hS
    rw [← vecNorm_sq_eq_vecNormSq] at h
    exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero).1 h
  simp only [quadForm_eq_trace, Finset.univ_unique, Finset.sum_singleton]
  exact hL (S ()) hS1

/-- The condition `ϱ ≤ 1/h` of the source, with the length `h` of the blocks, gives the condition on
the molecular ratio in Lemma 9.6 for small `γ`. -/
theorem exists_le_of_le_one_div_blockLength {κ η : ℝ} (hκ : 2 / 3 < κ) (hη : 0 < η) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ ϱ : ℝ, ϱ ≤ 1 / (blockLength κ γ : ℝ) → ϱ ≤ η := by
  obtain ⟨γ₀, hγ₀, -, h⟩ := exconv_blockLength_threshold hκ (1 / η) one_pos
  exact ⟨γ₀, hγ₀, fun γ hγ hγγ ϱ hϱ ↦
    hϱ.trans ((one_div_le_one_div_of_le (by positivity) (h γ hγ hγγ).1).trans_eq (one_div_one_div η))⟩

end ScalarMultifractal.Thin.Block
