module

public import IntermittentField.Inviscid.Measure.Assembly.Polar
public import IntermittentField.Inviscid.Measure.Assembly.Entry
public import IntermittentField.Inviscid.Measure.Assembly.Sign
public import IntermittentField.Inviscid.Measure.Riesz
import IntermittentField.Inviscid.Measure.Faces

/-!
# Assembly of the matrix measure along a sequence (Step 3 of Theorem 3.1(d))

For fixed `ω` and viscosities `ν k` with `R_{ν_k}² ≤ B`, converging interior integrals and no mass
lost at `∂D` (`hint`, `hbdry`), the polarized measures `q^{ν_k}_{e_a ± e_b}` have weak limits
`λ^±_{ab}` (`ivmeasA_exists_limit`). `Mg` has entries `(λ^+ - λ^-)/4` (indices sorted, so that `Mg` is
symmetric); it is carried by `D̄`, positive semidefinite on every Borel set, and its integrals against
continuous functions are the limits of those of `(ν/σ̄) JᵗJ`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `H^ν_{ab}(g) = (ν/σ̄_0(ν)) ∫_D g (JᵗJ)_{ab}` is symmetric in `(a, b)`. -/
theorem ivmeasB_polar_sort (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (a b : Fin d)
    {g : Vec d → ℝ} (hg : Continuous g) :
    (ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
        ∫ x in cube 0 0, g x * ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b =
      ((∫ x, g x ∂ivmeasB_q M ν ω (Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1)) -
        ∫ x, g x ∂ivmeasB_q M ν ω (Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1)) / 4 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ivmeasB_polar M ν ω a b hg
  · rw [min_eq_right h, max_eq_left h, ← ivmeasB_polar M ν ω b a hg]
    simp only [ivmeasB_entry, vecDot, mul_comm]

omit [NeZero d] in
private theorem ivmeasB_bdry_q {q τ : Measure (Vec d)} [IsFiniteMeasure q] [IsFiniteMeasure τ]
    (hq : q ≤ (4 : ℝ≥0∞) • τ) {φ : Vec d → ℝ} (hφ : Continuous φ) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    q.real Set.univ - ∫ x, φ x ∂q ≤ 4 * (τ.real Set.univ - ∫ x, φ x ∂τ) := by
  have hi (μ : Measure (Vec d)) [IsFiniteMeasure μ] : Integrable φ μ :=
    Integrable.of_bound hφ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2)
  have e (μ : Measure (Vec d)) [IsFiniteMeasure μ] : ∫ x, (1 - φ x) ∂μ = μ.real Set.univ - ∫ x, φ x ∂μ := by
    rw [integral_sub (integrable_const _) (hi μ), integral_const]; simp
  have hle : ∫ x, (1 - φ x) ∂q ≤ ∫ x, (1 - φ x) ∂((4 : ℝ≥0∞) • τ) :=
    integral_mono_measure hq (Filter.Eventually.of_forall fun x ↦ sub_nonneg.2 (h01 x).2)
      (((integrable_const (1 : ℝ)).sub (hi τ)).smul_measure (by norm_num))
  rw [integral_smul_measure, e, e] at hle
  simpa using hle

theorem ivmeasB_assemble (M : ABKModel d) (ν : ℕ → {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {B : ℝ}
    (hB : ∀ k, ivpre_R M (ν k) ω ^ 2 ≤ B)
    (hint : ∀ (a b : Fin d) (ε : ℝ), ε ^ 2 = 1 → ∀ χ, ivmeasA_IsTest χ →
      ∃ ℓ, Tendsto (fun k ↦ ∫ x, χ x ∂ivmeasB_q M (ν k) ω (Pi.single a 1 + ε • Pi.single b 1)) atTop (𝓝 ℓ))
    (hbdry : ∀ ε > 0, ∃ φ, ivmeasA_IsTest φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∀ᶠ k in atTop, (ivmeasA_trace M (ν k) ω).real Set.univ - ∫ x, φ x ∂ivmeasA_trace M (ν k) ω ≤ ε) :
    ∃ Mg : VectorMeasure (Vec d) (Mat d),
      (∀ E, MeasurableSet E → Mg E = Mg (E ∩ closedBall (0 : Vec d) (1 / 2))) ∧
      (∀ E, MeasurableSet E → (Mg E).PosSemidef) ∧
      ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d, Tendsto (fun k ↦
        (ν k).1 / sigmaBar { M with nu := (ν k).1, nu_pos := (ν k).2 } 0 * ∫ x in cube 0 0, g x *
          ((gradMatrix (ν k).2 0 ω x).transpose * gradMatrix (ν k).2 0 ω x) a b) atTop
        (𝓝 ((∫ᵛ x, g x ∂•Mg) a b)) := by
  classical
  set K : Set (Vec d) := closedBall 0 (1 / 2) with hK
  have hfin (a b : Fin d) {ε : ℝ} (hε : ε ^ 2 = 1) (k : ℕ) :
      IsFiniteMeasure (ivmeasB_q M (ν k) ω (Pi.single a 1 + ε • Pi.single b 1)) :=
    have := Measure.smul_finite (ivmeasA_trace M (ν k) ω) (c := 4) (by norm_num)
    isFiniteMeasure_of_le ((4 : ℝ≥0∞) • ivmeasA_trace M (ν k) ω) (ivmeasB_q_le M (ν k) ω a b hε)
  have hex : ∀ (a b : Fin d) (ε : ℝ), ε ^ 2 = 1 → ∃ lam : FiniteMeasure (Vec d),
      (lam : Measure (Vec d)) Kᶜ = 0 ∧ ∀ g : Vec d → ℝ, Continuous g →
        Tendsto (fun k ↦ ∫ x, g x ∂ivmeasB_q M (ν k) ω (Pi.single a 1 + ε • Pi.single b 1)) atTop
          (𝓝 (∫ x, g x ∂(lam : Measure (Vec d)))) := by
    intro a b ε hε
    have := hfin a b hε
    obtain ⟨lam, hl, hcar, hlim⟩ := ivmeasA_exists_limit (F := atTop)
      (μ := fun k ↦ ivmeasB_q M (ν k) ω (Pi.single a 1 + ε • Pi.single b 1))
      (fun k ↦ measure_mono_null (fun _ h ↦ h) (by
        have := ivmeasB_q_le M (ν k) ω a b hε Kᶜ
        rw [Measure.smul_apply, ivmeasA_trace_compl, smul_zero] at this
        exact nonpos_iff_eq_zero.1 this)) (C := 4 * d * max B 0)
      (Filter.Eventually.of_forall fun k ↦ by
        have h1 := ivmeasB_q_le M (ν k) ω a b hε Set.univ
        rw [Measure.smul_apply, smul_eq_mul] at h1
        have h2 := ivmeasA_trace_univ_le M (ν k) ω
        have h3 : (ivmeasB_q M (ν k) ω (Pi.single a 1 + ε • Pi.single b 1)).real Set.univ ≤
            4 * (ivmeasA_trace M (ν k) ω).real Set.univ := by
          rw [Measure.real, Measure.real, ← ENNReal.toReal_ofNat 4, ← ENNReal.toReal_mul]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) h1
        have h4 : (ivmeasA_trace M (ν k) ω).real Set.univ ≤ d * ivpre_R M (ν k) ω ^ 2 := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans
            (ENNReal.toReal_ofReal (by positivity)).le
        have h5 : (d : ℝ) * ivpre_R M (ν k) ω ^ 2 ≤ d * max B 0 :=
          mul_le_mul_of_nonneg_left ((hB k).trans (le_max_left _ _)) (Nat.cast_nonneg _)
        nlinarith)
      (hint a b ε hε) (fun ε hε0 ↦ by
        obtain ⟨φ, hφ, h01, hev⟩ := hbdry (ε / 4) (by positivity)
        refine ⟨φ, hφ, h01, hev.mono fun k hk ↦ ?_⟩
        have := Measure.smul_finite (ivmeasA_trace M (ν k) ω) (c := 4) (by norm_num)
        have := ivmeasB_bdry_q (ivmeasB_q_le M (ν k) ω a b hε) hφ.1.continuous h01
        linarith)
    exact ⟨⟨lam, hl⟩, hcar, hlim⟩
  choose lam hcar hlim using hex
  have hl1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hl2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  let s : Fin d → Fin d → SignedMeasure (Vec d) := fun a b ↦
    ivmeasA_polar (lam (min a b) (max a b) 1 hl1 : Measure (Vec d)) (lam (min a b) (max a b) (-1) hl2)
  have hsK (a b : Fin d) (E : Set (Vec d)) (hE : MeasurableSet E) : s a b E = s a b (E ∩ K) := by
    have hEK : MeasurableSet (E ∩ K) := hE.inter measurableSet_closedBall
    simp only [s, ivmeasA_polar, smul_apply, sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hEK, Measure.real,
      measure_inter_conull (hcar (min a b) (max a b) 1 hl1),
      measure_inter_conull (hcar (min a b) (max a b) (-1) hl2)]
  have hint_s (a b : Fin d) {g : Vec d → ℝ} (hg : Continuous g) : ∫ᵛ x, g x ∂•s a b =
      (∫ x, g x ∂(lam (min a b) (max a b) 1 hl1 : Measure (Vec d)) -
        ∫ x, g x ∂(lam (min a b) (max a b) (-1) hl2 : Measure (Vec d))) / 4 :=
    ivmeasA_integral_polar _ _ (ivmeasA_integrable_of_null (hcar _ _ _ hl1) hg)
      (ivmeasA_integrable_of_null (hcar _ _ _ hl2) hg)
  have hlimit (g : Vec d → ℝ) (hg : Continuous g) (a b : Fin d) : Tendsto (fun k ↦
      (ν k).1 / sigmaBar { M with nu := (ν k).1, nu_pos := (ν k).2 } 0 * ∫ x in cube 0 0, g x *
        ((gradMatrix (ν k).2 0 ω x).transpose * gradMatrix (ν k).2 0 ω x) a b) atTop
      (𝓝 (∫ᵛ x, g x ∂•s a b)) := by
    rw [hint_s a b hg]
    simp only [ivmeasB_polar_sort M _ ω a b hg]
    exact ((hlim _ _ _ hl1 g hg).sub (hlim _ _ _ hl2 g hg)).div_const 4
  have hsymm (a b : Fin d) : s a b = s b a := by simp only [s, min_comm a b, max_comm a b]
  refine ⟨ivmeasA_matMeasure s, fun E hE ↦ ?_, fun E hE ↦ ?_, fun g hg a b ↦ ?_⟩
  · ext a b; exact hsK a b E hE
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ξ ↦ ?_⟩
    · ext a b
      simp [Matrix.conjTranspose_apply, ivmeasA_matMeasure_apply, hsymm a b]
    · let S : SignedMeasure (Vec d) := ∑ a, ∑ b, (ξ a * ξ b) • s a b
      have hSE : dotProduct (star ξ) ((ivmeasA_matMeasure s E).mulVec ξ) = S E := by
        simp only [S, dotProduct, Matrix.mulVec, ivmeasA_matMeasure_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hSE]
      refine ivmeasA_nonneg_of_integral S (fun g hg0 ↦ ?_) hE
      have hI (a b : Fin d) : (s a b).Integrable g := by
        have := ivuniq_isFiniteMeasure_variation (s a b)
        exact g.integrable _
      have hI' (a : Fin d) : ∀ b ∈ (Finset.univ : Finset (Fin d)), ((ξ a * ξ b) • s a b).Integrable g :=
        fun b _ ↦ (hI a b).smul_vectorMeasure _
      have hI'' : ∀ a ∈ (Finset.univ : Finset (Fin d)), (∑ b, (ξ a * ξ b) • s a b).Integrable g :=
        fun a _ ↦ VectorMeasure.Integrable.finsetSum_vectorMeasure (hI' a)
      simp only [S]
      rw [VectorMeasure.integral_finsetSum_vectorMeasure hI'']
      simp only [VectorMeasure.integral_finsetSum_vectorMeasure (hI' _), VectorMeasure.integral_smul_vectorMeasure,
        smul_eq_mul]
      refine ge_of_tendsto' (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
        (hlimit g g.continuous a b).const_mul (ξ a * ξ b)) fun k ↦ ?_
      exact ivmeasB_quad_nonneg M (ν k) ω g.continuous (fun x ↦ hg0 x) ξ
  · rw [ivmeasA_integral_matMeasure (isCompact_closedBall _ _) s hsK hg a b]
    exact hlimit g hg a b

end IntermittentField
