module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Instances.Matrix
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Convergence of moments from convergence in law and uniform moments

If `E f(A_γ) → E f(Z)` for bounded continuous `f` and `E (1 + ∑ᵢ |A_i|_F)^k` is bounded for every
`k`, then `E f(A_γ) → E f(Z)` for every continuous `f` of polynomial growth: the truncation
`max (-R) (min R f)` is bounded continuous, and costs at most `E f(A_γ)² / R`
(`sections/07-pf-composition.tex:71`, uniform integrability).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped BoundedContinuousFunction

namespace MatrixChaos

variable {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- The truncation of a square integrable function at height `R` costs at most `E Y² / R`. -/
theorem abs_integral_sub_truncate_le [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hY2 : Integrable (fun ω => Y ω ^ 2) P) {R : ℝ} (hR : 0 < R) :
    Integrable (fun ω => max (-R) (min R (Y ω))) P ∧
      |∫ ω, Y ω ∂P - ∫ ω, max (-R) (min R (Y ω)) ∂P| ≤ (∫ ω, Y ω ^ 2 ∂P) / R := by
  have hT : Integrable (fun ω => max (-R) (min R (Y ω))) P := by
    refine (integrable_const R).mono'
      (aemeasurable_const.max (aemeasurable_const.min hY.aemeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨hT, ?_⟩
  have hpt (ω : Ω) : |Y ω - max (-R) (min R (Y ω))| ≤ Y ω ^ 2 / R := by
    rw [le_div_iff₀ hR]
    rcases le_total (Y ω) (-R) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, sub_neg_eq_add, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg (Y ω + R / 2), sq_nonneg R]
    · rcases le_total (Y ω) R with h' | h'
      · rw [min_eq_right h', max_eq_right h]
        simp [sq_nonneg]
      · rw [min_eq_left h', max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        nlinarith [sq_nonneg (Y ω - R / 2), sq_nonneg R]
  rw [← integral_sub hY hT]
  calc _ ≤ ∫ ω, |Y ω - max (-R) (min R (Y ω))| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, Y ω ^ 2 / R ∂P := integral_mono (hY.sub hT).abs (hY2.div_const R) hpt
    _ = _ := integral_div _ _

/-- A continuous function of polynomial growth of a random tuple with moments of order `k` and
`2k` is square integrable. -/
theorem integrable_poly_of_moments [IsFiniteMeasure P]
    {X : Ω → Fin m → Matrix (Fin d) (Fin d) ℝ} (hX : AEMeasurable X P)
    {f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (hk : ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k)
    (h1 : Integrable (fun ω => (1 + ∑ i, frobNorm (X ω i)) ^ k) P)
    (h2 : Integrable (fun ω => (1 + ∑ i, frobNorm (X ω i)) ^ (2 * k)) P) :
    Integrable (fun ω => f (X ω)) P ∧ Integrable (fun ω => f (X ω) ^ 2) P ∧
      ∫ ω, f (X ω) ^ 2 ∂P ≤ C ^ 2 * ∫ ω, (1 + ∑ i, frobNorm (X ω i)) ^ (2 * k) ∂P := by
  have hf' : Continuous fun A : Fin m → Fin d → Fin d → ℝ => f fun i => Matrix.of (A i) := hf
  have hm : AEStronglyMeasurable (fun ω => f (X ω)) P :=
    (hf'.measurable.comp_aemeasurable (show AEMeasurable (fun ω i => Matrix.of.symm (X ω i)) P
      from hX)).aestronglyMeasurable
  have h0 (ω : Ω) : 0 ≤ 1 + ∑ i, frobNorm (X ω i) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => frobNorm_nonneg _)
  have hsq (ω : Ω) : f (X ω) ^ 2 ≤ C ^ 2 * (1 + ∑ i, frobNorm (X ω i)) ^ (2 * k) := by
    have := hk (X ω)
    calc f (X ω) ^ 2 = |f (X ω)| ^ 2 := (sq_abs _).symm
      _ ≤ (C * (1 + ∑ i, frobNorm (X ω i)) ^ k) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hi2 : Integrable (fun ω => f (X ω) ^ 2) P := by
    refine (h2.const_mul (C ^ 2)).mono' (hm.pow 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq ω
  refine ⟨(h1.const_mul |C|).mono' hm (Eventually.of_forall fun ω => ?_), hi2, ?_⟩
  · rw [Real.norm_eq_abs]
    exact (hk _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (h0 ω) k))
  · rw [← integral_const_mul]
    exact integral_mono hi2 (h2.const_mul _) hsq

/-- **Convergence of polynomial moments**: if `A_γ → Z` in law with uniformly bounded moments of
every order and `Z` has moments of every order, then `E f(A_γ) → E f(Z)` for every continuous `f`
of polynomial growth. -/
theorem tendsto_integral_poly_of_bcf [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {A : ℝ → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ} {Z : Ω' → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, AEMeasurable (A γ) P) (hZ : AEMeasurable Z P')
    (hbcf : ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Z ω) ∂P')))
    (hAmom : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      Integrable (fun ω => (1 + ∑ i, frobNorm (A γ ω i)) ^ k) P ∧
        ∫ ω, (1 + ∑ i, frobNorm (A γ ω i)) ^ k ∂P ≤ M)
    (hZmom : ∀ k : ℕ, Integrable (fun ω => (1 + ∑ i, frobNorm (Z ω i)) ^ k) P')
    {f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (hk : ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) :
    Integrable (fun ω => f (Z ω)) P' ∧
      Tendsto (fun γ => ∫ ω, f (A γ ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, f (Z ω) ∂P')) := by
  obtain ⟨M1, hM1⟩ := hAmom k
  obtain ⟨M2, hM2⟩ := hAmom (2 * k)
  obtain ⟨hZi, hZi2, hZb⟩ := integrable_poly_of_moments hZ hf hk (hZmom k) (hZmom (2 * k))
  refine ⟨hZi, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := C ^ 2 * (max M2 0 + ∫ ω, (1 + ∑ i, frobNorm (Z ω i)) ^ (2 * k) ∂P') with hK
  have hK0 : 0 ≤ K := by
    refine mul_nonneg (sq_nonneg _) (add_nonneg (le_max_right _ _) (integral_nonneg fun ω => ?_))
    exact pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => frobNorm_nonneg _)) _
  set R : ℝ := 4 * (K + 1) / ε with hR
  have hR0 : 0 < R := by positivity
  have hKR : K / R < ε / 4 := by
    rw [div_lt_iff₀ hR0, hR, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hε]
    nlinarith
  let g : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun A => max (-R) (min R (f A)), continuous_const.max (continuous_const.min hf)⟩ (2 * R)
    (fun x y => by
      have h1 (z : ℝ) : -R ≤ max (-R) (min R z) ∧ max (-R) (min R z) ≤ R :=
        ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      show dist (max (-R) (min R (f x))) (max (-R) (min R (f y))) ≤ 2 * R
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [h1 (f x), h1 (f y)])
  have hg := (Metric.tendsto_nhds.1 (hbcf g)) (ε / 2) (by positivity)
  have hJ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Set.Ioc (0 : ℝ) 1 :=
    (nhdsGT_basis_Ioc (0 : ℝ)).mem_of_mem zero_lt_one
  filter_upwards [hM1, hM2, hg, hJ] with γ h1 h2 hclose hγ
  obtain ⟨hi1, -⟩ := h1
  obtain ⟨hi2, hb2⟩ := h2
  obtain ⟨hAi, hAi2, hAb⟩ := integrable_poly_of_moments (hA γ hγ) hf hk hi1 hi2
  obtain ⟨hT1, hd1⟩ := abs_integral_sub_truncate_le hAi hAi2 hR0
  obtain ⟨hT2, hd2⟩ := abs_integral_sub_truncate_le hZi hZi2 hR0
  have hA' : (∫ ω, f (A γ ω) ^ 2 ∂P) / R ≤ K / R := by
    refine div_le_div_of_nonneg_right (hAb.trans ?_) hR0.le
    rw [hK]
    exact mul_le_mul_of_nonneg_left ((hb2.trans (le_max_left _ _)).trans
      (le_add_of_nonneg_right (integral_nonneg fun ω => pow_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ => frobNorm_nonneg _)) _))) (sq_nonneg _)
  have hZ' : (∫ ω, f (Z ω) ^ 2 ∂P') / R ≤ K / R := by
    refine div_le_div_of_nonneg_right (hZb.trans ?_) hR0.le
    rw [hK]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (le_max_right _ _)) (sq_nonneg _)
  rw [Real.dist_eq] at hclose ⊢
  have hgA : ∫ ω, g (A γ ω) ∂P = ∫ ω, max (-R) (min R (f (A γ ω))) ∂P := rfl
  have hgZ : ∫ ω, g (Z ω) ∂P' = ∫ ω, max (-R) (min R (f (Z ω))) ∂P' := rfl
  rw [hgA, hgZ] at hclose
  calc |∫ ω, f (A γ ω) ∂P - ∫ ω, f (Z ω) ∂P'|
      ≤ |∫ ω, f (A γ ω) ∂P - ∫ ω, max (-R) (min R (f (A γ ω))) ∂P| +
        |∫ ω, max (-R) (min R (f (A γ ω))) ∂P - ∫ ω, max (-R) (min R (f (Z ω))) ∂P'| +
        |∫ ω, max (-R) (min R (f (Z ω))) ∂P' - ∫ ω, f (Z ω) ∂P'| := by
        refine (abs_sub_le _ (∫ ω, max (-R) (min R (f (A γ ω))) ∂P) _).trans ?_
        have := abs_sub_le (∫ ω, max (-R) (min R (f (A γ ω))) ∂P)
          (∫ ω, max (-R) (min R (f (Z ω))) ∂P') (∫ ω, f (Z ω) ∂P')
        linarith
    _ < ε := by
      rw [abs_sub_comm (∫ ω, max (-R) (min R (f (Z ω))) ∂P')]
      linarith

end MatrixChaos
