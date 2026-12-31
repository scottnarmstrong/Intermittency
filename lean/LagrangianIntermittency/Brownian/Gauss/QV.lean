module

public import LagrangianIntermittency.Brownian.Gauss.Project
public import LagrangianIntermittency.Brownian.Gauss.Moment
import Mathlib.Probability.Moments.Variance

/-!
# Quadratic variation of Brownian partition sums

`sections/11-law.tex:71`: along `t_i = i s / k` the partition sums of the squared increments of a
Brownian motion converge in `L²` to `s`, with `𝔼(Σ(ΔB)² − s)² = 2 s² / k` (independent Gaussian
increments and `𝔼 N(0,v)⁴ = 3 v²`). For the vector path under `brownianPathLaw ⟨1, _⟩ 0` and a
direction `e` the sums `Σ ⟪e, Δw⟫²` converge to `2 s |e|²` (`llgauss_qv`), by the projection on
`e/|e|` (`llgauss_project`).
-/

public section

open MeasureTheory ProbabilityTheory MarkovProcess Finset Homogenization SpontaneousStochasticity.Brown
open scoped NNReal

namespace LagrangianIntermittency.Brownian

variable {d : ℕ}

private theorem gauss_sq_integral (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) ∧ ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  refine ⟨(memLp_id_gaussianReal 2).integrable_sq, ?_⟩
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := fun x : ℝ ↦ x)
    measurable_id.aemeasurable (by simp [integral_id_gaussianReal])] at h
  exact h

/-- Moments of the centred squared increment `D² − Δ` of a `N(0, Δ)` variable `D`: it is square
integrable and centred with second moment `2 Δ²`. -/
private theorem centred_sq_moments (Δ : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hD : Measurable D) (hlaw : P.map D = gaussianReal 0 Δ) :
    MemLp (fun ω ↦ D ω ^ 2 - Δ) 2 P ∧ ∫ ω, (D ω ^ 2 - Δ) ∂P = 0 ∧
      ∫ ω, (D ω ^ 2 - Δ) ^ 2 ∂P = 2 * (Δ : ℝ) ^ 2 := by
  obtain ⟨hi2, he2⟩ := gauss_sq_integral Δ
  obtain ⟨hi4, he4⟩ := llgauss_integral_pow_four_gaussianReal Δ
  have hsq : ∀ x : ℝ, (x ^ 2 - Δ) ^ 2 = x ^ 4 - 2 * Δ * x ^ 2 + (Δ : ℝ) ^ 2 := fun x ↦ by ring
  have hint : Integrable (fun x : ℝ ↦ (x ^ 2 - Δ) ^ 2) (gaussianReal 0 Δ) := by
    simp_rw [hsq]
    exact (hi4.sub (hi2.const_mul _)).add (integrable_const _)
  refine ⟨?_, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    rw [← hlaw] at hint
    exact (integrable_map_measure (by fun_prop) hD.aemeasurable).1 hint
  · have := integral_map (μ := P) hD.aemeasurable (f := fun x : ℝ ↦ x ^ 2 - Δ) (by rw [hlaw]; fun_prop)
    rw [hlaw] at this
    rw [← this, integral_sub hi2 (integrable_const _), he2]
    simp
  · have := integral_map (μ := P) hD.aemeasurable (f := fun x : ℝ ↦ (x ^ 2 - Δ) ^ 2) (by rw [hlaw]; fun_prop)
    rw [hlaw] at this
    rw [← this]
    simp_rw [hsq]
    have h1 : Integrable (fun y : ℝ ↦ y ^ 4 - 2 * (Δ : ℝ) * y ^ 2) (gaussianReal 0 Δ) :=
      hi4.sub (hi2.const_mul _)
    rw [integral_add h1 (integrable_const _), integral_sub hi4 (hi2.const_mul _),
      integral_const_mul, he4, he2]
    simp
    ring

/-- The partition sums of squared increments of a standard real Brownian motion over `[0, s]`
(uniform partition into `k` pieces) minus `s` are square integrable with `𝔼(·)² = 2 s² / k`. -/
theorem llgauss_bm_qv (s : ℝ≥0) {k : ℕ} (hk : 0 < k) :
    MemLp (fun w : ContinuousPath ℝ ↦ ∑ i ∈ range k,
        (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k)) ^ 2 - (s : ℝ)) 2
      (brownianMotion 0) ∧
    ∫ w : ContinuousPath ℝ, (∑ i ∈ range k,
        (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k)) ^ 2 - (s : ℝ)) ^ 2
      ∂brownianMotion 0 = 2 * (s : ℝ) ^ 2 / k := by
  set t : ℕ → ℝ≥0 := fun j ↦ (j : ℝ≥0) * s / k with ht_def
  set Δ : ℝ≥0 := s / k with hΔ
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have ht : ∀ j : ℕ, t (j + 1) = t j + Δ := fun j ↦ by
    simp only [t, Δ]
    push_cast
    ring
  have hmono : Monotone fun j : Fin (k + 1) ↦ t j := fun a b hab ↦ by
    simp only [t]
    gcongr
    exact_mod_cast hab
  have hind := llgauss_isPreBrownianReal_brownianMotion.hasIndepIncrements k
    (fun j : Fin (k + 1) ↦ t j) hmono
  let D : Fin k → ContinuousPath ℝ → ℝ := fun i w ↦ w (t (i + 1)) - w (t i)
  have hD : ∀ i, Measurable (D i) := fun i ↦
    (ContinuousPath.measurable_coordinateProcess _).sub (ContinuousPath.measurable_coordinateProcess _)
  have hlaw : ∀ i, (brownianMotion 0).map (D i) = gaussianReal 0 Δ := fun i ↦ by
    have h1 : t (i + 1) - t i = Δ := by rw [ht, add_tsub_cancel_left]
    have := brownianMotion_map_increment 0 (t i) (t (i + 1)) (by rw [ht]; exact le_self_add)
    rw [h1] at this
    exact this
  have hX := fun i ↦ centred_sq_moments Δ (hD i) (hlaw i)
  have hind' : iIndepFun (fun (i : Fin k) (w : ContinuousPath ℝ) ↦ D i w ^ 2 - Δ)
      (brownianMotion 0) := hind.comp (fun _ x ↦ x ^ 2 - Δ) (fun _ ↦ by fun_prop)
  have hsum : ∀ w : ContinuousPath ℝ, ∑ i ∈ range k,
      (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k)) ^ 2 - (s : ℝ) =
      ∑ i : Fin k, (D i w ^ 2 - Δ) := fun w ↦ by
    rw [Finset.sum_sub_distrib, ← Finset.sum_range (fun i ↦
      (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k)) ^ 2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Δ]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ this]
  simp_rw [hsum]
  set X : Fin k → ContinuousPath ℝ → ℝ := fun i w ↦ D i w ^ 2 - Δ with hXdef
  have hmean : ∫ w, ∑ i, X i w ∂brownianMotion 0 = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hX i).1.integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ (hX i).2.1
  have hvar : variance (∑ i, X i) (brownianMotion 0) = ∑ i, variance (X i) (brownianMotion 0) :=
    IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ (hX i).1)
      fun i _ j _ hij ↦ hind'.indepFun hij
  refine ⟨memLp_finsetSum _ fun i _ ↦ (hX i).1, ?_⟩
  have hsumfun : (∑ i, X i) = fun w ↦ ∑ i, X i w := by
    ext w
    simp
  have hsm : AEMeasurable (fun w : ContinuousPath ℝ ↦ ∑ i, X i w) (brownianMotion 0) :=
    (memLp_finsetSum _ fun i _ ↦ (hX i).1).aemeasurable
  have h1 := variance_of_integral_eq_zero hsm hmean
  rw [← hsumfun, hvar] at h1
  rw [← h1]
  have h2 : ∀ i, variance (X i) (brownianMotion 0) = 2 * (Δ : ℝ) ^ 2 := fun i ↦ by
    rw [variance_of_integral_eq_zero (hX i).1.aemeasurable (hX i).2.1]
    exact (hX i).2.2
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [hΔ, NNReal.coe_div, NNReal.coe_natCast]
  field_simp


/-- The sums `Σ_{i<k} ⟪e, w(t_{i+1}) − w(t_i)⟫²` over the uniform partition `t_i = i s / k` of
`[0, s]`, minus `2 s |e|²`, are square integrable under `brownianPathLaw ⟨1, _⟩ 0`, with
`𝔼(·)² = 8 s² |e|⁴ / k` (`11-law.tex:71`). -/
theorem llgauss_qv (e : Vec d) (s : ℝ≥0) {k : ℕ} (hk : 0 < k) :
    MemLp (fun w : ContinuousPath (Vec d) ↦ ∑ i ∈ range k,
        (vecDot e (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k))) ^ 2 -
          2 * (s : ℝ) * Book.Ch02.vecNorm e ^ 2) 2
      (brownianPathLaw ⟨1, one_pos⟩ (0 : Vec d)).toMeasure ∧
    ∫ w : ContinuousPath (Vec d), (∑ i ∈ range k,
        (vecDot e (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k))) ^ 2 -
          2 * (s : ℝ) * Book.Ch02.vecNorm e ^ 2) ^ 2
      ∂(brownianPathLaw ⟨1, one_pos⟩ (0 : Vec d)).toMeasure =
        8 * (s : ℝ) ^ 2 * Book.Ch02.vecNorm e ^ 4 / k := by
  set μ := (brownianPathLaw ⟨1, one_pos⟩ (0 : Vec d)).toMeasure with hμ
  by_cases he : e = 0
  · subst he
    have h0 : Book.Ch02.vecNorm (0 : Vec d) = 0 := by simp [Book.Ch02.vecNorm]
    simp [vecDot, h0]
  have hr : 0 < Book.Ch02.vecNorm e :=
    lt_of_le_of_ne (Book.Ch02.vecNorm_nonneg e) (llgauss_vecNorm_ne_zero he).symm
  set r := Book.Ch02.vecNorm e with hr_def
  set u : Vec d := r⁻¹ • e with hu
  have hu1 : Book.Ch02.vecNorm u = 1 := llgauss_vecNorm_inv_smul he
  have hlaw := llgauss_project u hu1
  set G : ContinuousPath ℝ → ℝ := fun x ↦ ∑ i ∈ range k,
    (x (((i + 1 : ℕ) : ℝ≥0) * s / k) - x ((i : ℝ≥0) * s / k)) ^ 2 - (s : ℝ) with hG
  have hGm : Measurable G := by
    have hc : ∀ t : ℝ≥0, Measurable fun x : ContinuousPath ℝ ↦ x t := fun t ↦
      ContinuousPath.measurable_coordinateProcess t
    rw [hG]
    fun_prop
  have hf : ∀ w : ContinuousPath (Vec d), ∑ i ∈ range k,
      (vecDot e (w (((i + 1 : ℕ) : ℝ≥0) * s / k) - w ((i : ℝ≥0) * s / k))) ^ 2 -
        2 * (s : ℝ) * r ^ 2 = 2 * r ^ 2 * G (projPath u w) := fun w ↦ by
    have hd : ∀ a b : Vec d, vecDot e (a - b) = r * Real.sqrt 2 *
        (vecDot u a / Real.sqrt 2 - vecDot u b / Real.sqrt 2) := fun a b ↦ by
      have : vecDot e (a - b) = r * (vecDot u a - vecDot u b) := by
        simp only [vecDot, hu, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
          Finset.mul_sum]
        have hr0 : r ≠ 0 := hr.ne'
        congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by field_simp
      rw [this]
      field_simp
    simp only [hG, projPath_apply, hd, mul_pow, ← Finset.mul_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp_rw [hf]
  have hGmem : MemLp G 2 (μ.map (projPath u)) := by
    rw [hlaw]
    exact (llgauss_bm_qv s hk).1
  have hpm : AEMeasurable (projPath u) μ := (measurable_projPath_left u).aemeasurable
  refine ⟨((memLp_map_measure_iff hGm.aestronglyMeasurable hpm).1 hGmem).const_mul _, ?_⟩
  have := (llgauss_bm_qv s hk).2
  rw [← hlaw, integral_map hpm (hGm.pow_const 2).aestronglyMeasurable] at this
  have h4 : ∀ w : ContinuousPath (Vec d), (2 * r ^ 2 * G (projPath u w)) ^ 2 =
      4 * r ^ 4 * G (projPath u w) ^ 2 := fun w ↦ by ring
  simp_rw [h4]
  rw [integral_const_mul, this]
  ring


end LagrangianIntermittency.Brownian
