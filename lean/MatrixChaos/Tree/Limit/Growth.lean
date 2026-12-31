module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Algebra.Order.Chebyshev

/-! # Polynomial-growth tests from uniform moments -/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace MatrixChaos.Tree

variable {m d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Entry-family moments bound the second moment of any fixed polynomial-growth test. -/
theorem integrable_sq_of_frob_moments
    {X : Ω → Fin m → Fin d → Fin d → ℝ} (hX : AEMeasurable X P)
    {f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ} (hf : Continuous f)
    {C : ℝ} {k : ℕ} (hg : ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k)
    {M : ℝ} (hM : ∀ i, Integrable (fun ω => frobNorm (X ω i) ^ (2 * k + 2)) P ∧
        (∫ ω, frobNorm (X ω i) ^ (2 * k + 2) ∂P) ≤ M) :
    Integrable (fun ω => f (X ω)) P ∧
    Integrable (fun ω => f (X ω) ^ 2) P ∧
    (∫ ω, f (X ω) ^ 2 ∂P) ≤ C ^ 2 * (m + 1 : ℝ) ^ (2 * k + 1) * (1 + m * M) := by
  let c := C ^ 2 * (m + 1 : ℝ) ^ (2 * k + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have bound (z : Fin m → Matrix (Fin d) (Fin d) ℝ) :
      f z ^ 2 ≤ c * (1 + ∑ i, frobNorm (z i) ^ (2 * k + 2)) := by
    let x := 1 + ∑ i, frobNorm (z i)
    have hx : 1 ≤ x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => frobNorm_nonneg _)
    let u : Option (Fin m) → ℝ := fun o => o.elim 1 (fun i => frobNorm (z i))
    have hj := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := u)
      (fun i _ => by cases i <;> simp only [u, Option.elim_none, Option.elim_some,
        zero_le_one, frobNorm_nonneg]) (2 * k + 1)
    have hj' : x ^ (2 * k + 2) ≤ (m + 1 : ℝ) ^ (2 * k + 1) *
        (1 + ∑ i, frobNorm (z i) ^ (2 * k + 2)) := by
      simpa only [x, u, Fintype.sum_option, Option.elim_none, Option.elim_some,
        Finset.card_univ, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, one_pow]
        using hj
    calc
      _ = |f z| ^ 2 := (sq_abs _).symm
      _ ≤ (C * x ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg z) 2
      _ = C ^ 2 * x ^ (2 * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k]
      _ ≤ C ^ 2 * x ^ (2 * k + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (sq_nonneg _)
      _ ≤ _ := by simpa only [c, mul_assoc] using mul_le_mul_of_nonneg_left hj' (sq_nonneg C)
  have hsum : Integrable (fun ω => ∑ i, frobNorm (X ω i) ^ (2 * k + 2)) P :=
    integrable_finsetSum _ fun i _ => (hM i).1
  have hu := ((integrable_const (1 : ℝ)).add hsum).const_mul c
  have hfc : Continuous (fun A : Fin m → Fin d → Fin d → ℝ => f A) := hf
  have hm := hfc.measurable.aestronglyMeasurable.comp_aemeasurable hX
  have h2 : Integrable (fun ω => f (X ω) ^ 2) P := hu.mono' (hm.pow 2)
    (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply] using bound (X ω))
  refine ⟨((integrable_const (1 : ℝ)).add h2).mono' hm (.of_forall fun ω => ?_), h2, ?_⟩
  · rw [Real.norm_eq_abs]
    change |f (X ω)| ≤ 1 + f (X ω) ^ 2
    nlinarith [sq_abs (f (X ω)), sq_nonneg (|f (X ω)| - 1)]
  · calc
      _ ≤ ∫ ω, c * (1 + ∑ i, frobNorm (X ω i) ^ (2 * k + 2)) ∂P :=
        integral_mono h2 hu fun ω => bound (X ω)
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hsum,
          integral_finsetSum _ (fun i _ => (hM i).1)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        apply mul_le_mul_of_nonneg_left _ hc
        have hs : (∑ i, ∫ ω, frobNorm (X ω i) ^ (2 * k + 2) ∂P) ≤
            ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => (hM i).2
        simpa using add_le_add_left hs 1

private noncomputable def clipped {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (hf : Continuous f) (R : ℝ) (hR : 0 < R) : E →ᵇ ℝ where
  toFun x := max (-R) (min R (f x))
  continuous_toFun := continuous_const.max (continuous_const.min hf)
  map_bounded' := ⟨2 * R, fun x y => by
    have hu (z : E) : max (-R) (min R (f z)) ≤ R := max_le (by linarith) (min_le_left _ _)
    have hl (z : E) : -R ≤ max (-R) (min R (f z)) := le_max_left _ _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu x, hu y, hl x, hl y]⟩

private theorem abs_sub_clipped_le {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) {R : ℝ} (hR : 0 < R) (z : E) :
    |f z - clipped f hf R hR z| ≤ (f z) ^ 2 / R := by
  change |f z - max (-R) (min R (f z))| ≤ _
  rcases le_or_gt (f z) R with h | h
  · rw [min_eq_right h]
    rcases le_or_gt (-R) (f z) with h' | h'
    · simp only [max_eq_right h', sub_self, abs_zero]
      positivity
    · rw [max_eq_left h'.le, abs_of_nonpos (sub_nonpos.mpr h'.le), le_div_iff₀ hR]
      nlinarith [sq_nonneg (f z + R)]
  · rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h.le),
      le_div_iff₀ hR]
    nlinarith [sq_nonneg (f z - R)]

private theorem integral_clipped_error {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : E → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) {M : ℝ}
    {Z : S → E} (hZ : AEMeasurable Z μ) (hi : Integrable (fun ω => f (Z ω)) μ)
      (h2 : Integrable (fun ω => f (Z ω) ^ 2) μ) (hb : (∫ ω, f (Z ω) ^ 2 ∂μ) ≤ M) :
      dist (∫ ω, f (Z ω) ∂μ) (∫ ω, clipped f hf R hR (Z ω) ∂μ) ≤ M / R := by
    let g := clipped f hf R hR
    have hg : Integrable (fun ω => clipped f hf R hR (Z ω)) μ := (g.integrable (μ.map Z)).comp_aemeasurable hZ
    rw [Real.dist_eq, ← integral_sub hi hg]
    calc
      _ ≤ ∫ ω, |f (Z ω) - clipped f hf R hR (Z ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, f (Z ω) ^ 2 / R ∂μ :=
        integral_mono (hi.sub hg).abs (h2.div_const _) fun ω => abs_sub_clipped_le hf hR (Z ω)
      _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hb hR.le

/-- A uniform second-moment bound allows a continuous test to be clipped and then recovered
from bounded continuous tests. -/
theorem tendsto_integral_of_boundedTests_sq {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {l : Filter ι} {X : ι → Ω → E} {Y : Ω' → E}
    (hX : ∀ᶠ i in l, AEMeasurable (X i) P) (hY : AEMeasurable Y Q)
    (ht : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ ω, g (X i ω) ∂P) l (𝓝 (∫ ω, g (Y ω) ∂Q)))
    {f : E → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ᶠ i in l, Integrable (fun ω => f (X i ω)) P ∧
      Integrable (fun ω => f (X i ω) ^ 2) P ∧ (∫ ω, f (X i ω) ^ 2 ∂P) ≤ M)
    (hMY : Integrable (fun ω => f (Y ω)) Q ∧
      Integrable (fun ω => f (Y ω) ^ 2) Q ∧ (∫ ω, f (Y ω) ^ 2 ∂Q) ≤ M) :
    Tendsto (fun i => ∫ ω, f (X i ω) ∂P) l (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let R := 3 * (|M| + 1) / ε
  have hR : 0 < R := by dsimp [R]; positivity
  let g := clipped f hf R hR
  have hMR : M / R < ε / 3 := by
    rw [div_lt_iff₀ hR]
    have he : ε / 3 * R = |M| + 1 := by dsimp [R]; field_simp
    rw [he]
    linarith [le_abs_self M]
  filter_upwards [hX, hM, Metric.tendsto_nhds.1 (ht g) (ε / 3) (by positivity)] with i hi hMi hc
  have h₁ := integral_clipped_error hf hR hi hMi.1 hMi.2.1 hMi.2.2
  have h₂ := integral_clipped_error hf hR hY hMY.1 hMY.2.1 hMY.2.2
  rw [dist_comm] at h₂
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

end MatrixChaos.Tree
