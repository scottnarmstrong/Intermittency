module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Root.Defs.Stability

/-!
# Bad children

AZ `sections/08-weighted.tex:214-225` (Definition d.wt.bad: the errors `X_{v,i}`, the bad event
`ℬ_v`, the bad-field polynomial `Π_v` and `C_h`) and `:481-483` (the variables `Q^{(a)}_v` and
`Q̄^{(a)}`).

A child `v` of `w` has `l_w = l_v + h`, so the objects are functions of `v` and `h`. The constant
`c_b` of Lemma l.wt.recursion enters as a variable.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- `X_{v,i}` for `i ∈ [l - h, l]`, `l = l_v + h`:
`ℰ_{1/32}(R(z + □_i); a_l - (k_l - k_i)_{R(z + □_i)}, σ̄_i)` for `i < l`, and
`ℰ_{1/32}(W_v; a_{l-h}, σ̄_{l-h})` for `i = l`. -/
@[expose] noncomputable def badError [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (h : ℕ) (v : Window d)
    (i : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  if i < v.scale + h then pathError ν σbar ∅ v.rot ω v.centre i (v.scale + h)
  else pathError ν σbar ∅ v.rot ω v.centre v.scale v.scale

theorem badError_of_lt [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) {h : ℕ} {v : Window d} {i : ℤ}
    (hi : i < v.scale + h) (ω : ℤ → ShellField d) :
    badError ν σbar h v i ω = homogErrorS (1 / 32) v.rot v.centre i
      (fun y ↦ coeffField ν (v.scale + h) ω y - volumeAverageMat (rotCube v.rot v.centre i)
        (fun z ↦ coeffField ν (v.scale + h) ω z - coeffField ν i ω z)) (σbar i) := by
  simp only [badError, ite_eq_left hi, pathError, pathCentre_empty]

theorem badError_top [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (h : ℕ) (v : Window d)
    (ω : ℤ → ShellField d) :
    badError ν σbar h v (v.scale + h) ω =
      homogErrorS (1 / 32) v.rot v.centre v.scale (coeffField ν v.scale ω) (σbar v.scale) := by
  have h0 : ∀ S : Set (Vec d), volumeAverageMat S (fun z ↦
      coeffField ν v.scale ω z - coeffField ν v.scale ω z) = 0 := fun S ↦ by
    ext i j
    change volumeAverage S (fun z ↦ (coeffField ν v.scale ω z - coeffField ν v.scale ω z) i j) = 0
    simp only [sub_self, Matrix.zero_apply, volumeAverage, integral_zero, mul_zero]
  simp only [badError, lt_irrefl, ite_false, pathError, pathCentre_empty, h0, sub_zero]

/-- The bad event `ℬ_v = {max_{l-h ≤ i ≤ l} X_{v,i} > c_b h⁻¹}`. -/
@[expose] def badEvent [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (cb : ℝ) (h : ℕ) (v : Window d) :
    Set (ℤ → ShellField d) :=
  {ω | ∃ i ∈ Finset.Icc v.scale (v.scale + h), cb / h < badError ν σbar h v i ω}

/-- `C_h = 2·3^{(1 + d/2)h}`. -/
@[expose] noncomputable def badConstant (d h : ℕ) : ℝ := 2 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * h)

theorem badConstant_pos (d h : ℕ) : 0 < badConstant d h :=
  mul_pos two_pos (Real.rpow_pos_of_pos three_pos _)

/-- The bad-field polynomial `Π_v = C_h ∑_{i=l-h}^l (h X_{v,i} / c_b)^N`. -/
@[expose] noncomputable def badPolynomial [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (cb : ℝ) (N h : ℕ)
    (v : Window d) (ω : ℤ → ShellField d) : ℝ :=
  badConstant d h *
    ∑ i ∈ Finset.Icc v.scale (v.scale + h), (h * badError ν σbar h v i ω / cb) ^ N

/-- `C_h 1_{ℬ_v} ≤ Π_v`. -/
theorem indicator_badEvent_le_badPolynomial [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) {cb : ℝ}
    (hcb : 0 < cb) (N : ℕ) {h : ℕ} (hh : 0 < h) (v : Window d) (ω : ℤ → ShellField d) :
    (badEvent ν σbar cb h v).indicator (fun _ ↦ badConstant d h) ω ≤
      badPolynomial ν σbar cb N h v ω := by
  have h0 : ∀ i, 0 ≤ h * badError ν σbar h v i ω / cb := fun i ↦ by
    have : 0 ≤ badError ν σbar h v i ω := by
      unfold badError
      split <;> exact homogErrorS_nonneg (by norm_num) ..
    positivity
  have hC := (badConstant_pos d h).le
  refine Set.indicator_apply_le' (fun ⟨i, hi, hlt⟩ ↦ ?_) fun _ ↦
    mul_nonneg hC (Finset.sum_nonneg fun i _ ↦ pow_nonneg (h0 i) N)
  have h1 : 1 ≤ h * badError ν σbar h v i ω / cb := by
    rw [div_lt_iff₀' (Nat.cast_pos.2 hh)] at hlt
    exact (one_le_div hcb).2 hlt.le
  exact le_mul_of_one_le_right hC ((one_le_pow₀ h1).trans
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg (h0 j) N) hi))

/-! ### Measurability -/

/-- An error centred by the mean of `a_m - a_k` over a possibly different cube is measurable.
The field `a_m` must be measurable on the closure of the error cube, and both fields on the
closure of the centring cube. -/
theorem measurable_homogErrorS_centered [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)}
    {ν : ℝ} (hν : 0 < ν) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l m k : ℤ) {R₀ : Mat d} (hR₀ : R₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x₀ : Vec d) (l₀ : ℤ) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (hm : ∀ y ∈ closure (rotCube R x l), ∀ i j, Measurable fun ω ↦ coeffField ν m ω y i j)
    (hm₀ : ∀ y ∈ closure (rotCube R₀ x₀ l₀), ∀ i j, Measurable fun ω ↦ coeffField ν m ω y i j)
    (hk₀ : ∀ y ∈ closure (rotCube R₀ x₀ l₀), ∀ i j, Measurable fun ω ↦ coeffField ν k ω y i j) :
    Measurable fun ω ↦ homogErrorS s R x l (fun y ↦ coeffField ν m ω y -
      volumeAverageMat (rotCube R₀ x₀ l₀) (fun z ↦ coeffField ν m ω z - coeffField ν k ω z)) σ := by
  have hQ := rotCube_isDomain hR₀ x₀ l₀
  let Q := rotCube R₀ x₀ l₀
  set H := fun ω ↦ volumeAverageMat Q (fun z ↦ coeffField ν m ω z - coeffField ν k ω z)
  have hc : ∀ n ω, Continuous fun y ↦ coeffField (d := d) ν n ω y := fun n ω ↦
    continuous_coeffField ν n ω
  have hHs : ∀ ω i j, H ω i j + H ω j i = 0 := fun ω i j ↦ by
    have e : (fun z ↦ (coeffField ν m ω z - coeffField ν k ω z) j i) =
        fun z ↦ -(coeffField ν m ω z - coeffField ν k ω z) i j := funext fun z ↦ by
      simp only [Matrix.sub_apply]
      linarith only [coeffField_add_swap ν m ω z i j, coeffField_add_swap ν k ω z i j]
    change volumeAverage Q (fun z ↦ (coeffField ν m ω z - coeffField ν k ω z) i j) +
      volumeAverage Q (fun z ↦ (coeffField ν m ω z - coeffField ν k ω z) j i) = 0
    rw [e]
    simp only [volumeAverage, integral_neg, mul_neg, add_neg_cancel]
  have hHm : ∀ i j, Measurable fun ω ↦ H ω i j := fun i j ↦
    measurable_volumeAverage_of_continuous hQ.1.measurableSet hQ.2.1.measure_lt_top.ne
      (fun ω z ↦ (coeffField ν m ω z - coeffField ν k ω z) i j)
      (fun ω ↦ ((hc m ω).sub (hc k ω)).matrix_elem i j)
      fun z hz ↦ (hm₀ z (subset_closure hz) i j).sub (hk₀ z (subset_closure hz) i j)
  have hAs : ∀ ω y i j, (coeffField ν m ω y - H ω) i j + (coeffField ν m ω y - H ω) j i =
      2 * ν * (1 : Mat d) i j := fun ω y i j ↦ by
    simp only [Matrix.sub_apply]
    linarith only [coeffField_add_swap ν m ω y i j, hHs ω i j]
  have hAc : ∀ ω, Continuous fun y ↦ coeffField ν m ω y - H ω := fun ω ↦
    (hc m ω).sub continuous_const
  refine measurable_homogErrorS_of (A := fun ω y ↦ coeffField ν m ω y - H ω) hν hR x l
    (fun ω ↦ (hAc ω).matrix_elem) hAs (fun n U hU y hy i j ↦ ?_) (fun ω ↦ ?_) hs hσ
  · exact (hm y (closure_mono (subset_of_mem_triadicSubcubes (by lia) hU) hy) i j).sub (hHm i j)
  · refine isUniformlyElliptic_rotCube_of_continuousOn hR hν (hAc ω).continuousOn fun y _ ↦ ?_
    ext i j
    change ((coeffField ν m ω y - H ω) i j + (coeffField ν m ω y - H ω) j i) / 2 = _
    rw [hAs, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The errors `ℰ_s` of `a_m` and of `a_m - (a_m - a_k)_Q` on a cube `Q`, for a `σ`-algebra which
makes `a_m` and `a_k` on `closure Q` measurable. -/
private theorem wtMeasurable_error [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ}
    (hν : 0 < ν) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l m k : ℤ)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (hm : ∀ y ∈ closure (rotCube R x l), ∀ i j, Measurable fun ω ↦ coeffField ν m ω y i j)
    (hk : ∀ y ∈ closure (rotCube R x l), ∀ i j, Measurable fun ω ↦ coeffField ν k ω y i j) :
    Measurable fun ω ↦ homogErrorS s R x l (fun y ↦ coeffField ν m ω y -
      volumeAverageMat (rotCube R x l) (fun z ↦ coeffField ν m ω z - coeffField ν k ω z)) σ :=
  measurable_homogErrorS_centered hν hR x l m k hR x l hs hσ hm hm hk

/-- The `X_{v,i}` of a child of `w` are `ℐ_w`-measurable. -/
theorem measurable_badError [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) {σbar : ℤ → ℝ}
    (hσ : ∀ l, 0 < σbar l) {h : ℕ} {w : Window d} {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h)
    {i : ℤ} (hi : i ∈ Finset.Icc (w.scale - h) w.scale) :
    Measurable[insideSigma M w] (badError ν σbar h (childWindow h w z) i) := by
  set v := childWindow h w z with hv
  have hvs : v.scale + h = w.scale := sub_add_cancel _ _
  have hmeas : ∀ n ≤ w.scale, ∀ k : ℤ, rotCube (w.rot : Mat d) v.centre k ⊆ w.carrier →
      ∀ y ∈ closure (rotCube (v.rot : Mat d) v.centre k), ∀ a b,
        Measurable[insideSigma M w] fun ω ↦ coeffField ν n ω y a b :=
    fun n hn k hsub y hy a b ↦ measurable_coeffField_sigmaLE M ν hn
      (closure_carrier_subset_nbhd_one w (closure_mono hsub hy)) a b
  obtain ⟨-, hi2⟩ := Finset.mem_Icc.1 hi
  rcases hi2.lt_or_eq with hlt | rfl
  · have hsub := rotCube_child_subset (w := w) hz (i := i) (Or.inl (by lia))
    rw [funext (badError_of_lt ν σbar (v := v) (h := h) (hvs.symm ▸ hlt))]
    let : MeasurableSpace (ℤ → ShellField d) := insideSigma M w
    exact wtMeasurable_error hν v.rot.2 v.centre i _ i (by norm_num) (hσ i)
      (hmeas _ hvs.le i hsub) (hmeas _ hlt.le i hsub)
  · have hsub := rotCube_child_subset (w := w) hz (i := v.scale) (Or.inr rfl)
    rw [← hvs, funext (badError_top ν σbar h v)]
    have hm := hmeas v.scale (by lia) v.scale hsub
    let : MeasurableSpace (ℤ → ShellField d) := insideSigma M w
    have h1 := wtMeasurable_error hν v.rot.2 v.centre v.scale v.scale v.scale
      (by norm_num : (0 : ℝ) < 1 / 32) (hσ v.scale) hm hm
    have h0 : ∀ (ω : ℤ → ShellField d) (S : Set (Vec d)), volumeAverageMat S (fun z ↦
        coeffField ν v.scale ω z - coeffField ν v.scale ω z) = 0 := fun ω S ↦ by
      ext a b
      change volumeAverage S
        (fun z ↦ (coeffField ν v.scale ω z - coeffField ν v.scale ω z) a b) = 0
      simp only [sub_self, Matrix.zero_apply, volumeAverage, integral_zero, mul_zero]
    simpa only [h0, sub_zero] using h1

/-- `ℬ_v` is `ℐ_w`-measurable. -/
theorem measurableSet_badEvent [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) {σbar : ℤ → ℝ}
    (hσ : ∀ l, 0 < σbar l) (cb : ℝ) {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) :
    MeasurableSet[insideSigma M w] (badEvent ν σbar cb h (childWindow h w z)) := by
  have hI : Finset.Icc (childWindow h w z).scale ((childWindow h w z).scale + h) =
      Finset.Icc (w.scale - h) w.scale :=
    congrArg (Finset.Icc _) (sub_add_cancel w.scale (h : ℤ))
  have e : badEvent ν σbar cb h (childWindow h w z) = ⋃ i ∈ Finset.Icc (w.scale - h) w.scale,
      {ω | cb / h < badError ν σbar h (childWindow h w z) i ω} := by
    ext ω
    simp only [badEvent, hI, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun i hi ↦
    measurableSet_lt measurable_const (measurable_badError M hν hσ hz hi)

/-- `Π_v` is `ℐ_w`-measurable. -/
theorem measurable_badPolynomial [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν)
    {σbar : ℤ → ℝ} (hσ : ∀ l, 0 < σbar l) (cb : ℝ) (N : ℕ) {h : ℕ} {w : Window d}
    {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h) :
    Measurable[insideSigma M w] (badPolynomial ν σbar cb N h (childWindow h w z)) := by
  have hI : Finset.Icc (childWindow h w z).scale ((childWindow h w z).scale + h) =
      Finset.Icc (w.scale - h) w.scale :=
    congrArg (Finset.Icc _) (sub_add_cancel w.scale (h : ℤ))
  unfold badPolynomial
  rw [hI]
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i hi ↦ ?_) _
  exact (((measurable_badError M hν hσ hz hi).const_mul _).div_const _).pow_const _

/-! ### The variables of the decompositions -/

/-- `Q^{(0)}_v = 1`, `Q^{(1)}_v = 1_{{Z^b_v > θ_1/2}}`, `Q^{(2)}_v = C_h 1_{ℬ_v}`. -/
@[expose] noncomputable def childWeight [NeZero d] (ν γ : ℝ) (σbar : ℤ → ℝ) (cb θ₁ : ℝ) (h : ℕ)
    (v : Window d) : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞ :=
  ![fun _ ↦ 1,
    {ω | θ₁ / 2 < windowShellSum γ (v.scale + h) v ω}.indicator fun _ ↦ 1,
    (badEvent ν σbar cb h v).indicator fun _ ↦ ENNReal.ofReal (badConstant d h)]

/-- `(Q̄^{(0)}, Q̄^{(1)}, Q̄^{(2)}) = (1, γ C_h⁻¹, γ)`. -/
@[expose] noncomputable def childWeightBound (d : ℕ) (γ : ℝ) (h : ℕ) : Fin 3 → ℝ≥0∞ :=
  ![1, ENNReal.ofReal (γ / badConstant d h), ENNReal.ofReal γ]

end AnomalousScaling.Weighted
