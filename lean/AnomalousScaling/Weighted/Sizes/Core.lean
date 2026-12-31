module

public import AnomalousScaling.Weighted.Defs.Decomposition
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration

/-!
# Conditional sizes: the measure-theoretic estimate

The proof of AZ Lemma `l.wt.sizes` (`sections/08-weighted.tex:520-528`). Here `G = 𝒰_w`,
`G' = 𝒰_v` and `L = ℒ_v`: `G ⊆ G'` and `L` is independent of `G`. The conditional bound given
`G` is tested on the sets `A ∈ G`, so the conditional Jensen and Minkowski inequalities of the
source become the Cauchy–Schwarz and Minkowski inequalities on `A`. With `G = ⊥` and `A = Ω` it
is the unconditional bound at the root.
-/

public section

open MeasureTheory ProbabilityTheory
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω : Type*} {G G' L m : MeasurableSpace Ω} {μ : @Measure Ω m} {A : Set Ω}

private theorem sizes_eLpNorm_ofReal {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {r : ℝ}
    (hr : 0 < r) : eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ ω, f ω ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr]) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp only [enorm_eq_self]

private theorem sizes_eLpNorm_const_mul {f : Ω → ℝ≥0∞} (hf : Measurable f) (k : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun ω ↦ k * f ω) (ENNReal.ofReal r) μ = k * eLpNorm f (ENNReal.ofReal r) μ := by
  rw [sizes_eLpNorm_ofReal (hf.const_mul k).aemeasurable hr,
    sizes_eLpNorm_ofReal hf.aemeasurable hr]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_const_mul _ (hf.pow_const r),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Independence on a set of `G`: `∫_A Z = μ(A) E Z` for `L`-measurable `Z`. -/
private theorem sizes_setLIntegral_indep (hG : G ≤ m) (hL : L ≤ m) (hind : Indep L G μ)
    (hA : MeasurableSet[G] A) {Z : Ω → ℝ≥0∞} (hZ : Measurable[L] Z) :
    ∫⁻ ω in A, Z ω ∂μ = μ A * ∫⁻ ω, Z ω ∂μ := by
  have h := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hG hL
    hind.symm ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA) hZ
  rw [lintegral_indicator_const (hG _ hA), one_mul] at h
  rw [← h, ← lintegral_indicator (hG _ hA)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A <;> simp [hω]

/-- One branch: for `α` measurable for `G'` and `L`, and `M` measurable for `L`,
`∫_A (α E[M^{4p} | G']^{1/(4p)})^{2p} ≤ μ(A) ‖α M‖_{4p}^{2p}`. -/
private theorem sizes_branch [IsFiniteMeasure μ] (hGG' : G ≤ G') (hG' : G' ≤ m) (hL : L ≤ m)
    (hind : Indep L G μ) (hA : MeasurableSet[G] A) {α M : Ω → ℝ≥0∞} (hα : Measurable[G'] α)
    (hαL : Measurable[L] α) (hM : Measurable[L] M) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω in A, (α ω * μ⁻[fun x ↦ M x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹) ^ (2 * p) ∂μ ≤
      μ A * eLpNorm (fun ω ↦ α ω * M ω) (ENNReal.ofReal (4 * p)) μ ^ (2 * p) := by
  have h4 : 0 < 4 * p := by positivity
  set Z : Ω → ℝ≥0∞ := fun ω ↦ (α ω * M ω) ^ (4 * p) with hZdef
  have hZ : Measurable[L] Z := (hαL.mul hM).pow_const _
  have hpull : μ⁻[Z | G'] =ᵐ[μ] fun ω ↦ α ω ^ (4 * p) * μ⁻[fun x ↦ M x ^ (4 * p) | G'] ω := by
    have e : Z = fun ω ↦ α ω ^ (4 * p) * M ω ^ (4 * p) :=
      funext fun ω ↦ ENNReal.mul_rpow_of_nonneg _ _ h4.le
    rw [e]
    exact wtCondLExp_mul_of_measurable hG' (hα.pow_const _)
      ((hM.mono hL le_rfl).pow_const _).aemeasurable
  have hroot : ∫⁻ ω in A, (α ω * μ⁻[fun x ↦ M x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹) ^ (2 * p) ∂μ =
      ∫⁻ ω in A, μ⁻[Z | G'] ω ^ (1 / 2 : ℝ) ∂μ := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hpull] with ω hω
    rw [hω, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 2 * p),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul,
      show 4 * p * (1 / 2) = 2 * p by ring,
      show (4 * p)⁻¹ * (2 * p) = 1 / 2 by field_simp; ring]
  have hCS : ∫⁻ ω in A, μ⁻[Z | G'] ω ^ (1 / 2 : ℝ) ∂μ ≤
      (∫⁻ ω in A, μ⁻[Z | G'] ω ∂μ) ^ (1 / 2 : ℝ) * μ A ^ (1 / 2 : ℝ) := by
    have hc : AEMeasurable (fun ω ↦ μ⁻[Z | G'] ω ^ (1 / 2 : ℝ)) (μ.restrict A) :=
      (((measurable_condLExp G' μ Z).mono hG' le_rfl).pow_const _).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict A) Real.HolderConjugate.two_two hc
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simpa only [Pi.mul_apply, mul_one, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul] using h
  rw [hroot]
  refine hCS.trans_eq ?_
  rw [setLIntegral_condLExp hG' μ Z (hGG' _ hA),
    sizes_setLIntegral_indep (hGG'.trans hG') hL hind hA hZ,
    sizes_eLpNorm_ofReal (f := fun ω ↦ α ω * M ω)
      ((hαL.mul hM).mono hL le_rfl).aemeasurable h4,
    ← ENNReal.rpow_mul, show 1 / (4 * p) * (2 * p) = 1 / 2 by field_simp; ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_right_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), add_halves, ENNReal.rpow_one]

/-- Finitely many branches with `∑_b ‖α_b M_b‖_{4p} ≤ 1`. -/
private theorem sizes_sum [IsFiniteMeasure μ] (hGG' : G ≤ G') (hG' : G' ≤ m) (hL : L ≤ m)
    (hind : Indep L G μ) (hA : MeasurableSet[G] A) {n : ℕ} {α M : Fin n → Ω → ℝ≥0∞}
    (hα : ∀ b, Measurable[G'] (α b)) (hαL : ∀ b, Measurable[L] (α b))
    (hM : ∀ b, Measurable[L] (M b)) {p : ℝ} (hp : 1 ≤ p)
    (hnorm : ∑ b, eLpNorm (fun ω ↦ α b ω * M b ω) (ENNReal.ofReal (4 * p)) μ ≤ 1) :
    ∫⁻ ω in A, (∑ b, α b ω * μ⁻[fun x ↦ M b x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹) ^ (2 * p) ∂μ ≤
      μ A := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2 : 0 < 2 * p := by positivity
  set X : Fin n → Ω → ℝ≥0∞ := fun b ω ↦
    α b ω * μ⁻[fun x ↦ M b x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹ with hX
  have hXm : ∀ b, Measurable[m] (X b) := fun b ↦
    ((hα b).mono hG' le_rfl).mul (((measurable_condLExp G' μ _).mono hG' le_rfl).pow_const _)
  have hsum : Measurable[m] fun ω ↦ ∑ b, X b ω := Finset.measurable_fun_sum _ fun b _ ↦ hXm b
  have hmink : eLpNorm (fun ω ↦ ∑ b, X b ω) (ENNReal.ofReal (2 * p)) (μ.restrict A) ≤
      μ A ^ (1 / (2 * p)) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * p) :=
      ENNReal.one_le_ofReal.2 (by linarith only [hp])
    have e : (fun ω ↦ ∑ b, X b ω) = ∑ b, X b := funext fun ω ↦ (Finset.sum_apply _ _ _).symm
    rw [e]
    refine (eLpNorm_sum_le h1).trans ?_
    refine le_trans (b := ∑ b, μ A ^ (1 / (2 * p)) *
      eLpNorm (fun ω ↦ α b ω * M b ω) (ENNReal.ofReal (4 * p)) μ) (Finset.sum_le_sum fun b _ ↦ ?_)
      (by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right' hnorm)
    rw [sizes_eLpNorm_ofReal (hXm b).aemeasurable h2]
    refine (ENNReal.rpow_le_rpow (sizes_branch hGG' hG' hL hind hA (hα b) (hαL b) (hM b) hp0)
      (one_div_nonneg.2 h2.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 h2.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel h2.ne', ENNReal.rpow_one]
  rw [sizes_eLpNorm_ofReal hsum.aemeasurable h2] at hmink
  exact (ENNReal.rpow_le_rpow_iff (one_div_pos.2 h2)).1 hmink

private theorem sizes_max_rpow_two_le (a b : ℝ≥0∞) :
    max a b ^ (2 : ℝ) ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := by
  rcases max_choice a b with h | h <;> rw [h]
  exacts [le_self_add, le_add_self]

variable {Atom : Type*} [Countable Atom] {selectors multipliers : MeasurableSpace Ω}
  {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} {D aStar : ℕ}

/-- `∫_A Ξ_{v,u}² ≤ 7 μ(A)`, if the decompositions satisfy the bounds of Lemma `l.wt.split`. -/
private theorem sizes_childSize [IsFiniteMeasure μ] (hGG' : G ≤ G') (hG' : G' ≤ m)
    (hL : L ≤ m) (hind : Indep L G μ) (hA : MeasurableSet[G] A) (hsel : selectors ≤ G')
    (hselL : selectors ≤ L) (hmul : multipliers ≤ L) {p CX : ℝ} (hp : 1 ≤ p)
    {ρ : ℕ → ℝ≥0∞} {ς t : ℝ≥0∞} {Qbar : Fin 3 → ℝ≥0∞} {Y : Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ a, ChildDecomposition (m := m) μ selectors multipliers countExp error D aStar (Y a))
    (hfree : ∀ a, eLpNorm (E a).free (ENNReal.ofReal (4 * p)) μ ≤ Qbar a * t)
    (hmult : ∀ a, ∑ b, eLpNorm (fun ω ↦ (E a).mult b ω * (E a).selectedProfile CX ρ b ω)
      (ENNReal.ofReal (4 * p)) μ ≤ ς * Qbar a * t) :
    ∫⁻ ω in A, childSize μ G' p CX ρ ς t Qbar E ω ^ (2 : ℝ) ∂μ ≤ 7 * μ A := by
  have h4 : 0 < 4 * p := by linarith only [hp]
  let F (a : Fin 3) (ω : Ω) : ℝ≥0∞ :=
    (Qbar a * t)⁻¹ * μ⁻[fun x ↦ (E a).free x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹
  let H (a : Fin 3) (ω : Ω) : ℝ≥0∞ := ∑ b, (ς * Qbar a * t)⁻¹ * (E a).selectedProfile CX ρ b ω *
    μ⁻[fun x ↦ (E a).mult b x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹
  have hc (Z : Ω → ℝ≥0∞) : Measurable[m] fun ω ↦ μ⁻[Z | G'] ω ^ (4 * p)⁻¹ :=
    ((measurable_condLExp G' μ Z).mono hG' le_rfl).pow_const _
  have hprof (a : Fin 3) (b) : Measurable[selectors] ((E a).selectedProfile CX ρ b) :=
    (E a).measurable_comp_index b fun i ↦ i.profile CX ρ
  have hF (a) : Measurable[m] fun ω ↦ F a ω ^ (2 * p) := ((hc _).const_mul _).pow_const _
  have hH (a) : Measurable[m] fun ω ↦ H a ω ^ (2 * p) :=
    (Finset.measurable_fun_sum _ fun b _ ↦
      (((hprof a b).mono (hsel.trans hG') le_rfl).const_mul _).mul (hc _)).pow_const _
  have hsq (x c : ℝ≥0∞) : ((x / c) ^ p) ^ (2 : ℝ) = (c⁻¹ * x) ^ (2 * p) := by
    rw [← ENNReal.rpow_mul, mul_comm p, div_eq_mul_inv, mul_comm x]
  have hpt (ω : Ω) : childSize μ G' p CX ρ ς t Qbar E ω ^ (2 : ℝ) ≤
      1 + ∑ a, (F a ω ^ (2 * p) + H a ω ^ (2 * p)) := by
    refine (sizes_max_rpow_two_le _ _).trans (add_le_add (ENNReal.one_rpow _).le ?_)
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun a ↦ max
      ((μ⁻[fun x ↦ (E a).free x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹ / (Qbar a * t)) ^ p)
      (((∑ b, (E a).selectedProfile CX ρ b ω *
          μ⁻[fun x ↦ (E a).mult b x ^ (4 * p) | G'] ω ^ (4 * p)⁻¹) / (ς * Qbar a * t)) ^ p)
    rw [ha]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ a))
    refine (sizes_max_rpow_two_le _ _).trans_eq ?_
    simp only [hsq, F, H, Finset.mul_sum, mul_assoc]
  have hFA (a) : ∫⁻ ω in A, F a ω ^ (2 * p) ∂μ ≤ μ A := by
    have hU : Measurable[L] (E a).free := (E a).measurable_free.mono hmul le_rfl
    have h := sizes_sum (μ := μ) hGG' hG' hL hind hA (n := 1)
      (α := fun _ _ ↦ (Qbar a * t)⁻¹) (M := fun _ ↦ (E a).free) (fun _ ↦ measurable_const)
      (fun _ ↦ measurable_const) (fun _ ↦ hU) hp (by
        rw [Fin.sum_univ_one, sizes_eLpNorm_const_mul (hU.mono hL le_rfl) _ h4]
        exact (mul_le_mul' le_rfl (hfree a)).trans (ENNReal.inv_mul_le_one _))
    simpa only [Fin.sum_univ_one] using h
  have hHA (a) : ∫⁻ ω in A, H a ω ^ (2 * p) ∂μ ≤ μ A := by
    have hM (b) : Measurable[L] ((E a).mult b) := ((E a).measurable_mult b).mono hmul le_rfl
    refine sizes_sum (μ := μ) hGG' hG' hL hind hA
      (α := fun b ω ↦ (ς * Qbar a * t)⁻¹ * (E a).selectedProfile CX ρ b ω)
      (M := (E a).mult) (fun b ↦ ((hprof a b).mono hsel le_rfl).const_mul _)
      (fun b ↦ ((hprof a b).mono hselL le_rfl).const_mul _) hM hp ?_
    have e (b) : eLpNorm (fun ω ↦ (ς * Qbar a * t)⁻¹ * (E a).selectedProfile CX ρ b ω *
        (E a).mult b ω) (ENNReal.ofReal (4 * p)) μ = (ς * Qbar a * t)⁻¹ *
        eLpNorm (fun ω ↦ (E a).mult b ω * (E a).selectedProfile CX ρ b ω)
          (ENNReal.ofReal (4 * p)) μ := by
      rw [← sizes_eLpNorm_const_mul (f := fun ω ↦ (E a).mult b ω * (E a).selectedProfile CX ρ b ω)
        (((hM b).mono hL le_rfl).mul ((hprof a b).mono (hsel.trans hG') le_rfl)) _ h4]
      simp only [mul_assoc, mul_comm ((E a).mult b _)]
    simp only [e, ← Finset.mul_sum]
    exact (mul_le_mul' le_rfl (hmult a)).trans (ENNReal.inv_mul_le_one _)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_one,
    lintegral_finsetSum _ fun a _ ↦
      show Measurable[m] fun ω ↦ F a ω ^ (2 * p) + H a ω ^ (2 * p) from (hF a).add (hH a)]
  have h6 : ∑ a, ∫⁻ ω in A, F a ω ^ (2 * p) + H a ω ^ (2 * p) ∂μ ≤ ∑ _a : Fin 3, (μ A + μ A) :=
    Finset.sum_le_sum fun a _ ↦ by
      rw [lintegral_add_left (hF a)]
      exact add_le_add (hFA a) (hHA a)
  refine (add_le_add le_rfl h6).trans_eq ?_
  rw [Fin.sum_univ_three]
  ring

/-- **The estimate of Lemma `l.wt.sizes`** (`08:520-528`): `∫_A Ξ_v² ≤ 8 μ(A)` for `A ∈ G`.
`Y` is the pure factor of `v`, `t = 𝔱(ι)`, `S` is the set of children of `v` (empty at a bottom
window) and `E u a` are the decompositions at the child `u`, with the bounds of Lemma
`l.wt.split`. -/
theorem setLIntegral_windowSize_sq_le [IsProbabilityMeasure μ] (hGG' : G ≤ G') (hG' : G' ≤ m)
    (hL : L ≤ m) (hind : Indep L G μ) (hA : MeasurableSet[G] A) {p CX : ℝ} (hp : 1 ≤ p)
    {ρ : ℕ → ℝ≥0∞} {ς t : ℝ≥0∞} {Qbar : Fin 3 → ℝ≥0∞} {Y : Ω → ℝ≥0∞} (hY : Measurable[L] Y)
    (hYt : eLpNorm Y (ENNReal.ofReal (4 * p)) μ ≤ t) {J : Type*} (S : Finset J)
    {selectors multipliers : J → MeasurableSpace Ω} {countExp : J → Ω → ℝ≥0∞}
    {error : J → Atom × ℕ → Ω → ℝ≥0∞} {Y' : J → Fin 3 → Ω → ℝ≥0∞}
    (E : ∀ u a, ChildDecomposition (m := m) μ (selectors u) (multipliers u) (countExp u)
      (error u) D aStar (Y' u a))
    (hsel : ∀ u ∈ S, selectors u ≤ G') (hselL : ∀ u ∈ S, selectors u ≤ L)
    (hmul : ∀ u ∈ S, multipliers u ≤ L)
    (hfree : ∀ u ∈ S, ∀ a, eLpNorm (E u a).free (ENNReal.ofReal (4 * p)) μ ≤ Qbar a * t)
    (hmult : ∀ u ∈ S, ∀ a,
      ∑ b, eLpNorm (fun ω ↦ (E u a).mult b ω * (E u a).selectedProfile CX ρ b ω)
        (ENNReal.ofReal (4 * p)) μ ≤ ς * Qbar a * t) :
    ∫⁻ ω in A, windowSize μ G' p t Y S (fun u ↦ childSize μ G' p CX ρ ς t Qbar (E u)) ω ^
      (2 : ℝ) ∂μ ≤ 8 * μ A := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2 : 0 < 2 * p := by positivity
  set Ξ : J → Ω → ℝ≥0∞ := fun u ↦ childSize μ G' p CX ρ ς t Qbar (E u) with hΞ
  have hΞm : ∀ u ∈ S, Measurable[m] (Ξ u) := fun u hu ↦
    (measurable_childSize μ (hsel u hu) p CX ρ ς t Qbar (E u)).mono hG' le_rfl
  set c : ℝ≥0∞ := (t ^ p)⁻¹ ^ (2 : ℝ) with hc
  set F : Ω → ℝ≥0∞ := μ⁻[fun x ↦ Y x ^ (2 * p) | G'] with hF
  have hFm : Measurable[m] F := (measurable_condLExp G' μ _).mono hG' le_rfl
  -- the first number
  have hfirst : ∫⁻ ω in A, c * F ω ∂μ ≤ μ A := by
    have hY2 : ∫⁻ ω, Y ω ^ (2 * p) ∂μ ≤ t ^ (2 * p) := by
      have h := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := Y)
        (ENNReal.ofReal_le_ofReal (show 2 * p ≤ 4 * p by linarith only [hp0]))).trans hYt
      rw [sizes_eLpNorm_ofReal (hY.mono hL le_rfl).aemeasurable h2] at h
      have h' := ENNReal.rpow_le_rpow h h2.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel h2.ne', ENNReal.rpow_one] at h'
    rw [lintegral_const_mul _ hFm, hF, setLIntegral_condLExp hG' μ _ (hGG' _ hA),
      sizes_setLIntegral_indep (hGG'.trans hG') hL hind hA (hY.pow_const _)]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hY2)).trans ?_
    rw [mul_left_comm, hc, show t ^ (2 * p) = (t ^ p) ^ (2 : ℝ) by
        rw [← ENNReal.rpow_mul, mul_comm],
      ← ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    exact mul_le_of_le_one_right'
      (ENNReal.rpow_le_one (ENNReal.inv_mul_le_one _) zero_le_two)
  -- the average over the children
  have havg : ∫⁻ ω in A, ((∑ u ∈ S, Ξ u ω) / S.card) ^ (2 : ℝ) ∂μ ≤ 7 * μ A := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    have hn0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
    have hnt : (S.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hpt (ω : Ω) : ((∑ u ∈ S, Ξ u ω) / S.card) ^ (2 : ℝ) ≤
        (S.card : ℝ≥0∞)⁻¹ * ∑ u ∈ S, Ξ u ω ^ (2 : ℝ) := by
      have h := ENNReal.rpow_sum_le_const_mul_sum_rpow S (fun u ↦ Ξ u ω) one_le_two
      rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
      rw [ENNReal.div_rpow_of_nonneg _ _ zero_le_two, ENNReal.rpow_two (S.card : ℝ≥0∞)]
      refine (ENNReal.div_le_div_right h _).trans_eq ?_
      rw [sq, ENNReal.mul_div_mul_left _ _ hn0 hnt, ENNReal.div_eq_inv_mul]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hn0),
      lintegral_finsetSum _ fun u hu ↦ (hΞm u hu).pow_const _]
    refine (mul_le_mul' le_rfl (Finset.sum_le_card_nsmul S _ (7 * μ A) fun u hu ↦
      sizes_childSize hGG' hG' hL hind hA (hsel u hu) (hselL u hu) (hmul u hu) hp (E u)
        (hfree u hu) (hmult u hu))).trans_eq ?_
    rw [nsmul_eq_mul, ENNReal.inv_mul_cancel_left hn0 hnt]
  have hpt (ω : Ω) : windowSize μ G' p t Y S Ξ ω ^ (2 : ℝ) ≤
      c * F ω + ((∑ u ∈ S, Ξ u ω) / S.card) ^ (2 : ℝ) := by
    refine (sizes_max_rpow_two_le _ _).trans_eq (congrArg₂ _ ?_ rfl)
    rw [← hF, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, mul_comm]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (hFm.const_mul c)]
  exact (add_le_add hfirst havg).trans_eq (by ring)

end AnomalousScaling.Weighted
