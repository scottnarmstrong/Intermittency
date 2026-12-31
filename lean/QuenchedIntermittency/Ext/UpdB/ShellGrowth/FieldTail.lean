module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldLaplacian
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoisePattern

/-! # The size of the shells

Every configuration gives a bounded Laplacian shell. The J2 observable is at most
`C(d) A (1 + amp)`, and at most `C(d) A` if there is no heavy point in the cube `[-1,1)^d`. For
small `A` and a small intensity of the heavy points this gives the Gaussian tail of (J2). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- Every configuration of the points gives a bounded Laplacian shell. -/
theorem isLaplacianShell_bumpShell {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp) (η : ShotConfig d) :
    IsLaplacianShell (bumpShell A amp η) (shellConst d * (A * (1 + amp))) :=
  isLaplacianShell_clipShell hA hamp (shotField η)

/-- The J2 observable of a clipped shell, in terms of a bound for the clipped noise near the unit
cube. -/
theorem j2Observable_clipShell_le {A : ℝ} (hA : 0 ≤ A) (amp : ℝ) (H : NoiseField d) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x ∈ openCubeSet (originCube d 0), ∀ y, vecNorm (x - y) ≤ 1 / 10 →
      ∀ a b, |clipEntry amp H a b y| ≤ K) :
    ShellField.j2Observable d (clipShell A amp H) ≤ shellConst d * (A * K) := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := kernelMass_nonneg (bumpKernel : Vec d → ℝ)
  have h2 := kernelMass_nonneg (lapKernel : Vec d → ℝ)
  have hAK : 0 ≤ A * K := mul_nonneg hA hK0
  set C := (1 + d : ℝ) ^ 4 * (kernelMass (lapKernel : Vec d → ℝ) * (A * K)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hn (x : ShellField.UnitOpenCubePoint d) := clipShell_norms_le hA amp H hK0 (hK x.1 x.2)
  have a0 : ShellField.unitCubeValueNorm (clipShell A amp H) ≤ C := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro r ⟨_ | x, rfl⟩
    exacts [hC0, (hn x).1]
  have a1 : ShellField.unitCubeDerivNorm (clipShell A amp H) ≤ C := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro r ⟨_ | x, rfl⟩
    exacts [hC0, (hn x).2.1]
  have a2 : ShellField.unitCubeSecondDerivNorm (clipShell A amp H) ≤ C :=
    (ShellField.unitCubeSecondDerivNorm_le_iff _ _).2 ⟨hC0, fun x ↦ (hn x).2.2⟩
  have hs : √(d : ℝ) ≤ 1 + d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hd]⟩
  have b1 := mul_le_mul hs a1 (ShellField.unitCubeDerivNorm_nonneg _) (by positivity)
  have b2 := mul_le_mul_of_nonneg_left a2 hd
  have hP : 0 ≤ (1 + d : ℝ) ^ 5 * (kernelMass (bumpKernel : Vec d → ℝ) * (A * K)) := by positivity
  have hQ : 0 ≤ (1 + d : ℝ) * C := by positivity
  have h6 : shellConst d * (A * K) = A * K +
      8 * ((1 + d : ℝ) ^ 5 * (kernelMass (bumpKernel : Vec d → ℝ) * (A * K))) +
        8 * ((1 + d : ℝ) * C) := by
    rw [shellConst, hC]
    ring
  rw [h6, ShellField.j2Observable]
  linarith only [a0, b1, b2, hP, hQ, hAK]

/-- The points which the noise at `y` sees lie in `[-1,1)^d` if `|y|_∞ < 9/10`. -/
theorem cell_mem_Ico_of_near {y : Vec d} (hy : ∀ i, |y i| < 9 / 10) {c : Fin 2 × (Fin d → ℤ)}
    {u : (Fin d → ℝ) × Mat d} (h : vecNorm (y - (cellPoint c u).2.1) < 1 / 10) (i : Fin d) :
    c.2 i ∈ Finset.Ico (-1) 1 := by
  have h1 := abs_lt.1 (hy i)
  have h3 := abs_lt.1 (((norm_le_pi_norm (y - (cellPoint c u).2.1) i).trans
    (ShellField.norm_vec_le_vecNorm _)).trans_lt h)
  rw [Pi.sub_apply] at h3
  rw [← floor_cellPoint c u i, Finset.mem_Ico, Int.le_floor, Int.floor_lt]
  push_cast
  constructor
  · linarith only [h1.1, h3.2]
  · linarith only [h1.2, h3.1]

/-- The heavy cells which the unit cube sees: those of the cube `[-1,1)^d`. -/
@[expose] def heavyCells (d : ℕ) : Finset (Fin 2 × (Fin d → ℤ)) :=
  {1} ×ˢ Fintype.piFinset fun _ ↦ Finset.Ico (-1) 1

/-- Without heavy points in `[-1,1)^d` the heavy noise vanishes near the unit cube. -/
theorem shotField_heavy_eq_zero {η : ShotConfig d} (hη : ∀ c ∈ heavyCells d, (η c).1 = 0)
    {x y : Vec d} (hx : x ∈ openCubeSet (originCube d 0)) (hy : vecNorm (x - y) ≤ 1 / 10) :
    (shotField η).1 y 1 = 0 := by
  funext a b
  rw [shotField_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun c ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  by_contra hne
  have hc1 : c.1 = 1 := by
    by_contra hc
    exact hne (ite_eq_right hc)
  have hyp := not_le.1 fun h ↦ hne (shotEntry_eq_zero (i := (y, 1, a, b)) h)
  have hcell : c ∈ heavyCells d := by
    refine Finset.mem_product.2 ⟨Finset.mem_singleton.2 hc1, Fintype.mem_piFinset.2
      (cell_mem_Ico_of_near (fun i ↦ abs_lt.2 ?_) hyp)⟩
    have h1 := (mem_openCubeSet_originCube_iff.1 hx) i
    rw [zpow_zero, mul_one, mul_one] at h1
    have h2 := abs_le.1 (((norm_le_pi_norm (x - y) i).trans
      (ShellField.norm_vec_le_vecNorm (x - y))).trans hy)
    rw [Pi.sub_apply] at h2
    constructor
    · linarith only [h1.1, h2.2]
    · linarith only [h1.2, h2.1]
  rw [hη c hcell] at hk
  exact absurd hk (Finset.notMem_empty k)

/-- The J2 observable of the shell for every configuration. -/
theorem j2Observable_bumpShell_le {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp) (η : ShotConfig d) :
    ShellField.j2Observable d (bumpShell A amp η) ≤ shellConst d * (A * (1 + amp)) :=
  j2Observable_clipShell_le hA amp (shotField η) (by linarith only [hamp])
    fun _ _ _ _ a b ↦ abs_clipPair_le hamp _ a b

/-- The J2 observable of the shell without heavy points in `[-1,1)^d`. -/
theorem j2Observable_bumpShell_le_of_light {A : ℝ} (hA : 0 ≤ A) (amp : ℝ) {η : ShotConfig d}
    (hη : ∀ c ∈ heavyCells d, (η c).1 = 0) :
    ShellField.j2Observable d (bumpShell A amp η) ≤ shellConst d * A := by
  have h := j2Observable_clipShell_le hA amp (shotField η) zero_le_one fun x hx y hy a b ↦
    abs_clipPair_le_one amp (shotField_heavy_eq_zero hη hx hy) a b
  rwa [mul_one] at h

/-- The probability of a heavy point in `[-1,1)^d`. -/
theorem shotNoise_heavyCells_le (d : ℕ) (lam₂ : ℝ≥0) :
    shotNoise d lam₂ {η | ∀ c ∈ heavyCells d, (η c).1 = 0}ᶜ ≤ ENNReal.ofReal (3 ^ d * lam₂) := by
  have hm : MeasurableSet {η : ShotConfig d | ∀ c ∈ heavyCells d, (η c).1 = 0} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun c ↦ .iInter fun _ ↦
      (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton 0)
  have hsum : ∑ c ∈ heavyCells d, ((![1, lam₂] c.1 : ℝ≥0) : ℝ) = 2 ^ d * lam₂ := by
    rw [heavyCells, Finset.sum_product]
    simp
  rw [prob_compl_eq_one_sub hm, shotNoise, noise_empty, hsum, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.add_one_le_exp (-(2 ^ d * (lam₂ : ℝ)))
  have h2 : (2 : ℝ) ^ d * lam₂ ≤ 3 ^ d * lam₂ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d) lam₂.2
  linarith only [h1, h2]

/-- The largest amplitude for which (J2) is proved. It depends only on the dimension. -/
@[expose] noncomputable def Amax (d : ℕ) : ℝ := 1 / (2 * shellConst d)

theorem Amax_pos (d : ℕ) : 0 < Amax d := by
  have := one_le_shellConst d
  unfold Amax
  positivity

/-- The Gaussian tail (J2) of the shell. -/
theorem j2_tail_shellLaw {A amp : ℝ} {lam₂ : ℝ≥0} (hA0 : 0 ≤ A) (hA : A ≤ Amax d)
    (hamp : 0 ≤ amp) (hlam : 3 ^ d * (lam₂ : ℝ) ≤ Real.exp (-(1 + amp) ^ 2)) {t : ℝ}
    (ht : 1 ≤ t) :
    (bumpLaw d A amp lam₂).toMeasure {j | t < ShellField.j2Observable d j} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2)) := by
  have hC := one_le_shellConst d
  have hCA : shellConst d * A ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hA (by linarith only [hC])).trans_eq ?_
    rw [Amax]
    field_simp
  have hK : (0 : ℝ) ≤ 1 + amp := by linarith only [hamp]
  have hall (η : ShotConfig d) : ShellField.j2Observable d (bumpShell A amp η) ≤ 1 + amp := by
    refine (j2Observable_bumpShell_le hA0 hamp η).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hK (hCA.trans (by norm_num))
  have hlight (η : ShotConfig d) (hη : ∀ c ∈ heavyCells d, (η c).1 = 0) :
      ShellField.j2Observable d (bumpShell A amp η) ≤ 1 :=
    (j2Observable_bumpShell_le_of_light hA0 amp hη).trans (hCA.trans (by norm_num))
  have hm : MeasurableSet {j : ShellField d | t < ShellField.j2Observable d j} :=
    measurableSet_lt measurable_const (ShellField.j2Observable_measurable d)
  change ((shotNoise d lam₂).map (bumpShell A amp)) _ ≤ _
  rw [Measure.map_apply (measurable_bumpShell A amp) hm]
  by_cases h : 1 + amp ≤ t
  · have hempty : bumpShell A amp ⁻¹' {j : ShellField d | t < ShellField.j2Observable d j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun η hη ↦ absurd ((hall η).trans h) (not_le.2 hη)
    rw [hempty, measure_empty]
    exact zero_le
  · have hsub : bumpShell A amp ⁻¹' {j : ShellField d | t < ShellField.j2Observable d j} ⊆
        {η | ∀ c ∈ heavyCells d, (η c).1 = 0}ᶜ := fun η hη hz ↦
      absurd ((hlight η hz).trans ht) (not_le.2 hη)
    refine (measure_mono hsub).trans ((shotNoise_heavyCells_le d lam₂).trans
      (ENNReal.ofReal_le_ofReal (hlam.trans (Real.exp_le_exp.2 ?_))))
    exact neg_le_neg (pow_le_pow_left₀ (by linarith only [ht]) (not_le.1 h).le 2)

end QuenchedIntermittency.ShellGrowth
