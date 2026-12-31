module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.LocalStability.Whitney.Patch
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Mathlib.MeasureTheory.Function.Floor
import Algsuperdiff.Section3.Cutoff.Limit

/-!
# The graded patch: the modified fields

AZ Definition 12.1(b), `sections/12-local-stability.tex:30-53`. The interpolation `σ̄_t` of
`l ↦ σ̄_l`, the weights `θ_k(t)`, the modified fields `ã_L` (`patchCoeff`) and `ã_m`
(`patchCoeffFine`) and the defect `Δa = a_L - ã_L` (`patchDefect`). The set `W'` and the scale
`L'` enter through the geometry of `AnomalousScaling.LocalStability.Whitney` (`N'`, `δ`, `𝔯`, `N_δ`, `𝔩`).
The comparators `σ̄_l` are an argument `σbar : ℤ → ℝ`. On the exceptional set of the shell
sequence (`¬ LowerTailGood`, where the cutoff fields are `ν I`) the field is not modified, so
that it is uniformly elliptic on bounded sets for every sample.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `σ̄_t`, the linear interpolation of `l ↦ σ̄_l` between consecutive integers. -/
@[expose] noncomputable def interpDiffusivity (σbar : ℤ → ℝ) (t : ℝ) : ℝ :=
  σbar ⌊t⌋ + (t - ⌊t⌋) * (σbar (⌊t⌋ + 1) - σbar ⌊t⌋)

/-- `θ_k(t) = min {1, (k - t)_+}`. -/
@[expose] noncomputable def patchWeight (k : ℤ) (t : ℝ) : ℝ :=
  min 1 (max ((k : ℝ) - t) 0)

theorem interpDiffusivity_intCast (σbar : ℤ → ℝ) (l : ℤ) :
    interpDiffusivity σbar l = σbar l := by
  simp [interpDiffusivity]

/-- The shells of scales at most `t` are absent. -/
theorem patchWeight_of_le {k : ℤ} {t : ℝ} (h : (k : ℝ) ≤ t) : patchWeight k t = 0 := by
  rw [patchWeight, max_eq_right (by linarith), min_eq_right zero_le_one]

/-- The shells of scales at least `t + 1` are present. -/
theorem patchWeight_of_add_one_le {k : ℤ} {t : ℝ} (h : t + 1 ≤ k) : patchWeight k t = 1 := by
  rw [patchWeight, max_eq_left (by linarith), min_eq_left (by linarith)]

theorem patchWeight_mem_Icc (k : ℤ) (t : ℝ) : patchWeight k t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

/-- `ã_L` of Definition 12.1(b): `σ̄_𝔩 I + ∑_{k ≤ L} θ_k(𝔩) j_k` on the patch `N_δ` (the terms
with `k ≤ 𝔩` vanish) and `a_L` outside. -/
@[expose] noncomputable def patchCoeff (ν : ℝ) (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' L : ℤ)
    (ω : ℤ → ShellField d) : CoeffField d := fun x ↦
  open scoped Classical in
  if Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' then
    interpDiffusivity σbar (localScale W' L' x) • (1 : Mat d) +
      ∑ k ∈ Finset.Ioc ⌊localScale W' L' x⌋ L, patchWeight k (localScale W' L' x) • ω k x
  else coeffField ν L ω x

/-- `ã_m = ã_L + k_m - k_L`. -/
@[expose] noncomputable def patchCoeffFine (ν : ℝ) (σbar : ℤ → ℝ) (W' : Set (Vec d))
    (L' L m : ℤ) (ω : ℤ → ShellField d) : CoeffField d := fun x ↦
  patchCoeff ν σbar W' L' L ω x + (coeffField ν m ω x - coeffField ν L ω x)

/-- `Δa = a_L - ã_L`. -/
@[expose] noncomputable def patchDefect (ν : ℝ) (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' L : ℤ)
    (ω : ℤ → ShellField d) : CoeffField d := fun x ↦
  coeffField ν L ω x - patchCoeff ν σbar W' L' L ω x

variable {ν : ℝ} {σbar : ℤ → ℝ} {W' : Set (Vec d)} {L' L m : ℤ} {ω : ℤ → ShellField d}
  {x : Vec d}

/-- `Δa = a_m - ã_m`. -/
theorem patchDefect_eq_sub_fine :
    patchDefect ν σbar W' L' L ω x =
      coeffField ν m ω x - patchCoeffFine ν σbar W' L' L m ω x := by
  simp only [patchDefect, patchCoeffFine]
  abel

/-- `Δa` vanishes outside the patch `N_δ`. -/
theorem patchDefect_of_notMem (hx : x ∉ patch W' L') :
    patchDefect ν σbar W' L' L ω x = 0 := by
  rw [patchDefect, patchCoeff, ite_eq_right (fun h ↦ hx h.2), sub_self]

/-- `k_m - k_l = ∑_{l < k ≤ m} j_k` off the exceptional set. -/
theorem coeffField_sub_coeffField (hω : Cutoff.LowerTailGood ω) {l : ℤ} (hlm : l ≤ m) :
    coeffField ν m ω x - coeffField ν l ω x = ∑ k ∈ Finset.Ioc l m, ω k x := by
  classical
  simp only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, add_sub_add_left_eq_sub]
  rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hlm,
    Cutoff.finiteShellIncrement_apply]
  rfl

/-- On `N'`: `ã_L = σ̄_{L'} I + k_L - k_{L'}`. -/
theorem patchCoeff_of_mem_nearNeighbourhood (hω : Cutoff.LowerTailGood ω) (hL : L' ≤ L)
    (hx : WithLp.toLp 2 x ∈ nearNeighbourhood W' L') :
    patchCoeff ν σbar W' L' L ω x =
      σbar L' • (1 : Mat d) + (coeffField ν L ω x - coeffField ν L' ω x) := by
  have hr := patchRadius_eq_of_mem_nearNeighbourhood hx
  have hmem : x ∈ patch W' L' := by
    change 0 < patchRadius W' L' x
    rw [hr]
    positivity
  have ht : localScale W' L' x = (L' : ℝ) := by
    rw [localScale, hr, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [patchCoeff, ite_eq_left ⟨hω, hmem⟩, coeffField_sub_coeffField hω hL, ht,
    interpDiffusivity_intCast, Int.floor_intCast]
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [patchWeight_of_add_one_le (by exact_mod_cast (Finset.mem_Ioc.1 hk).1), one_smul]

private theorem vecDot_matVecMul_of_skew {A : Mat d} {c : ℝ} (hA : ∀ i j, A j i = -A i j)
    (ζ : Vec d) : vecDot ζ (matVecMul (c • (1 : Mat d) + A) ζ) = c * vecNormSq ζ := by
  have h0 : vecDot ζ (matVecMul A ζ) = 0 := by
    have h : vecDot ζ (matVecMul A ζ) = -vecDot ζ (matVecMul A ζ) := by
      simp only [vecDot, matVecMul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA i j]
      ring
    linarith
  have h1 : matVecMul (c • (1 : Mat d) + A) ζ = c • ζ + matVecMul A ζ := by
    change (c • (1 : Mat d) + A).mulVec ζ = c • ζ + A.mulVec ζ
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h1]
  change dotProduct ζ (c • ζ + matVecMul A ζ) = c * dotProduct ζ ζ
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  change c * dotProduct ζ ζ + vecDot ζ (matVecMul A ζ) = _
  rw [h0, add_zero]

/-- `a_m - a_l` is antisymmetric. -/
private theorem coeffField_sub_skew (m l : ℤ) (i j : Fin d) :
    (coeffField ν m ω x - coeffField ν l ω x) j i =
      -(coeffField ν m ω x - coeffField ν l ω x) i j := by
  classical
  by_cases hω : Cutoff.LowerTailGood ω
  · have h : ∀ n : ℤ, Cutoff.cutoff n ⟨ω, hω⟩ x j i = -Cutoff.cutoff n ⟨ω, hω⟩ x i j :=
      fun n ↦ congrFun (congrFun (Cutoff.cutoff_skew n ⟨ω, hω⟩ x) i) j
    simp only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply]
    change (ν * (1 : Mat d) j i + Cutoff.cutoff m ⟨ω, hω⟩ x j i) -
        (ν * (1 : Mat d) j i + Cutoff.cutoff l ⟨ω, hω⟩ x j i) =
      -((ν * (1 : Mat d) i j + Cutoff.cutoff m ⟨ω, hω⟩ x i j) -
        (ν * (1 : Mat d) i j + Cutoff.cutoff l ⟨ω, hω⟩ x i j))
    rw [h, h]
    ring
  · simp [coeffField, dite_eq_right hω]

private theorem coeffField_eq_smul_add_skew (l : ℤ) :
    ∃ A : Mat d, (∀ i j, A j i = -A i j) ∧ coeffField ν l ω x = ν • (1 : Mat d) + A := by
  classical
  refine ⟨coeffField ν l ω x - ν • (1 : Mat d), fun i j ↦ ?_, by abel⟩
  by_cases hω : Cutoff.LowerTailGood ω
  · have h : Cutoff.cutoff l ⟨ω, hω⟩ x j i = -Cutoff.cutoff l ⟨ω, hω⟩ x i j :=
      congrFun (congrFun (Cutoff.cutoff_skew l ⟨ω, hω⟩ x) i) j
    simpa only [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, add_sub_cancel_left]
      using h
  · simp [coeffField, dite_eq_right hω]

/-- The symmetric part of `ã_L` is `σ̄_𝔩 I` on the patch and `ν I` outside. -/
theorem vecDot_patchCoeff [Decidable (Cutoff.LowerTailGood ω ∧ x ∈ patch W' L')] (ζ : Vec d) :
    vecDot ζ (matVecMul (patchCoeff ν σbar W' L' L ω x) ζ) =
      (if Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' then
        interpDiffusivity σbar (localScale W' L' x) else ν) * vecNormSq ζ := by
  unfold patchCoeff
  split_ifs
  · refine vecDot_matVecMul_of_skew (fun i j ↦ ?_) ζ
    simp only [Matrix.sum_apply, Matrix.smul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(ω k).skew_entry x, smul_neg]
  · obtain ⟨A, hA, h⟩ := coeffField_eq_smul_add_skew (ν := ν) (ω := ω) (x := x) L
    rw [h]
    exact vecDot_matVecMul_of_skew hA ζ

/-- The symmetric parts of `ã_m` and `ã_L` agree. -/
theorem vecDot_patchCoeffFine (ζ : Vec d) :
    vecDot ζ (matVecMul (patchCoeffFine ν σbar W' L' L m ω x) ζ) =
      vecDot ζ (matVecMul (patchCoeff ν σbar W' L' L ω x) ζ) := by
  have h := vecDot_matVecMul_of_skew (c := 0)
    (coeffField_sub_skew (ν := ν) (ω := ω) (x := x) m L) ζ
  rw [zero_smul, zero_add, zero_mul] at h
  rw [patchCoeffFine, show ∀ A B : Mat d, matVecMul (A + B) ζ = matVecMul A ζ + matVecMul B ζ from
    fun A B ↦ Matrix.add_mulVec A B ζ]
  change dotProduct ζ (_ + _) = _
  rw [dotProduct_add]
  change _ + vecDot ζ (matVecMul (coeffField ν m ω x - coeffField ν L ω x) ζ) = _
  rw [h, add_zero]
  rfl

/-! ### Boundedness, measurability and ellipticity -/

/-- A function of `x` and of `⌊t x⌋` is measurable if it is for each value of the floor. -/
private theorem measurable_comp_floor {α : Type*} [MeasurableSpace α] {t : α → ℝ}
    (ht : Measurable t) {f : ℤ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x ↦ f ⌊t x⌋ x := by
  have h : Measurable fun p : α × ℤ ↦ f p.2 p.1 := measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk (Int.measurable_floor.comp ht))

private theorem measurable_interpDiffusivity (σbar : ℤ → ℝ) :
    Measurable (interpDiffusivity σbar) :=
  measurable_comp_floor measurable_id
    (f := fun n t ↦ σbar n + (t - n) * (σbar (n + 1) - σbar n)) fun n ↦ by fun_prop

private theorem continuous_patchRadius (W' : Set (Vec d)) (L' : ℤ) :
    Continuous (patchRadius W' L') :=
  continuous_const.sub (continuous_const.mul
    ((Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 _)))

private theorem measurable_localScale (W' : Set (Vec d)) (L' : ℤ) :
    Measurable (localScale W' L') :=
  (Real.measurable_log.comp (continuous_patchRadius W' L').measurable).div_const _

/-- The local scale on the patch is at most `L'`. -/
theorem localScale_le (hx : x ∈ patch W' L') : localScale W' L' x ≤ L' := by
  refine (Real.logb_le_iff_le_rpow (by norm_num) hx).2 ?_
  rw [Real.rpow_intCast]
  exact patchRadius_le W' L' x

/-- A finite block of shells below `L` is bounded by the lower tail of the local controls. -/
private theorem abs_sum_patchWeight_le (hω : Cutoff.LowerTailGood ω) {ℓ : ℤ}
    (hx : x ∈ openCubeSet (originCube d ℓ)) (a L : ℤ) (t : ℝ) (i j : Fin d) :
    |∑ k ∈ Finset.Ioc a L, patchWeight k t * ω k x i j| ≤
      ∑' r : ℕ, Cutoff.localCubeControl ℓ (ω (L - r)) := by
  have hinj : Set.InjOn (fun k : ℤ ↦ (L - k).toNat) (Finset.Ioc a L) := by
    intro k hk k' hk' h
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at hk hk' h
    omega
  calc
    _ ≤ ∑ k ∈ Finset.Ioc a L, |patchWeight k t * ω k x i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ioc a L, Cutoff.localCubeControl ℓ (ω (L - ((L - k).toNat : ℤ))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [show L - ((L - k).toNat : ℤ) = k by have := (Finset.mem_Ioc.1 hk).2; omega, abs_mul,
        abs_of_nonneg (patchWeight_mem_Icc k t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (patchWeight_mem_Icc k t).2).trans
        (Cutoff.abs_entry_le_localCubeControl ℓ (ω k) hx i j)
    _ = ∑ r ∈ (Finset.Ioc a L).image (fun k ↦ (L - k).toNat),
          Cutoff.localCubeControl ℓ (ω (L - r)) :=
      (Finset.sum_image (f := fun r : ℕ ↦ Cutoff.localCubeControl ℓ (ω (L - r))) hinj).symm
    _ ≤ _ := (Cutoff.lowerTailGood_summable hω ℓ L).sum_le_tsum _
      fun _ _ ↦ Cutoff.localCubeControl_nonneg _ _

private theorem exists_subset_originCube {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    ∃ ℓ : ℤ, U ⊆ openCubeSet (originCube d ℓ) := by
  obtain ⟨R, hR⟩ := hU.subset_ball (0 : Vec d)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1 : ℝ) < 3)
  refine ⟨n, fun y hy ↦ mem_openCubeSet_originCube_iff.2 fun i ↦ ?_⟩
  have h : |y i| < R := by
    have h1 : ‖y‖ < R := by simpa using hR hy
    exact (norm_le_pi_norm y i).trans_lt h1
  rw [zpow_natCast]
  have h2 := abs_lt.1 h
  constructor <;> linarith [h2.1, h2.2]

/-- The entries of `ã_L` are bounded on bounded sets. -/
private theorem memLp_top_patchCoeff (hν : 0 < ν) (hlo : ∃ c > 0, ∀ l, c ≤ σbar l)
    (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B) {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    (i j : Fin d) :
    MemLp (fun x ↦ patchCoeff ν σbar W' L' L ω x i j) ⊤ (volume.restrict U) := by
  classical
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hout := (coeffField_isUniformlyElliptic hν L ω hU).1 i j
  by_cases hω : Cutoff.LowerTailGood ω
  swap
  · have h : (fun x ↦ patchCoeff ν σbar W' L' L ω x i j) = fun x ↦ coeffField ν L ω x i j := by
      funext x
      rw [patchCoeff, ite_eq_right (fun h : Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' ↦ hω h.1)]
    rwa [h]
  have hP : MeasurableSet (patch W' L') :=
    (isOpen_lt continuous_const (continuous_patchRadius W' L')).measurableSet
  have hfun : (fun x ↦ patchCoeff ν σbar W' L' L ω x i j) = (patch W' L').piecewise
      (fun x ↦ interpDiffusivity σbar (localScale W' L' x) * (1 : Mat d) i j +
        ∑ k ∈ Finset.Ioc ⌊localScale W' L' x⌋ L,
          patchWeight k (localScale W' L' x) * ω k x i j)
      (fun x ↦ coeffField ν L ω x i j) := by
    funext x
    by_cases hx : x ∈ patch W' L'
    · simp only [patchCoeff, ite_eq_left (And.intro hω hx), Set.piecewise_eq_of_mem _ _ _ hx,
        Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    · simp only [patchCoeff, ite_eq_right (fun h : Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' ↦ hx h.2),
        Set.piecewise_eq_of_notMem _ _ _ hx]
  rw [hfun]
  refine MemLp.piecewise hP ?_ (hout.restrict _)
  obtain ⟨ℓ, hℓ⟩ := exists_subset_originCube hU
  obtain ⟨c, hc, hlo⟩ := hlo
  obtain ⟨B, hhi⟩ := hhi
  have ht := measurable_localScale W' L'
  have hmeas : Measurable fun x ↦
      ∑ k ∈ Finset.Ioc ⌊localScale W' L' x⌋ L, patchWeight k (localScale W' L' x) * ω k x i j := by
    refine measurable_comp_floor ht (f := fun n x ↦
      ∑ k ∈ Finset.Ioc n L, patchWeight k (localScale W' L' x) * ω k x i j) fun n ↦ ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hj : Continuous fun y ↦ ω k y i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (ω k).1.1.continuous)
    have hθ : Measurable (patchWeight k) :=
      measurable_const.min ((measurable_const.sub measurable_id).max measurable_const)
    exact (hθ.comp ht).mul hj.measurable
  refine MemLp.of_bound ((((measurable_interpDiffusivity σbar).comp ht).mul_const _).add
    hmeas).aestronglyMeasurable (B + ∑' r : ℕ, Cutoff.localCubeControl ℓ (ω (L - r))) ?_
  refine (ae_restrict_iff' hP).2 (ae_restrict_of_ae_restrict_of_subset hℓ
    (ae_restrict_of_forall_mem (isOpen_openCubeSet _).measurableSet fun x hxc hx ↦ ?_))
  have hL' := localScale_le hx
  have hfl : ⌊localScale W' L' x⌋ ≤ L' := (Int.floor_le_floor hL').trans_eq (Int.floor_intCast _)
  have hs0 : 0 ≤ localScale W' L' x - ⌊localScale W' L' x⌋ := sub_nonneg.2 (Int.floor_le _)
  have hs1 : localScale W' L' x - ⌊localScale W' L' x⌋ ≤ 1 := by
    linarith [Int.lt_floor_add_one (localScale W' L' x)]
  have h1 := hhi ⌊localScale W' L' x⌋ (by omega)
  have h2 := hhi (⌊localScale W' L' x⌋ + 1) (by omega)
  have hσ : |interpDiffusivity σbar (localScale W' L' x)| ≤ B := by
    have h3 := hlo ⌊localScale W' L' x⌋
    have h4 := hlo (⌊localScale W' L' x⌋ + 1)
    unfold interpDiffusivity
    rw [abs_le]
    constructor <;> nlinarith
  have hone : |(1 : Mat d) i j| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  refine (norm_add_le _ _).trans (add_le_add ?_ (abs_sum_patchWeight_le hω hxc _ _ _ i j))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hone).trans hσ

/-- `ã_L` is bounded and uniformly elliptic on bounded sets. -/
theorem isUniformlyElliptic_patchCoeff (hν : 0 < ν) (hlo : ∃ c > 0, ∀ l, c ≤ σbar l)
    (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (patchCoeff ν σbar W' L' L ω) := by
  classical
  refine ⟨memLp_top_patchCoeff hν hlo hhi hU, ?_⟩
  obtain ⟨c, hc, hlo⟩ := hlo
  refine ⟨min c ν, lt_min hc hν, ae_of_all _ fun x ζ ↦ ?_⟩
  rw [vecDot_patchCoeff]
  refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
  split_ifs
  · have hs0 : 0 ≤ localScale W' L' x - ⌊localScale W' L' x⌋ := sub_nonneg.2 (Int.floor_le _)
    have hs1 : localScale W' L' x - ⌊localScale W' L' x⌋ ≤ 1 := by
      linarith [Int.lt_floor_add_one (localScale W' L' x)]
    have h3 := hlo ⌊localScale W' L' x⌋
    have h4 := hlo (⌊localScale W' L' x⌋ + 1)
    refine (min_le_left _ _).trans ?_
    unfold interpDiffusivity
    nlinarith
  · exact min_le_right _ _

/-- `ã_m` is bounded and uniformly elliptic on bounded sets. -/
theorem isUniformlyElliptic_patchCoeffFine (hν : 0 < ν) (hlo : ∃ c > 0, ∀ l, c ≤ σbar l)
    (hhi : ∃ B, ∀ l ≤ L' + 1, σbar l ≤ B) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (patchCoeffFine ν σbar W' L' L m ω) := by
  obtain ⟨h1, lam, hlam, h2⟩ := isUniformlyElliptic_patchCoeff (W' := W') (L := L) (ω := ω)
    hν hlo hhi hU
  refine ⟨fun i j ↦ (h1 i j).add (((coeffField_isUniformlyElliptic hν m ω hU).1 i j).sub
    ((coeffField_isUniformlyElliptic hν L ω hU).1 i j)), lam, hlam, ?_⟩
  filter_upwards [h2] with x hx ζ
  rw [vecDot_patchCoeffFine]
  exact hx ζ

end AnomalousScaling.LocalStability
