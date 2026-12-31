module

public import AZCondensed.Slopes.BandRowA2.FreshAverage
import AZCondensed.Prelim.DirichletMap.Linearity
import AZCondensed.Prelim.Grid.Cover
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! Estimates for a single factor of the fresh product. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem deletion_cube_margin {x y : Vec d} {m L : ℤ} (hLm : L ≤ m)
    (hy : y ∈ cube x (m - 2)) {u : Vec d} (hu : u ∈ cube y (L - 2)) :
    u ∈ cube x m ∧ ∀ a ∈ frontier (cube x m),
      (3 : ℝ) ^ m / 4 ≤ vecNorm (u - a) := by
  have hp : (3 : ℝ) ^ (m - 2) = 3 ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hL : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h (i : Fin d) : |u i - x i| < (3 : ℝ) ^ m / 9 := by
    have hu' := Prelim.mem_cube_iff_coord.1 hu i
    have hy' := Prelim.mem_cube_iff_coord.1 hy i
    have ht := abs_add_le (u i - y i) (y i - x i)
    rw [sub_add_sub_cancel] at ht
    linarith only [hu', hy', ht, hL, hp]
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  constructor
  · exact Prelim.mem_cube_iff_coord.2 fun i ↦ (h i).trans (by linarith only [hm])
  intro a ha
  have hna : a ∉ cube x m := by
    have hopen : IsOpen (cube x m) := (Model.cube_isDomain x m).1
    rw [hopen.frontier_eq] at ha
    exact ha.2
  rw [Prelim.mem_cube_iff_coord] at hna
  push Not at hna
  obtain ⟨i, hi⟩ := hna
  have ht := abs_add_le (a i - u i) (u i - x i)
  rw [sub_add_sub_cancel, abs_sub_comm (a i) (u i)] at ht
  exact (show (3 : ℝ) ^ m / 4 ≤ |u i - a i| by
    linarith only [ht, hi, h i, hm]).trans
      (PiLp.norm_apply_le (WithLp.toLp 2 (u - a) : EuclideanSpace ℝ (Fin d)) i)

private theorem deletion_zero_solution {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a : CoeffField d} (ha : IsUniformlyElliptic U a) :
    solutionZeroTrace U hU a ha 0 0 = 0 := by
  have h := (DirichletMap.solution_smul_add hU ha 1 0 0 0 0).1
  simp only [one_smul, add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem volumeAverage_oneShellTensor_zero (x : Vec d) (m : ℤ)
    {U : Set (Vec d)} (hU : U ⊆ cube x m) :
    volumeAverageMat U (oneShellTensor x m (ShellField.zero d)) = 0 := by
  ext i k
  let V := cube x m
  have hV : IsOpen V ∧ Bornology.IsBounded V :=
    ⟨(Model.cube_isDomain x m).1, (Model.cube_isDomain x m).2.1⟩
  let f : Vec d → Vec d := fun y ↦ matVecMul (ShellField.zero d y) (Pi.single k 1)
  have hf0 : f = 0 := by
    funext y
    change (0 : Mat d).mulVec (Pi.single k 1) = 0
    exact Matrix.zero_mulVec _
  have hf : MemLp f 2 (volume.restrict V) := hf0.symm ▸ MemLp.zero
  have hzero : hf.toLp f = 0 := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero (E := Vec d) (p := 2)
      (μ := volume.restrict V)] with y h₁ h₂
    rw [h₁, hf0, h₂]
  have hi : ∃ ha : IsUniformlyElliptic V (fun _ ↦ (1 : Mat d)),
      (fun y ↦ oneShellTensor x m (ShellField.zero d) y i k) =
        (fun y ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (solutionZeroTrace V hV _ ha 0 (hf.toLp f))) y i) := by
    unfold oneShellTensor
    exact ⟨_, rfl⟩
  obtain ⟨ha, he⟩ := hi
  rw [hzero, deletion_zero_solution hV ha, map_zero, map_zero] at he
  have hgrad : (fun y ↦ oneShellTensor x m (ShellField.zero d) y i k) =ᵐ[volume.restrict U] 0 := by
    rw [he]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU
      (Lp.coeFn_zero (E := Vec d) (p := 2) (μ := volume.restrict V))] with y hy
    exact congrFun hy i
  simp only [volumeAverageMat, volumeAverage, Matrix.zero_apply]
  simp only [integral_congr_ae hgrad, Pi.zero_apply, integral_zero, mul_zero]

theorem singleton_freshTensor_average (M : ABKModel d) (x y : Vec d) {m L l : ℤ}
    (hl : l ∈ Finset.Ioc L m) (hV : cube y (L - 2) ⊆ cube x m) (j : ShellField d)
    (hdec : ∀ w, freshTensor M x m (m - L).toNat w =ᵐ[volume.restrict (cube x m)]
      (fun z ↦ (sigmaBar M (m - ((m - L).toNat : ℤ)))⁻¹ •
        ∑ k ∈ Finset.Ioc (m - ((m - L).toNat : ℤ)) m, oneShellTensor x m (w k) z)) :
    volumeAverageMat (cube y (L - 2)) (freshTensor M x m (m - L).toNat
      (Function.update (fun _ : ℤ ↦ ShellField.zero d) l j)) =
      (sigmaBar M L)⁻¹ • volumeAverageMat (cube y (L - 2)) (oneShellTensor x m j) := by
  have hg : m - ((m - L).toNat : ℤ) = L := by
    have := Finset.mem_Ioc.1 hl
    omega
  rw [freshTensor_volumeAverage_eq_sum M x m _ _ hV (hdec _), hg]
  congr 1
  rw [Finset.sum_eq_single_of_mem l hl]
  · rw [Function.update_self]
  · intro k _ hkl
    rw [Function.update_of_ne hkl, volumeAverage_oneShellTensor_zero x m hV]

theorem eLpNorm_fresh_factor_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → Mat d} (hF : Measurable F) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (F ω)) (ENNReal.ofReal q) μ ≤
      1 + eLpNorm (fun ω ↦ matrixOperatorNorm (F ω - 1)) (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := by linarith
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hm := ShellField.continuous_matrixOperatorNorm.measurable.comp hF
  calc
    _ ≤ eLpNorm ((fun _ : Ω ↦ (1 : ℝ)) + fun ω ↦ matrixOperatorNorm (F ω - 1))
        (ENNReal.ofReal q) μ := by
      apply eLpNorm_mono_real hm.aestronglyMeasurable
      intro ω
      change ‖matrixOperatorNorm (F ω)‖ ≤ 1 + matrixOperatorNorm (F ω - 1)
      rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      simpa only [Pi.add_apply, matrixOperatorNorm_one] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (F ω) 1
    _ ≤ _ := by
      have h := eLpNorm_add_le (μ := μ) (f := fun _ : Ω ↦ (1 : ℝ))
        (g := fun ω ↦ matrixOperatorNorm (F ω - 1)) hq'
      rw [eLpNorm_const' 1 (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top] at h
      simpa only [measure_univ, ENNReal.one_rpow, mul_one, enorm_one] using h

theorem deletion_single_average (M : ABKModel d) (x y : Vec d) (u v r : ℤ)
    (hv : v ≤ u) (hy : y ∈ cube x (u - 2)) (q : ℝ) (hq : 1 ≤ q) (K γ : ℝ)
    (hreps : ∀ j : ShellField d, Continuous (oneShellTensorAt x u j) ∧
      (∀ᵐ a ∂volume.restrict (cube x u),
        ∀ ha : a ∈ cube x u, oneShellTensorAt x u j ⟨a, ha⟩ = oneShellTensor x u j a))
    (hm : ∀ t : cube x u, Measurable (fun j : ShellField d ↦ oneShellTensorAt x u j t))
    (hqv : ∀ t : cube x u,
      (∀ a ∈ frontier (cube x u), (3 : ℝ) ^ u / 4 ≤ vecNorm (t.1 - a)) →
      eLpNorm (fun ω ↦ matrixOperatorNorm (oneShellTensorAt x u (ω r) t))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (K * Real.sqrt q * (3 : ℝ) ^ (γ * r))) :
    Measurable (fun j : ShellField d ↦ volumeAverageMat (cube y (v - 2)) (oneShellTensor x u j)) ∧
    eLpNorm (fun w : ℤ → ShellField d ↦
      matrixOperatorNorm (volumeAverageMat (cube y (v - 2)) (oneShellTensor x u (w r))))
      (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (((d : ℝ) ^ 2 * K) * Real.sqrt q * (3 : ℝ) ^ (γ * r)) := by
  let U := cube y (v - 2)
  have hU : MeasurableSet U := (Model.cube_isDomain y (v - 2)).1.measurableSet
  have hvol : volume U ≠ 0 := by
    have ht := Prelim.volume_cube_toReal y (v - 2)
    change (volume U).toReal = _ at ht
    exact (ENNReal.toReal_pos_iff.mp (by rw [ht]; positivity)).1.ne'
  have hsub : U ⊆ cube x u := fun _ h ↦ (deletion_cube_margin hv hy h).1
  let B := ENNReal.ofReal (K * Real.sqrt q * (3 : ℝ) ^ (γ * r))
  have hB (t : U) : eLpNorm
      (fun ω ↦ matrixOperatorNorm (oneShellTensorAt x u (ω r) ⟨t.1, hsub t.2⟩))
      (ENNReal.ofReal q) M.P.toMeasure ≤ B :=
    hqv ⟨t.1, hsub t.2⟩ (deletion_cube_margin hv hy t.2).2
  obtain ⟨hM, hQ⟩ := oneShellTensor_average_bound_of_pointwise M x u r hU hsub hvol hreps hm q hq B hB
  refine ⟨hM, hQ.trans_eq ?_⟩
  dsimp only [B]
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end AZCondensed.Slopes
