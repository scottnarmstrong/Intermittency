module

public import IntermittentField.Inviscid.Negative.Path.Negative
public import IntermittentField.Inviscid.Balance.Rigid.Avg
public import IntermittentField.Frozen.Defs.gradMatrix
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Inviscid.Balance.Flux.Pairing
import IntermittentField.Inviscid.PreA.Affine
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Inviscid.Cells.Mean
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Step 1 of the proof of Remark 3.3, pathwise: `(e.inv.negative)` on the cells of `A_*`

`sections/07-inviscid.tex:291-292`. For the affine solution `u = u^ν_0[ξ]`, `F = ∇u`, `0 < s < 1`, `a < 2s` and
`n ≤ -2`: `‖𝟙_{A_*}(F - P_n F)‖_{H^{-s}} ≤ C 3^{(s-a/2)n} K_{a,ν}^{1/2} R_ν |ξ|`, with the `H^{-s}` norm on SS's
Bessel carrier. `A_* = □_{-2}` is the cell `{cellOf (-2) = 0}` of `𝒞_{-2}(D)` (up to the null set of its boundary), so
`P_n(𝟙_{A_*}F) = 𝟙_{A_*}P_n F` for `n ≤ -2` (`ivbal_avg_indicator`), the coarse bound of `P_n(𝟙_{A_*}F)` is
`ivbal_avg_local`, and the telescope is `ivneg_negative_abstract`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- `A_* = □_{-2}` lies in the cell `{cellOf (-2) = 0}`. -/
theorem cnlim_cube_subset_cell : cube (0 : Vec d) (-2) ⊆ cellOf (-2) ⁻¹' {0} := by
  intro x hx
  rw [TwoLevel.chain_cube_eq_pi] at hx
  refine Set.mem_singleton_iff.2 (funext fun i ↦ ?_)
  have h1 := hx i (Set.mem_univ i)
  have h4 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
  simp only [Set.mem_Ioo, h4, Pi.zero_apply] at h1
  simp only [cellOf, round_eq_iff, h4]
  simp only [Pi.zero_apply, Int.cast_zero]
  constructor <;> linarith [h1.1, h1.2]

/-- The cell `{cellOf (-2) = 0}` differs from `A_*` by a null set. -/
theorem cnlim_cell_sdiff_null :
    volume (cellOf (-2) ⁻¹' {0} \ cube (0 : Vec d) (-2)) = 0 := by
  have hsub : cellOf (-2) ⁻¹' {0} \ cube (0 : Vec d) (-2) ⊆ ⋃ i : Fin d, {x : Vec d | x i = -(1 / 18)} := by
    rintro x ⟨hx, hx'⟩
    rw [TwoLevel.chain_cube_eq_pi] at hx'
    simp only [Set.mem_univ_pi, not_forall, Set.mem_Ioo, not_and_or, not_lt] at hx'
    obtain ⟨i, hi⟩ := hx'
    have h4 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
    have hx1 : x i ∈ Set.Ico (-(1 / 18) : ℝ) (1 / 18) := by
      have := congrFun (Set.mem_singleton_iff.1 hx) i
      simp only [cellOf, round_eq_iff, h4] at this
      simp only [Pi.zero_apply, Int.cast_zero] at this
      constructor <;> linarith [this.1, this.2]
    simp only [h4, Pi.zero_apply] at hi
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rcases hi with hi | hi
    · simp only [Set.mem_ofPred_eq]; linarith [hx1.1]
    · linarith [hx1.2]
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have : {x : Vec d | x i = -(1 / 18)} = Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) i ({-(1 / 18 : ℝ)} : Set ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hj : j = i
    · subst hj; simpa using h
    · simp [Function.update_of_ne hj]
  rw [this, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- **(e.inv.negative) on `A_*`** (07:291-292), pathwise. -/
theorem cnlim_negative [NeZero d] {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d),
      ivcoarse_K M a ν ω ≠ ⊤ → ∀ (u : H1Function D),
      IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0 →
      u.grad =ᵐ[volume.restrict D] solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0 →
      ∀ (i : Fin d) {n : ℤ}, n ≤ -2 →
        HasSobolevNormLE (-s)
          (Set.indicator (cube (0 : Vec d) (-2)) fun x ↦ u.grad x i - ivcoarse_projection n u.grad x i)
          (C * (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω * vecNorm ξ) *
            ((3 : ℝ) ^ n) ^ (s - a / 2)) := by
  classical
  obtain ⟨C, hC, h⟩ := ivneg_negative_abstract (d := d) hs hs1 ha
  refine ⟨C, hC, fun M ν ω ξ hK u hu hae i n hn ↦ ?_⟩
  have hn0 : n ≤ 0 := by omega
  set W : Set (Vec d) := cellOf (-2) ⁻¹' {0} with hW
  have hWm : MeasurableSet W := gnsplit_measurable_cellOf (-2) (Set.to_countable {0}).measurableSet
  -- the energy on `D ∩ W` is at most the energy on `D`
  obtain ⟨-, hE⟩ := ivpre_energy M ν ω ξ
  have hE' : ν.1 * ∫ x in D ∩ W, vecNormSq (u.grad x) ≤
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * (ivpre_R M ν ω ^ 2 * vecNormSq ξ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrableOn_vecNormSq_h1Grad u)
      (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _) (Filter.Eventually.of_forall Set.inter_subset_left))
      ν.2.le) (le_of_eq_of_le ?_ (hE.trans_eq (by ring)))
    congr 1
    exact integral_congr_ae (hae.mono fun x hx ↦ congrArg vecNormSq hx)
  set g : Vec d → ℝ := fun y ↦ u.grad y i with hg
  set F : Vec d → ℝ := W.indicator g with hF
  have hFc : (fun y ↦ (F y : ℂ)) = W.indicator fun y ↦ ((u.grad y i : ℝ) : ℂ) := by
    funext y; by_cases hy : y ∈ W <;> simp [hF, hg, hy]
  have hloc := fun {m : ℤ} (hm : m ≤ -2) ↦ ivbal_avg_local M a ν ω u hu hK {0} hE' i hm (by norm_num : (-2 : ℤ) ≤ 0)
  have hFm : MemLp F 2 (volume.restrict D) := (u.gradMemL2 i).indicator hWm
  have key := h (F := F) (A := Real.sqrt ((ivcoarse_K M a ν ω).toReal * (ivpre_R M ν ω ^ 2 * vecNormSq ξ)))
    (n₀ := n) (Real.sqrt_nonneg _) hn0 hFm
    (fun m hm ↦ by rw [hFc]; exact (hloc (hm.trans hn)).1)
    (fun m hm ↦ by rw [hFc]; exact (hloc (hm.trans hn)).2)
  have hR := ivpre_one_le_R M ν ω
  have hroot : Real.sqrt ((ivcoarse_K M a ν ω).toReal * (ivpre_R M ν ω ^ 2 * vecNormSq ξ)) =
      Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω * vecNorm ξ := by
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by linarith), ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (by unfold vecNorm; positivity)]
    ring
  rw [hroot] at key
  refine ivflux_hasSobolevNormLE_congr key ?_
  -- a.e. identification of the two functions
  have hproj : ∀ x ∈ D, ivneg_avg n (fun y ↦ (F y : ℂ)) x =
      W.indicator (fun y ↦ ((ivcoarse_projection n u.grad y i : ℝ) : ℂ)) x := fun x hx ↦ by
    rw [hFc, ivbal_avg_indicator hn, Set.indicator_apply, Set.indicator_apply]
    simp only [ivneg_avg_ofReal hn0 (fun y ↦ u.grad y i) hx]
    rfl
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 cnlim_cell_sdiff_null] with x hx
  by_cases hA : x ∈ cube (0 : Vec d) (-2)
  · have hxD := ivcells_cube_two_subset hA
    have hxW : x ∈ W := cnlim_cube_subset_cell hA
    rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hA, hproj x hxD, Set.indicator_of_mem hxW,
      Complex.ofReal_re, hF, Set.indicator_of_mem hxW]
  · by_cases hD : x ∈ D
    · have hxW : x ∉ W := fun h ↦ hx ⟨h, hA⟩
      rw [Set.indicator_of_mem hD, Set.indicator_of_notMem hA, hproj x hD, Set.indicator_of_notMem hxW,
        hF, Set.indicator_of_notMem hxW]
      simp
    · rw [Set.indicator_of_notMem hD, Set.indicator_of_notMem hA]


/-- Column `k` of `J^ν_0`: `∇u^ν_0[e_k]`. -/
@[expose] noncomputable def cnlim_col [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (k : Fin d) :
    Vec d → Vec d := fun y i ↦ gradMatrix ν.2 0 ω y i k

/-- `P_n` only sees a function through its class in `L¹(D)`. -/
theorem cnlim_proj_congr {f g : Vec d → Vec d} (h : f =ᵐ[volume.restrict D] g) {n : ℤ} (hn : n ≤ 0)
    {x : Vec d} (hx : x ∈ D) : ivcoarse_projection n f x = ivcoarse_projection n g x := by
  have hsub := ivcoarse_cube_subset hn (gndesc_cellOf_mem hn hx)
  funext i
  simp only [ivcoarse_projection, volumeAverageVec, volumeAverage]
  congr 1
  have hm := (cube_isDomain (ivcoarse_centre n (cellOf n x)) n).1.measurableSet
  refine setIntegral_congr_ae hm ?_
  filter_upwards [(ae_restrict_iff' hm).1 (ae_restrict_of_ae_restrict_of_subset hsub h)] with y hy hyQ
  rw [hy hyQ]

/-- **(e.inv.negative) on `A_*`, for the columns of `J^ν_0`.** -/
theorem cnlim_negative_col [NeZero d] {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : a < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (k : Fin d),
      ivcoarse_K M a ν ω ≠ ⊤ → ∀ (i : Fin d) {n : ℤ}, n ≤ -2 →
        HasSobolevNormLE (-s)
          (Set.indicator (cube (0 : Vec d) (-2)) fun x ↦ cnlim_col ν ω k x i - ivcoarse_projection n (cnlim_col ν ω k) x i)
          (C * (Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω) * ((3 : ℝ) ^ n) ^ (s - a / 2)) := by
  obtain ⟨C, hC, h⟩ := cnlim_negative (d := d) hs hs1 ha
  refine ⟨C, hC, fun M ν ω k hK i n hn ↦ ?_⟩
  obtain ⟨u, w, hu, -, -, -, hae⟩ := ivneg_affine_solution ν ω (Pi.single k 1)
  have key := h M ν ω (Pi.single k 1) hK u hu hae i hn
  have h1 : vecNorm (Pi.single k 1 : Vec d) = 1 := by
    simp [vecNorm]
  rw [h1, mul_one] at key
  refine ivflux_hasSobolevNormLE_congr key ?_
  have hD := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  filter_upwards [(ae_restrict_iff' hD).1 hae] with x hx
  by_cases hA : x ∈ cube (0 : Vec d) (-2)
  · have hxD := ivcells_cube_two_subset hA
    simp only [Set.indicator_of_mem hA]
    rw [cnlim_proj_congr hae (by omega : n ≤ 0) hxD, hx hxD]
    rfl
  · simp [Set.indicator_of_notMem hA]

end IntermittentField
