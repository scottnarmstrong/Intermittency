module

public import IntermittentField.Inviscid.Negative.Path.Avg
import IntermittentField.Genealogy.Config.Cells

/-!
# The coarse bound for the cell averages of the gradient on a union of cells

`sections/07-inviscid.tex:233-237` (proof of Lemma 7.4). For `W = {x | cellOf n₀ x ∈ T}`, a union of cells of
`𝒞_{n₀}(D)`, and `n ≤ n₀`: `P_n(1_W ∂_i u) = 1_W P_n ∂_i u`, and (e.inv.coarse) on the cells of scale `n` inside `W`
gives `‖P_n(1_W ∂_i u)‖_{L²(D)} ≤ (K B)^{1/2} 3^{-an/2}` when the *local* energy satisfies
`ν ∫_{D ∩ W} |∇u|² ≤ σ̄_0(ν) B`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- A cell of `𝒞_n` lies in a cell of `𝒞_{n'}` for `n ≤ n'`. -/
theorem ivbal_cellOf_mono {m n : ℤ} (h : m ≤ n) {x y : Vec d} (hxy : cellOf m y = cellOf m x) :
    cellOf n y = cellOf n x := by
  induction n, h using Int.leInduction with
  | base => exact hxy
  | succ k _ ih => exact ivneg_cellOf_eq_of_succ (n := k + 1) (by simpa using ih)

/-- `P_n (1_W g) = 1_W P_n g` for `W` a union of cells of scale `n₀ ≥ n`. -/
theorem ivbal_avg_indicator {n n₀ : ℤ} (hn : n ≤ n₀) (T : Set (Fin d → ℤ)) (g : Vec d → ℂ) (x : Vec d) :
    ivneg_avg n ((cellOf n₀ ⁻¹' T).indicator g) x = (cellOf n₀ ⁻¹' T).indicator (ivneg_avg n g) x := by
  have hc : ∀ y ∈ ivneg_cell n x, y ∈ cellOf n₀ ⁻¹' T ↔ x ∈ cellOf n₀ ⁻¹' T := fun y hy ↦ by
    simp only [Set.mem_preimage, ivbal_cellOf_mono hn hy.2]
  by_cases hx : x ∈ cellOf n₀ ⁻¹' T
  · have : ∫ y in ivneg_cell n x, (cellOf n₀ ⁻¹' T).indicator g y = ∫ y in ivneg_cell n x, g y :=
      setIntegral_congr_fun (ivneg_measurableSet_cell n x) fun y hy ↦ Set.indicator_of_mem ((hc y hy).2 hx) _
    rw [Set.indicator_of_mem hx]
    simp only [ivneg_avg, this]
  · have : ∫ y in ivneg_cell n x, (cellOf n₀ ⁻¹' T).indicator g y = 0 := by
      rw [setIntegral_congr_fun (ivneg_measurableSet_cell n x)
        fun y hy ↦ Set.indicator_of_notMem (mt (hc y hy).1 hx) g]
      simp
    rw [Set.indicator_of_notMem hx]
    simp only [ivneg_avg, this, smul_zero]

/-- **(e.inv.coarse) for `P_n(1_W ∂_i u)`**, `n ≤ n₀`, from the local energy `ν ∫_{D ∩ W} |∇u|² ≤ σ̄_0(ν) B`. -/
theorem ivbal_avg_local (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (u : H1Function (cube (0 : Vec d) 0)) (hu : IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0)
    (hK : ivcoarse_K M a ν ω ≠ ⊤) (T : Set (Fin d → ℤ)) {n₀ : ℤ} {B : ℝ}
    (hE : ν.1 * ∫ x in D ∩ cellOf n₀ ⁻¹' T, vecNormSq (u.grad x) ≤
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * B) (i : Fin d) {n : ℤ} (hn : n ≤ n₀) (hn₀ : n₀ ≤ 0) :
    MemLp (ivneg_avg n ((cellOf n₀ ⁻¹' T).indicator fun y ↦ ((u.grad y i : ℝ) : ℂ))) 2 (volume.restrict D) ∧
      Real.sqrt (ivneg_sq (ivneg_avg n ((cellOf n₀ ⁻¹' T).indicator fun y ↦ ((u.grad y i : ℝ) : ℂ)))) ≤
        Real.sqrt ((ivcoarse_K M a ν ω).toReal * B) * ((3 : ℝ) ^ n) ^ (-a / 2) := by
  classical
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hn0 : n ≤ 0 := hn.trans hn₀
  set W := cellOf n₀ ⁻¹' T with hW
  have hWm : MeasurableSet W := gnsplit_measurable_cellOf n₀ (Set.to_countable T).measurableSet
  set E := ∫ x in D ∩ W, vecNormSq (u.grad x) with hEdef
  have hE0 : 0 ≤ E := integral_nonneg fun _ ↦ vecNormSq_nonneg _
  set G : Vec d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (vecNormSq (ivcoarse_projection n u.grad x)) with hG
  set Z := (finite_cellIndex_of_le (d := d) (l := 0) hn0).toFinset with hZ
  set S := Z.filter (fun z ↦ ∃ x ∈ cube (ivcoarse_centre n z) n, x ∈ W) with hS
  have hSZ : ∀ z ∈ S, z ∈ cellIndex d n 0 := fun z hz ↦
    (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hz).1
  have hsubW : ∀ z ∈ S, cube (ivcoarse_centre n z) n ⊆ W := fun z hz y hy ↦ by
    obtain ⟨x, hx, hxW⟩ := (Finset.mem_filter.1 hz).2
    have : cellOf n₀ y = cellOf n₀ x := ivbal_cellOf_mono hn (by rw [cellOf_eq_of_mem hy, cellOf_eq_of_mem hx])
    exact (show cellOf n₀ y ∈ T by rw [this]; exact hxW)
  have hmeas : ∀ z ∈ Z, MeasurableSet (cube (ivcoarse_centre n z) n) := fun z _ ↦
    (cube_isDomain _ n).1.measurableSet
  have hdisj : (Z : Set (Fin d → ℤ)).PairwiseDisjoint fun z ↦ cube (ivcoarse_centre n z) n :=
    fun z _ z' _ h ↦ ivcoarse_cube_disjoint n h
  have hdecomp : ∫⁻ x in D, W.indicator G x = ∫⁻ x in ⋃ z ∈ S, cube (ivcoarse_centre n z) n, G x := by
    rw [ivneg_setLIntegral_cells hn0, lintegral_biUnion_finset hdisj hmeas,
      lintegral_biUnion_finset (hdisj.subset (by exact_mod_cast Finset.filter_subset _ _))
        (fun z hz ↦ hmeas z (Finset.mem_filter.1 hz).1), Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    by_cases hp : ∃ x ∈ cube (ivcoarse_centre n z) n, x ∈ W
    · simp only [hp, ↓reduceIte]
      exact setLIntegral_congr_fun (hmeas z hz) fun y hy ↦
        Set.indicator_of_mem (hsubW z (Finset.mem_filter.2 ⟨hz, hp⟩) hy) _
    · simp only [hp, ↓reduceIte]
      rw [setLIntegral_congr_fun (hmeas z hz) (g := fun _ ↦ 0) fun y hy ↦
        Set.indicator_of_notMem (fun hyW ↦ hp ⟨y, hy, hyW⟩) _]
      simp
  have hb := ivcoarse_bound M a ν ω hn0 u hu S hSZ
  have hsub : (⋃ z ∈ S, cube (ivcoarse_centre n z) n) ⊆ D ∩ W := Set.iUnion₂_subset fun z hz ↦
    Set.subset_inter (ivcoarse_cube_subset hn0 (hSZ z hz)) (hsubW z hz)
  have hI : ∫⁻ x in D ∩ W, ENNReal.ofReal (vecNormSq (u.grad x)) = ENNReal.ofReal E :=
    (ofReal_integral_eq_lintegral_ofReal ((integrableOn_vecNormSq_h1Grad u).mono_set Set.inter_subset_left)
      (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)).symm
  set f : Vec d → ℂ := fun y ↦ ((u.grad y i : ℝ) : ℂ) with hf
  refine ivneg_avg_le_of_coarse (G := W.indicator G) ν.2 (Annealed.sigmaBar _ _).2 hE0 hE hK ?_ ?_
  · rw [hdecomp, ← hI]
    exact hb.trans (mul_le_mul_right (lintegral_mono_set hsub) _)
  · intro x hx
    rw [ivbal_avg_indicator hn, Set.indicator_apply, Set.indicator_apply]
    split_ifs
    · have h : ivneg_avg n f x = ((ivcoarse_projection n u.grad x i : ℝ) : ℂ) :=
        ivneg_avg_ofReal hn0 (fun y ↦ u.grad y i) hx
      rw [h, ivneg_enorm_sq_real]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Finset.single_le_sum (f := fun j ↦ ivcoarse_projection n u.grad x j *
        ivcoarse_projection n u.grad x j) (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      simpa [vecNormSq, vecDot, sq] using this
    · simp

end IntermittentField
