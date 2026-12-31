module

public import IntermittentField.Exponents.Replacement.Cover.Partition
import Mathlib.Analysis.Calculus.FDeriv.Const
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Block.Defect12.Indicator

/-!
# Splitting `∇η` over the cubes of `𝒯`

The scaling `y = 3^{-i}(x - x₀)` of the cutoff of Lemma 8.3 and the splitting
`∇η = ∑_T b_T` with `b_T ∈ C_c^∞(T)`, `‖b_T‖_∞ ≤ C 3^{-i}`, `‖∇b_T‖_∞ ≤ C 3^{-2i}`
(`sections/08-exponents.tex:107–110`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Set

namespace IntermittentField

variable {d : ℕ}

theorem exreplCutoff_scale (x₀ : Vec d) (i : ℤ) (x : Vec d) :
    exreplCutoff x₀ i x = exreplCutoff 0 0 (((3 : ℝ) ^ i)⁻¹ • (x - x₀)) := by
  have h3 : (0 : ℝ) < 3 ^ i := zpow_pos three_pos i
  simp only [exreplCutoff, ContDiffBump.apply, exreplBump, sub_zero, smul_smul]
  have e1 : (7 / 4 * (3 : ℝ) ^ i) / (5 / 4 * 3 ^ i) =
      7 / 4 * (3 : ℝ) ^ (0 : ℤ) / (5 / 4 * (3 : ℝ) ^ (0 : ℤ)) := by
    field_simp
  have e2 : (5 / 4 * (3 : ℝ) ^ (0 : ℤ))⁻¹ * ((3 : ℝ) ^ i)⁻¹ = (5 / 4 * 3 ^ i)⁻¹ := by
    rw [← mul_inv]; congr 1; simp
  rw [e1, e2]

/-- The gradient of a rescaled function. -/
theorem exreplGrad_scale {g : Vec d → ℝ} (hg : Differentiable ℝ g) (x₀ : Vec d) (s : ℝ)
    (x : Vec d) : exreplGrad (fun x ↦ g (s • (x - x₀))) x = s • exreplGrad g (s • (x - x₀)) := by
  have hφ : HasFDerivAt (fun x : Vec d ↦ s • (x - x₀)) (s • ContinuousLinearMap.id ℝ (Vec d)) x :=
    ((hasFDerivAt_id x).sub_const x₀).const_smul s
  have := ((hg _).hasFDerivAt.comp x hφ).fderiv
  funext j
  change fderiv ℝ (g ∘ fun x ↦ s • (x - x₀)) x (basisVec j) = _
  simp [exreplGrad, this]

/-- The gradient of a smooth function is smooth. -/
theorem exreplGrad_contDiff {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (exreplGrad g) :=
  contDiff_pi.2 fun j ↦ (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const


/-- The gradient of the cutoff vanishes off the shell `5/4 · 3^i ≤ |x - x₀|_∞ ≤ 7/4 · 3^i`. -/
theorem exreplGrad_cutoff_eq_zero_of_not_shell (x₀ : Vec d) (i : ℤ) {x : Vec d}
    (hx : ¬ (5 / 4 * (3 : ℝ) ^ i ≤ ‖x - x₀‖ ∧ ‖x - x₀‖ ≤ 7 / 4 * (3 : ℝ) ^ i)) :
    exreplGrad (exreplCutoff x₀ i) x = 0 := by
  by_cases h : ‖x - x₀‖ < 5 / 4 * (3 : ℝ) ^ i
  · exact exreplGrad_eq_zero Metric.isOpen_ball (fun y hy ↦ exreplCutoff_eq_one x₀ i hy)
      (by rwa [Metric.mem_ball, dist_eq_norm])
  · have h2 : 7 / 4 * (3 : ℝ) ^ i < ‖x - x₀‖ := lt_of_not_ge fun h' ↦ hx ⟨not_lt.1 h, h'⟩
    have hx' : x ∉ tsupport (exreplCutoff x₀ i) := by
      rw [exreplCutoff, (exreplBump x₀ i).tsupport_eq, Metric.mem_closedBall, dist_eq_norm]
      exact not_le.2 h2
    have : exreplCutoff x₀ i =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    funext j
    simp [exreplGrad, this.fderiv_eq]

private theorem exrepl_compact_of_subset_cube {F : Type*} [Zero F] {f : Vec d → F} {c : Vec d} {l : ℤ}
    (h : tsupport f ⊆ cube c l) : HasCompactSupport f :=
  (isCompact_closedBall c ((3 : ℝ) ^ l / 2)).of_isClosed_subset (isClosed_tsupport _)
    (h.trans (by rw [AnomalousScaling.Block.blk_cube_eq_ball]; exact Metric.ball_subset_closedBall))

/-- A reference piece `ρ_k ∇η⁰` is smooth, compactly supported, with bounded value and derivative. -/
private theorem exrepl_ref_bound {ρ : Vec d → ℝ} {c : Vec d} {l : ℤ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsub : tsupport ρ ⊆ cube c l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖ρ y • exreplGrad (exreplCutoff 0 0) y‖ ≤ C ∧
      ‖fderiv ℝ (fun y ↦ ρ y • exreplGrad (exreplCutoff 0 0) y) y‖ ≤ C := by
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ρ y • exreplGrad (exreplCutoff 0 0) y) :=
    hρ.smul (exreplGrad_contDiff (exreplCutoff_contDiff 0 0))
  have hc : HasCompactSupport (fun y ↦ ρ y • exreplGrad (exreplCutoff 0 0) y) :=
    (exrepl_compact_of_subset_cube hsub).smul_right
  obtain ⟨C1, h1⟩ := hB.continuous.bounded_above_of_compact_support hc
  obtain ⟨C2, h2⟩ := (hB.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  exact ⟨max (max C1 C2) 0, le_max_right _ _, fun y ↦
    ⟨(h1 y).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (h2 y).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩


/-- **Splitting of `∇η`** (Lemma 8.3, `sections/08-exponents.tex:107–110`): `∇η = ∑_{T ∈ 𝒯} b_T`
with `b_T ∈ C_c^∞(T; ℝ^d)`, `‖b_T‖_∞ ≤ C 3^{-i}` and `‖∇ b_T‖_∞ ≤ C 3^{-2i}`, `C = C(d)`. -/
theorem exrepl_cutoff_split (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : Vec d) (i : ℤ),
    ∃ b : (Fin d → ℤ) → Vec d → Vec d,
      (∀ x, ∑ k ∈ exreplIdxFin d, b k x = exreplGrad (exreplCutoff x₀ i) x) ∧
      ∀ k ∈ exreplIdxFin d, ContDiff ℝ (⊤ : ℕ∞) (b k) ∧ HasCompactSupport (b k) ∧
        tsupport (b k) ⊆ cube (exreplCentre x₀ i k) (i - 2) ∧
        (∀ x, ‖b k x‖ ≤ C * (3 : ℝ) ^ (-i)) ∧
        ∀ x, ‖fderiv ℝ (b k) x‖ ≤ C * ((3 : ℝ) ^ (-i)) ^ 2 := by
  obtain ⟨ρ, hρ, hsub, -, hsum⟩ := exrepl_exists_partition d
  have hex : ∀ k ∈ exreplIdxFin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖ρ k y • exreplGrad (exreplCutoff 0 0) y‖ ≤ C ∧
      ‖fderiv ℝ (fun y ↦ ρ k y • exreplGrad (exreplCutoff 0 0) y) y‖ ≤ C :=
    fun k hk ↦ exrepl_ref_bound (hρ k) (hsub k hk)
  choose! Ck hCk0 hCk using hex
  refine ⟨∑ k ∈ exreplIdxFin d, Ck k, Finset.sum_nonneg hCk0, fun x₀ i ↦ ?_⟩
  have h3 : (0 : ℝ) < 3 ^ i := zpow_pos three_pos i
  set s : ℝ := ((3 : ℝ) ^ i)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 h3
  have hs3 : s = (3 : ℝ) ^ (-i) := by rw [hs, zpow_neg]
  have hφ : ∀ x : Vec d, HasFDerivAt (fun x : Vec d ↦ s • (x - x₀))
      (s • ContinuousLinearMap.id ℝ (Vec d)) x := fun x ↦
    ((hasFDerivAt_id x).sub_const x₀).const_smul s
  have hφd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d ↦ s • (x - x₀)) :=
    (contDiff_id.sub contDiff_const).const_smul s
  have hGd : ContDiff ℝ (⊤ : ℕ∞) (exreplGrad (exreplCutoff (0 : Vec d) 0)) :=
    exreplGrad_contDiff (exreplCutoff_contDiff (0 : Vec d) 0)
  have hcut : exreplCutoff x₀ i = fun x ↦ exreplCutoff 0 0 (s • (x - x₀)) :=
    funext (exreplCutoff_scale x₀ i)
  have hB : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ρ k y • exreplGrad (exreplCutoff 0 0) y) :=
    fun k ↦ (hρ k).smul hGd
  refine ⟨fun k x ↦ s • (ρ k (s • (x - x₀)) • exreplGrad (exreplCutoff 0 0) (s • (x - x₀))), ?_, ?_⟩
  · intro x
    rw [hcut, exreplGrad_scale ((exreplCutoff_contDiff (0 : Vec d) 0).differentiable (by simp)) x₀ s x,
      ← Finset.smul_sum, ← Finset.sum_smul]
    by_cases hy : 5 / 4 ≤ ‖s • (x - x₀)‖ ∧ ‖s • (x - x₀)‖ ≤ 7 / 4
    · rw [hsum _ hy.1 hy.2, one_smul]
    · rw [exreplGrad_cutoff_eq_zero_of_not_shell 0 0 (by simpa using hy)]; simp
  · intro k hk
    have hts : tsupport (fun x : Vec d ↦ s • (ρ k (s • (x - x₀)) •
        exreplGrad (exreplCutoff 0 0) (s • (x - x₀)))) ⊆ cube (exreplCentre x₀ i k) (i - 2) := by
      refine (tsupport_smul_subset_right (fun _ ↦ s) _).trans ?_
      refine (tsupport_smul_subset_left (fun x ↦ ρ k (s • (x - x₀))) _).trans ?_
      have h1 : tsupport (fun x : Vec d ↦ ρ k (s • (x - x₀))) ⊆
          (fun x : Vec d ↦ s • (x - x₀)) ⁻¹' tsupport (ρ k) :=
        closure_minimal (fun x hx ↦ subset_closure (show s • (x - x₀) ∈ Function.support (ρ k) from hx))
          ((isClosed_tsupport _).preimage hφd.continuous)
      refine h1.trans ?_
      intro x hx
      have h : ‖s • (x - x₀) - exreplCentre 0 0 k‖ < (3 : ℝ) ^ ((0 : ℤ) - 2) / 2 :=
        mem_cube_iff_norm_sub_lt.1 (hsub k hk hx)
      rw [mem_cube_iff_norm_sub_lt]
      have hk3 : s * (3 : ℝ) ^ (i - 3) = (3 : ℝ) ^ ((0 : ℤ) - 3) := by
        rw [hs, ← zpow_neg, ← zpow_add₀ (by norm_num)]; congr 1; ring
      have e : s • (x - x₀) - exreplCentre 0 0 k = s • (x - exreplCentre x₀ i k) := by
        simp only [exreplCentre, zero_add]
        rw [sub_add_eq_sub_sub, smul_sub s (x - x₀), smul_smul, hk3]
      rw [e, norm_smul, Real.norm_of_nonneg hs0.le] at h
      have h2 : (3 : ℝ) ^ (i - 2) = 3 ^ i * 3 ^ ((0 : ℤ) - 2) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1
      have h4 := mul_lt_mul_of_pos_left h h3
      have h5 : (3 : ℝ) ^ i * (s * ‖x - exreplCentre x₀ i k‖) = ‖x - exreplCentre x₀ i k‖ := by
        rw [← mul_assoc, hs, mul_inv_cancel₀ h3.ne', one_mul]
      rw [h5] at h4
      rw [h2]
      linarith
    refine ⟨?_, exrepl_compact_of_subset_cube hts, hts, fun x ↦ ?_, fun x ↦ ?_⟩
    · exact ((hB k).comp hφd).const_smul s
    · calc ‖s • (ρ k (s • (x - x₀)) • exreplGrad (exreplCutoff 0 0) (s • (x - x₀)))‖
          = s * ‖ρ k (s • (x - x₀)) • exreplGrad (exreplCutoff 0 0) (s • (x - x₀))‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]
        _ ≤ s * Ck k := by gcongr; exact (hCk k hk _).1
        _ ≤ (∑ k ∈ exreplIdxFin d, Ck k) * 3 ^ (-i) := by
            rw [← hs3, mul_comm]; gcongr; exact Finset.single_le_sum hCk0 hk
    · have hD := (((((hB k).differentiable (by simp)) (s • (x - x₀))).hasFDerivAt.comp x
        (hφ x)).const_smul s).fderiv
      change fderiv ℝ (fun x ↦ s • (ρ k (s • (x - x₀)) • exreplGrad (exreplCutoff 0 0) (s • (x - x₀)))) x
        = _ at hD
      rw [hD]
      have hL := (hCk k hk (s • (x - x₀))).2
      have hCs : Ck k ≤ ∑ k ∈ exreplIdxFin d, Ck k := Finset.single_le_sum hCk0 hk
      have hid : ‖s • ContinuousLinearMap.id ℝ (Vec d)‖ ≤ s := by
        rw [norm_smul, Real.norm_of_nonneg hs0.le]
        exact mul_le_of_le_one_right hs0.le ContinuousLinearMap.norm_id_le
      calc _ = s * ‖(fderiv ℝ (fun y ↦ ρ k y • exreplGrad (exreplCutoff 0 0) y)
              (s • (x - x₀))).comp ((s • ContinuousLinearMap.id ℝ (Vec d)))‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]
        _ ≤ s * (‖fderiv ℝ (fun y ↦ ρ k y • exreplGrad (exreplCutoff 0 0) y) (s • (x - x₀))‖ *
              ‖s • ContinuousLinearMap.id ℝ (Vec d)‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ s * (Ck k * s) := by gcongr; exact hCk0 k hk
        _ ≤ (∑ k ∈ exreplIdxFin d, Ck k) * ((3 : ℝ) ^ (-i)) ^ 2 := by
            rw [← hs3, sq]
            nlinarith [mul_nonneg hs0.le hs0.le]

end IntermittentField
