module

public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import AnomalousScaling.Model.Core.Facts
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepAssembly
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderProducer

/-!
# Summing the excesses along concentric cubes

The first assertion of AZ Lemma `l.two.chain`(a), sections/09-two-levels.tex:119–121, proof
`09:147-157`. The functions `v_l` are harmonic in the classical sense (Mathlib's `HarmonicOnNhd`,
read through the identification `toEuc` of `Vec d` with Euclidean space). The right side carries
the norm `‖F - v_l‖` in `ℝ≥0∞`, so that it is infinite if `v_l ∉ L²(V_l)`;
`exists_cube_chain_bound_real` is the real-valued form for `F - v_l ∈ L²(V_l)`.

The interior decay of harmonic functions is ABK26's, with exponent `1/2` instead of `1`.
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Concentric cubes are nested. -/
theorem chainA_cube_subset (z : Vec d) {k l : ℤ} (h : k ≤ l) : cube z k ⊆ cube z l := by
  refine Set.vadd_set_mono fun w hw ↦ ?_
  rw [mem_openCubeSet_originCube_iff] at hw ⊢
  have h3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ l := zpow_le_zpow_right₀ (by norm_num) h
  exact fun i ↦ ⟨by linarith only [h3, (hw i).1], by linarith only [h3, (hw i).2]⟩

theorem chainA_affineExcess_cube [NeZero d] (z : Vec d) (l : ℤ) (u : Vec d → ℝ) :
    affineExcess (cube z l) u = affineExcessScaled l (cube z l) u := by
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ l := (zpow_pos three_pos _).le
  rw [affineExcess, affineExcessScaled, chain_volume_cube,
    Real.rpow_neg (pow_nonneg h3 _), Real.pow_rpow_inv_natCast h3 (NeZero.ne d), zpow_neg]

/-- Interior decay of the excess of a harmonic function (`09:147`). -/
private theorem chainA_harmonic_decay [NeZero d] (z : Vec d) (n : ℤ) {k : ℕ} (hk : 3 ≤ k)
    {v : Vec d → ℝ} (hharm : HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube z n))
    (hv : MemLp v 2 (volume.restrict (cube z n))) :
    affineExcessScaled (n - k) (cube z (n - k)) v ≤
      taylorContractionConst d * schauderWindowConst d * windowRatioConst d 2 *
        Real.sqrt ((3 : ℝ) ^ (-(k : ℤ))) * affineExcessScaled n (cube z n) v := by
  have hd : d ≠ 0 := NeZero.ne d
  -- a large ambient cube, in which the windows centred at `z` are not truncated
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * ‖z‖ + (3 : ℝ) ^ n) (by norm_num : (1 : ℝ) < 3)
  set m : ℤ := max (n + 1) N with hm
  have hsub : cube z n ⊆ openCubeSet (originCube d m) := by
    intro w hw
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hw
    rw [mem_openCubeSet_originCube_iff]
    intro i
    have h1 := hw i
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at h1
    have h2 := abs_le.1 ((Real.norm_eq_abs (z i)).symm.trans_le (norm_le_pi_norm z i))
    have h3 : (3 : ℝ) ^ N ≤ (3 : ℝ) ^ m := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, hN]
  have hW (j : ℤ) (hj : j ≤ n) : truncatedWindow z m j = cube z j :=
    Set.inter_eq_left.2 ((chainA_cube_subset z hj).trans hsub)
  have hz : z ∈ openCubeSet (originCube d m) := by
    refine hsub (Set.mem_vadd_set_iff_neg_vadd_mem.2 ?_)
    rw [vadd_eq_add, neg_add_cancel, mem_openCubeSet_originCube_iff]
    intro i
    have h3 : 0 < (3 : ℝ) ^ n := zpow_pos three_pos _
    simp only [Pi.zero_apply]
    exact ⟨by linarith only [h3], by linarith only [h3]⟩
  have hv2 : MemLp v 2 (volume.restrict (truncatedWindow z m (n - 2))) := by
    rw [hW _ (by lia)]
    exact hv.mono_measure (Measure.restrict_mono (chainA_cube_subset z (by lia)) le_rfl)
  obtain ⟨K, hK, hint, hgrad, hhol, hsch⟩ := exists_gradientHolder_interior hd (n := n)
    (v := v) hz (by lia)
    ((chainA_cube_subset z (by lia : n - 2 ≤ n)).trans hsub)
    (by
      rw [hW _ (by lia)]
      exact hharm.mono (Set.image_mono (chainA_cube_subset z (by lia))))
    (fun c g ↦ (hv2.sub (memLp_affineEval_truncatedWindow z c g)).integrable_sq)
  have hvn : MemLp v 2 (volume.restrict (truncatedWindow z m n)) := by rwa [hW n le_rfl]
  have h := excessDecay_oneStep_triangle_of_schauder hd hk hz (by lia : n - 1 ≤ m)
    (u := v) (v := v) hvn hvn hK (schauderWindowConst_nonneg d) hint hgrad hhol hsch
  have h0 : normalizedL2On (truncatedWindow z m (n - 2)) (fun y ↦ v y - v y) = 0 := by
    simp [normalizedL2On, volumeAverage]
  rw [h0, hW _ (by lia), hW n le_rfl, chainA_affineExcess_cube, chainA_affineExcess_cube,
    ← Real.sqrt_eq_rpow] at h
  simpa only [mul_zero, add_zero] using h

private theorem chainA_dist_le (z : Vec d) (n : ℤ) (k : ℕ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube z n))) :
    normalizedL2On (cube z (n - k)) f ≤
      Real.sqrt (((3 : ℝ) ^ k) ^ d) * normalizedL2On (cube z n) f := by
  have hpos (l : ℤ) : 0 < (volume (cube z l)).toReal := by
    rw [chain_volume_cube]
    exact pow_pos (zpow_pos three_pos _) _
  refine (normalizedL2On_le_of_subset (chainA_cube_subset z (by lia)) (hpos n) (hpos _)
    hf.integrable_sq).trans_eq ?_
  rw [chain_volume_cube, chain_volume_cube, ← div_pow,
    ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), sub_sub_cancel, zpow_natCast]

/-- One step of the iteration (`09:150-152`): the excess of `F` on `V_{n-k}` through the harmonic
function `v` on `V_n`. -/
private theorem chainA_step [NeZero d] (z : Vec d) (n : ℤ) {k : ℕ} (hk : 3 ≤ k)
    {F v : Vec d → ℝ} (hharm : HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube z n))
    (hF : MemLp F 2 (volume.restrict (cube z n)))
    (hFv : MemLp (fun x ↦ F x - v x) 2 (volume.restrict (cube z n))) :
    let θ := taylorContractionConst d * schauderWindowConst d * windowRatioConst d 2 *
      Real.sqrt ((3 : ℝ) ^ (-(k : ℤ)))
    affineExcessScaled (n - k) (cube z (n - k)) F ≤
      θ * affineExcessScaled n (cube z n) F +
        (θ + (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d)) *
          ((3 : ℝ) ^ (-n) * normalizedL2On (cube z n) (fun x ↦ F x - v x)) := by
  intro θ
  have hθ : 0 ≤ θ := mul_nonneg (mul_nonneg (mul_nonneg (taylorContractionConst_nonneg d)
    (schauderWindowConst_nonneg d)) (windowRatioConst_nonneg d 2)) (Real.sqrt_nonneg _)
  have hv : MemLp v 2 (volume.restrict (cube z n)) := by
    have h : MemLp (fun x ↦ F x - (F x - v x)) 2 (volume.restrict (cube z n)) := hF.sub hFv
    simpa only [sub_sub_cancel] using h
  -- the triangle inequality for the excess on a cube
  have htri (l : ℤ) {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube z l)))
      (hg : MemLp g 2 (volume.restrict (cube z l))) :
      affineExcessScaled l (cube z l) f ≤ affineExcessScaled l (cube z l) g +
        (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) (fun x ↦ f x - g x) := by
    have h := affineExcessRaw_add_le_of_memLp (W := cube z l) (u := g)
      (w := fun x ↦ f x - g x) hg (hf.sub hg) fun c ξ ↦ by
        have : IsFiniteMeasure (volume.restrict (cube z l)) :=
          isFiniteMeasure_restrict.2 (volume_cube_lt_top z l).ne
        obtain ⟨B, hB⟩ := (isBox_cube z l).isBounded.isCompact_closure.exists_bound_of_continuousOn
          (f := affineEval c ξ) (Continuous.continuousOn (by unfold affineEval vecDot; fun_prop))
        exact MemLp.of_bound (Continuous.aestronglyMeasurable
          (by unfold affineEval vecDot; fun_prop)) B
          (ae_restrict_of_forall_mem (measurableSet_cube z l) fun x hx ↦ hB x (subset_closure hx))
    simp only [add_sub_cancel] at h
    unfold affineExcessScaled
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (zpow_pos three_pos _).le
  have hsub : cube z (n - k) ⊆ cube z n := chainA_cube_subset z (by lia)
  have h1 := htri (n - k) (hF.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hv.mono_measure (Measure.restrict_mono hsub le_rfl))
  have h2 := chainA_harmonic_decay z n hk hharm hv
  have h3 := htri n hv hF
  have hsymm : normalizedL2On (cube z n) (fun x ↦ v x - F x) =
      normalizedL2On (cube z n) (fun x ↦ F x - v x) := by
    simp only [normalizedL2On, sub_sq_comm]
  rw [hsymm] at h3
  have h4 : (3 : ℝ) ^ (-(n - k)) * normalizedL2On (cube z (n - k)) (fun x ↦ F x - v x) ≤
      (3 : ℝ) ^ k * Real.sqrt (((3 : ℝ) ^ k) ^ d) *
        ((3 : ℝ) ^ (-n) * normalizedL2On (cube z n) (fun x ↦ F x - v x)) := by
    have hpow : (3 : ℝ) ^ (-(n - k)) = (3 : ℝ) ^ k * (3 : ℝ) ^ (-n) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      ring
    rw [hpow]
    refine (mul_le_mul_of_nonneg_left (chainA_dist_le z n k hFv)
      (mul_nonneg (pow_nonneg three_pos.le _) (zpow_pos three_pos _).le)).trans_eq ?_
    ring
  have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 hθ)
  linarith only [h1, h4, h5]

/-- The real-valued form of the first assertion of AZ Lemma `l.two.chain`(a), for
`F - v_l ∈ L²(V_l)`. -/
theorem exists_cube_chain_bound_real (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Vec d) (l₀ l₁ : ℤ) (hlt : l₀ < l₁) (F : Vec d → ℝ)
      (hF : MemLp F 2 (volume.restrict (cube z l₁))) (v : ℤ → Vec d → ℝ),
      (∀ l ∈ Finset.Ioc l₀ l₁, HarmonicOnNhd (v l ∘ toEuc.symm) (toEuc '' cube z l)) →
      (∀ l ∈ Finset.Ioc l₀ l₁, MemLp (fun x ↦ F x - v l x) 2 (volume.restrict (cube z l))) →
      ∑ l ∈ Finset.Icc l₀ l₁, affineExcessScaled l (cube z l) F +
          vecNorm (affineSlope (cube z l₀) (isBox_cube z l₀).affineDomain
              ((hF.mono_measure (Measure.restrict_mono (chainA_cube_subset z hlt.le)
                le_rfl)).toLp F) -
            affineSlope (cube z l₁) (isBox_cube z l₁).affineDomain (hF.toLp F)) ≤
        C * (affineExcessScaled l₁ (cube z l₁) F +
          ∑ l ∈ Finset.Ioc l₀ l₁,
            (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) (fun x ↦ F x - v l x)) := by
  -- the step `t` of the iteration, with contraction factor at most `1/4`
  set D := taylorContractionConst d * schauderWindowConst d * windowRatioConst d 2 with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (taylorContractionConst_nonneg d)
    (schauderWindowConst_nonneg d)) (windowRatioConst_nonneg d 2)
  obtain ⟨t, ht, htD⟩ : ∃ t : ℕ, 3 ≤ t ∧ D * Real.sqrt ((3 : ℝ) ^ (-(t : ℤ))) ≤ 1 / 4 := by
    set ε : ℝ := (4 * (D + 1))⁻¹ with hε
    have hε0 : 0 < ε := inv_pos.2 (by linarith only [hD0])
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos hε0 2) (by norm_num : (1 / 3 : ℝ) < 1)
    refine ⟨max 3 N, le_max_left _ _, ?_⟩
    have h1 : (3 : ℝ) ^ (-((max 3 N : ℕ) : ℤ)) ≤ ε ^ 2 := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_eq_one_div]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans hN.le
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq hε0.le] at h2
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2 (Real.sqrt_nonneg _)
      (add_nonneg hD0 zero_le_one)).trans_eq ?_
    rw [hε]
    field_simp
  set M : ℝ := (3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d) with hM
  set S' : ℝ := 42 * Real.sqrt (12 ^ d) with hS'
  have hM0 : 0 ≤ M := mul_nonneg (pow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ S' := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  set A : ℝ := 4 / 3 * (1 / 4 + M + t * M) with hA
  have hA0 : 0 ≤ A := mul_nonneg (by norm_num) (add_nonneg (add_nonneg (by norm_num) hM0)
    (mul_nonneg (Nat.cast_nonneg _) hM0))
  refine ⟨1 + (1 + S') * A, le_add_of_nonneg_right (mul_nonneg (by linarith only [hS0]) hA0),
    fun z l₀ l₁ hlt F hF v hharm hFv ↦ ?_⟩
  set E : ℤ → ℝ := fun l ↦ affineExcessScaled l (cube z l) F with hE
  set δ : ℤ → ℝ := fun l ↦
    (3 : ℝ) ^ (-l) * normalizedL2On (cube z l) (fun x ↦ F x - v l x) with hδ
  have hE0 (l : ℤ) : 0 ≤ E l :=
    mul_nonneg (zpow_pos three_pos _).le (affineExcessRaw_nonneg _ _)
  have hδ0 (l : ℤ) : 0 ≤ δ l := mul_nonneg (zpow_pos three_pos _).le (normalizedL2On_nonneg _ _)
  have hFl {l : ℤ} (hl : l ≤ l₁) : MemLp F 2 (volume.restrict (cube z l)) :=
    hF.mono_measure (Measure.restrict_mono (chainA_cube_subset z hl) le_rfl)
  set T := ∑ l ∈ Finset.Icc l₀ l₁, E l with hT
  set Δ := ∑ l ∈ Finset.Ioc l₀ l₁, δ l with hΔ
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun l _ ↦ hE0 l
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun l _ ↦ hδ0 l
  -- the scales reached by a step from a scale of the chain
  have hlow : ∑ l ∈ Finset.Icc l₀ l₁ with l ≤ l₁ - t, E l ≤ T / 4 + (1 / 4 + M) * Δ := by
    have hshift : (Finset.Icc l₀ l₁).filter (· ≤ l₁ - t) =
        (Finset.Icc (l₀ + t) l₁).map (addRightEmbedding (-(t : ℤ))) := by
      rw [Finset.map_add_right_Icc]
      ext l
      simp only [Finset.mem_filter, Finset.mem_Icc]
      lia
    rw [hshift, Finset.sum_map]
    have hstep : ∀ l ∈ Finset.Icc (l₀ + t) l₁,
        E (addRightEmbedding (-(t : ℤ)) l) ≤ 1 / 4 * E l + (1 / 4 + M) * δ l := by
      intro l hl
      have hl' := Finset.mem_Icc.1 hl
      have hmem : l ∈ Finset.Ioc l₀ l₁ := Finset.mem_Ioc.2 ⟨by lia, hl'.2⟩
      have h := chainA_step z l ht (hharm l hmem) (hFl hl'.2) (hFv l hmem)
      rw [addRightEmbedding_apply, ← sub_eq_add_neg]
      refine h.trans (add_le_add (mul_le_mul_of_nonneg_right htD (hE0 l))
        (mul_le_mul_of_nonneg_right ?_ (hδ0 l)))
      rw [← hD, hM]
      linarith only [htD]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div]
    refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ (by linarith only [hM0]))
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (by lia)) fun l _ _ ↦ hE0 l
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ hδ0 l
      have hl' := Finset.mem_Icc.1 hl
      exact Finset.mem_Ioc.2 ⟨by lia, hl'.2⟩
  -- the top `t` scales, by volume comparison
  have htop : ∑ l ∈ Finset.Icc l₀ l₁ with ¬l ≤ l₁ - t, E l ≤ t * M * E l₁ := by
    have hone : ∀ l ∈ (Finset.Icc l₀ l₁).filter (¬· ≤ l₁ - t), E l ≤ M * E l₁ := by
      intro l hl
      obtain ⟨hl, hlt'⟩ := Finset.mem_filter.1 hl
      have hl' := Finset.mem_Icc.1 hl
      obtain ⟨k, hk⟩ : ∃ k : ℕ, l₁ - l = k := ⟨(l₁ - l).toNat, by lia⟩
      have hkt : k ≤ t := by lia
      have h := excess_le_of_subset_box (isBox_cube z l₁) (isBox_cube z l)
        (chainA_cube_subset z hl'.2) hF
      rw [chain_volume_cube, chain_volume_cube, ← div_pow,
        ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), hk, zpow_natCast] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (hE0 l₁))
      have h3 : (3 : ℝ) ^ k ≤ 3 ^ t := pow_le_pow_right₀ (by norm_num) hkt
      exact mul_le_mul h3 (Real.sqrt_le_sqrt (pow_le_pow_left₀ (pow_nonneg three_pos.le _) h3 _))
        (Real.sqrt_nonneg _) (pow_nonneg three_pos.le _)
    have hcard : ((Finset.Icc l₀ l₁).filter (¬· ≤ l₁ - t)).card ≤ t := by
      refine (Finset.card_le_card (t := Finset.Ioc (l₁ - t) l₁) fun l hl ↦ ?_).trans_eq
        (by rw [Int.card_Ioc, sub_sub_cancel, Int.toNat_natCast])
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hl ⊢
      lia
    refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (mul_nonneg hM0 (hE0 l₁))).trans_eq ?_
    ring
  have hTle : T ≤ A * (E l₁ + Δ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc l₀ l₁) (· ≤ l₁ - t) E
    have h1 : 0 ≤ (t : ℝ) * M * Δ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) hΔ0
    have h2 : 0 ≤ (1 / 4 + M) * E l₁ := mul_nonneg (by linarith only [hM0]) (hE0 l₁)
    rw [hA]
    linarith only [hsplit, hlow, htop, h1, h2, hT]
  -- the slopes, by the sum of the adjacent differences
  set ξ : ℤ → EuclideanSpace ℝ (Fin d) := fun l ↦
    if hl : l ≤ l₁ then
      WithLp.toLp 2 (affineSlope (cube z l) (isBox_cube z l).affineDomain ((hFl hl).toLp F))
    else 0 with hξ
  have hjump : ∀ l ∈ Finset.Ioc l₀ l₁, ‖ξ (l - 1) - ξ l‖ ≤ S' * E l := by
    intro l hl
    have hl' := (Finset.mem_Ioc.1 hl).2
    have h := adjacent_box_affineSlope_sub_le (isBox_cube z l) (isBox_cube z (l - 1))
      (chainA_cube_subset z (by lia)) (hFl hl')
    simp only [hξ, dite_eq_left hl', dite_eq_left (show l - 1 ≤ l₁ by lia)]
    exact h
  have hslope : ‖ξ l₀ - ξ l₁‖ ≤ S' * T := by
    have htel : ∀ n, l₀ ≤ n → n ≤ l₁ → ‖ξ l₀ - ξ n‖ ≤ ∑ l ∈ Finset.Ioc l₀ n, S' * E l := by
      intro n hn
      induction n, hn using Int.leInduction with
      | base => simp
      | succ n hn ih =>
        intro hn1
        have hI : Finset.Ioc l₀ (n + 1) = insert (n + 1) (Finset.Ioc l₀ n) := by
          ext l
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hj := hjump (n + 1) (Finset.mem_Ioc.2 ⟨by omega, hn1⟩)
        rw [add_sub_cancel_right] at hj
        rw [hI, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega),
          add_comm (S' * E (n + 1))]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ n) _).trans
          (add_le_add (ih (by omega)) hj)
    refine (htel l₁ hlt.le le_rfl).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.Ioc_subset_Icc_self fun l _ _ ↦ hE0 l) hS0
  have hend : ‖ξ l₀ - ξ l₁‖ = vecNorm
      (affineSlope (cube z l₀) (isBox_cube z l₀).affineDomain ((hFl hlt.le).toLp F) -
        affineSlope (cube z l₁) (isBox_cube z l₁).affineDomain (hF.toLp F)) := by
    simp only [hξ, dite_eq_left hlt.le, dite_eq_left (le_refl l₁)]
    rfl
  rw [← hend]
  have h1 := mul_le_mul_of_nonneg_left hTle (show 0 ≤ 1 + S' by linarith only [hS0])
  have h2 : 0 ≤ E l₁ + Δ := add_nonneg (hE0 l₁) hΔ0
  calc T + ‖ξ l₀ - ξ l₁‖ ≤ (1 + S') * T := by linarith only [hslope]
    _ ≤ (1 + (1 + S') * A) * (E l₁ + Δ) := by linarith only [h1, h2]

end AnomalousScaling.TwoLevel
