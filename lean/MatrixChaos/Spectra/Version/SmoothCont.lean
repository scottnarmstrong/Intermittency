module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Spectra.Version.Patch
import MatrixChaos.Spectra.Version.JetTime
import MatrixChaos.Spectra.Version.JetCompatibility
import MatrixChaos.Spectra.Version.JointContinuity
import MatrixChaos.Spectra.Version.TimeMoment
import MatrixChaos.Separable.Smooth.Version.BlockLimits
import MatrixChaos.Separable.Smooth.Version.Identification
import MatrixChaos.Separable.Smooth.Version.MomentBounds
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The common smooth and time-continuous version

Time increment bounds for the Euler limit transfer successively to its
spatial jets. The resulting continuous modifications agree with the
fixed-time smooth jets at dense times, which identifies their derivatives
at all times before the common determinant patch.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

omit [IsProbabilityMeasure P] in
private theorem sepJet_eLpNorm_spatialCoordinateDerivative_sub_le {F G : Fin d → Ω → ℝ}
    (hm : ∀ i, Measurable (F i - G i)) {q : ℕ} (hq : 0 < q)
    {B : Fin d → ℝ} (hB : ∀ i, 0 ≤ B i) (h : ∀ i, eLpNorm (F i - G i) q P ≤ ENNReal.ofReal (B i)) :
    eLpNorm (fun w => Smooth.spatialCoordinateDerivative (fun i => F i w) -
      Smooth.spatialCoordinateDerivative (fun i => G i w)) q P ≤ ENNReal.ofReal (∑ i, B i) := by
  let D (w : Ω) := Smooth.spatialCoordinateDerivative (fun i => (F i - G i) w)
  have he (w : Ω) : Smooth.spatialCoordinateDerivative (fun i => F i w) -
      Smooth.spatialCoordinateDerivative (fun i => G i w) = D w := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Smooth.spatialCoordinateDerivative_apply, _root_.sub_apply,
      D, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  have hDm : AEStronglyMeasurable D P :=
    (Smooth.continuous_spatialCoordinateDerivative.measurable.comp
      (Measurable.of_eval hm)).aestronglyMeasurable
  have hp : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hpoint (w : Ω) : ‖D w‖ ≤ ∑ i, ‖(F i - G i) w‖ := by
    apply (D w).opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro x
    change ‖Smooth.spatialCoordinateDerivative (fun i => (F i - G i) w) x‖ ≤ _
    rw [Smooth.spatialCoordinateDerivative_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
  simp_rw [he]
  rw [← eLpNorm_norm D hDm, ENNReal.ofReal_sum_of_nonneg fun i _ => hB i]
  refine (Smooth.eLpNorm_le_spatial_finsetSum (s := Finset.univ)
    (g := fun i w => ‖(F i - G i) w‖) hp hDm.norm (fun w => ?_)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  · rw [Real.norm_of_nonneg (norm_nonneg (D w))]
    exact hpoint w
  · rw [eLpNorm_norm _ (hm i).aestronglyMeasurable]
    exact h i

private theorem sepSmooth_base_time_eLpNorm
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : Space d → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {F : ℝ≥0 → Space d → Ω → Fin d → Fin d → ℝ}
    (hFm : ∀ t x i j, Measurable fun w => F t x w i j)
    (hFa : ∀ t x i j, (fun w => F t x w i j) =ᵐ[P] fun w => sepChaos hX β t x w i j)
    (q : ℕ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T, ∀ t ≤ T, ∀ x i j,
      eLpNorm (fun w => F t x w i j - F s x w i j) q P ≤
        ENNReal.ofReal (C * dist t s ^ (1 / 2 : ℝ)) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by positivity
  obtain ⟨C, hC, hb⟩ := integral_frobNorm_rpow_sepChaos_time_sub_le hd hS hΩ hne
    (hk₀.satisfiesK1 hd) (hk₀.apply_zero hd) hX β hqr T
  have hordered (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T) (x : Space d) (i j : Fin d) :
      eLpNorm (fun w => F t x w i j - F s x w i j) q P ≤
        ENNReal.ofReal (C ^ (1 / (q : ℝ)) * dist t s ^ (1 / 2 : ℝ)) := by
    obtain ⟨hi, hI⟩ := hb s t hst ht x
    let f (w : Ω) := F t x w i j - F s x w i j
    have hm : Measurable f := (hFm t x i j).sub (hFm s x i j)
    have hdom : ∀ᵐ w ∂P, ‖f w‖ ^ (q : ℝ) ≤
        frobNorm (sepChaos hX β t x w - sepChaos hX β s x w) ^ (q : ℝ) := by
      filter_upwards [hFa t x i j, hFa s x i j] with w h₁ h₂
      rw [show f w = (sepChaos hX β t x w - sepChaos hX β s x w) i j from congrArg₂ (· - ·) h₁ h₂,
        Real.norm_eq_abs]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_frobNorm _ _ _) hq₀.le
    have hf := hi.mono' (hm.norm.pow_const (q : ℝ)).aestronglyMeasurable
      (hdom.mono fun w h => by rw [Real.norm_of_nonneg (by positivity)]; exact h)
    have hdist : dist t s = (t : ℝ) - s := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    rw [← hdist] at hI
    have hbound := Smooth.eLpNorm_le_of_spatial_rpow_bound hq₀ hm.aestronglyMeasurable hf
      ((integral_mono_ae hf hi hdom).trans hI)
    simp only [ENNReal.ofReal_natCast] at hbound
    refine hbound.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hC (by positivity), ← Real.rpow_mul dist_nonneg]
    congr 3
    field_simp
  refine ⟨C ^ (1 / (q : ℝ)), by positivity, fun s hs t ht x i j => ?_⟩
  rcases le_total s t with hst | hts
  · exact hordered s t hst ht x i j
  · rw [show (fun w => F t x w i j - F s x w i j) =
        -(fun w => F s x w i j - F t x w i j) from funext fun _ => (neg_sub _ _).symm,
      eLpNorm_neg, dist_comm]
    exact hordered t s hts hs x i j

private theorem exists_sepSmooth_fixed_time_jets
    {φ : Space d → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ F : (List (Fin d) × Fin d × Fin d) → ℝ≥0 → Space d → Ω → ℝ,
      (∀ p t, Measurable (Function.uncurry fun w x => F p t x w)) ∧
      (∀ p t w, ContDiff ℝ (⊤ : ℕ∞) fun x => F p t x w) ∧
      (∀ p t w x e, fderiv ℝ (fun y => F p t y w) x (EuclideanSpace.single e 1) =
        F (e :: p.1, p.2) t x w) ∧
      (∀ t x i j, F ([], i, j) t x =ᵐ[P] fun w => sepChaos hX β t x w i j) ∧
      ∀ p (q : ℕ), 2 ≤ q → ∀ T : ℝ≥0, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ T, ∀ x y,
        eLpNorm (F p t y - F p t x) q P ≤ ENNReal.ofReal (B * dist y x) := by
  classical
  obtain ⟨Y, hYm, hYzero, _, hYinc, hYdiff⟩ := Smooth.exists_sepChaos_blockJets hk₀ hX β
  let I := List (Fin d) × Fin d × Fin d
  let next (e : Fin d) (p : I) := (e :: p.1, p.2)
  let entry (p : I) (t : ℝ≥0) (x : Space d) (w : Ω) := Y p.1 t x w p.2.1 p.2.2
  have hinc (p : I) (t : ℝ≥0) (q : ℝ) (hq : 2 ≤ q) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, Integrable (fun w => |entry p t (x + v) w - entry p t x w| ^ q) P ∧
        (∫ w, |entry p t (x + v) w - entry p t x w| ^ q ∂P) ≤ C * ‖v‖ ^ q := by
    obtain ⟨C, hC, hbound⟩ := hYinc p.1 q hq t
    exact ⟨C, hC, fun x v => hbound t le_rfl x v p.2.1 p.2.2⟩
  let q₀ := (d : ℝ) + 2
  have hq₀ : 2 ≤ q₀ := le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hZ (t : ℝ≥0) : ∃ Z : I → Space d → Ω → ℝ,
      (∀ p, Measurable (Function.uncurry fun w x => Z p x w)) ∧
      (∀ p x, Z p x =ᵐ[P] entry p t x) ∧
      (∀ p w, ContDiff ℝ (⊤ : ℕ∞) fun x => Z p x w) ∧
      ∀ p w x e, fderiv ℝ (fun y => Z p y w) x (EuclideanSpace.single e 1) = Z (next e p) x w := by
    apply Smooth.exists_spatialSmoothJets next (fun p => entry p t)
      (fun p x => hYm p.1 t x p.2.1 p.2.2) (q := q₀) (by linarith) (by dsimp [q₀]; linarith)
      (fun p => hinc p t q₀ hq₀)
    · intro p
      obtain ⟨C, hn, hi⟩ := hinc p t 2 le_rfl
      exact ⟨C, hn, fun x v => by simpa only [Real.rpow_two, sq_abs] using (hi x v).2⟩
    · intro p e
      obtain ⟨C, hn, hq⟩ := hYdiff p.1 e t
      exact ⟨C, hn, fun x r hr hr' => (hq t le_rfl x r hr hr' p.2.1 p.2.2).2⟩
  choose Z hZm hZa hZs hZd using hZ
  refine ⟨fun p t => Z t p, fun p t => hZm t p, fun p t => hZs t p, fun p t => hZd t p,
    fun t x i j => (hZa t ([], i, j) x).trans (hYzero t x i j), ?_⟩
  intro p q hq T
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by positivity
  obtain ⟨C, hC, h⟩ := hYinc p.1 q hqr T
  refine ⟨C ^ (1 / (q : ℝ)), by positivity, fun t ht x y => ?_⟩
  obtain ⟨hi, hb⟩ := h t ht x (y - x) p.2.1 p.2.2
  rw [show x + (y - x) = y by abel] at hi hb
  have hme := ((hYm p.1 t y p.2.1 p.2.2).sub (hYm p.1 t x p.2.1 p.2.2)).aestronglyMeasurable
  rw [eLpNorm_congr_ae ((hZa t p y).sub (hZa t p x))]
  have hh := Smooth.eLpNorm_le_of_spatial_rpow_bound hqpos hme
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hi) (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hb)
  simp only [ENNReal.ofReal_natCast] at hh
  refine hh.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.mul_rpow hC (by positivity),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (ne_of_gt hqpos), Real.rpow_one, dist_eq_norm]

private theorem exists_isContJointVersion_spatially_smooth
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : Space d → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ V : ℝ≥0 → Ω → Space d → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β V ∧ ∀ t w i j, ContDiff ℝ (⊤ : ℕ∞) fun x => V t w x i j := by
  classical
  obtain ⟨F, hFm, hFs, hFd, hFa, hspace⟩ := exists_sepSmooth_fixed_time_jets hk₀ hX β
  let I := List (Fin d) × Fin d × Fin d
  let a (μ : List (Fin d)) : ℝ := (1 / 2) ^ (μ.length + 1)
  have hapos (μ) : 0 < a μ := by dsimp [a]; positivity
  have hapt (μ) : a μ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hme (p : I) (t : ℝ≥0) (x : Space d) : Measurable (F p t x) :=
    (hFm p t).comp (measurable_id.prodMk measurable_const)
  have hD (p : I) (t : ℝ≥0) (w : Ω) (x : Space d) :
      fderiv ℝ (fun y => F p t y w) x =
        Smooth.spatialCoordinateDerivative (fun e => F (e :: p.1, p.2) t x w) :=
    Smooth.eq_spatialCoordinateDerivative_of_apply_single (hFd p t w x)
  have hDm (p : I) (t : ℝ≥0) :
      StronglyMeasurable fun r : Ω × Space d => fderiv ℝ (fun y => F p t y r.1) r.2 := by
    simp only [hD]
    exact (Smooth.continuous_spatialCoordinateDerivative.measurable.comp
      (Measurable.of_eval fun e => hFm (e :: p.1, p.2) t)).stronglyMeasurable
  have htime (q : ℕ) (hq : 2 ≤ q) (T : ℝ≥0) (μ : List (Fin d)) (i j : Fin d) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ s ≤ T, ∀ t ≤ T, ∀ x,
        eLpNorm (F (μ, i, j) t x - F (μ, i, j) s x) q P ≤ ENNReal.ofReal (A * dist t s ^ a μ) := by
    induction μ with
    | nil =>
      obtain ⟨C, hC, hb⟩ := sepSmooth_base_time_eLpNorm hd hS hΩ hne hk₀ hX β
        (fun t x i j => hme ([], i, j) t x) hFa q hq T
      exact ⟨C, hC, fun s hs t ht x => by simpa [a, Pi.sub_def] using hb s hs t ht x i j⟩
    | cons e μ ih =>
      obtain ⟨A, hA, ht⟩ := ih
      choose B hB hb using fun l : Fin d => hspace (l :: μ, i, j) q hq T
      have hDb (t : ℝ≥0) (ht : t ≤ T) (x y : Space d) :
          eLpNorm (fun w => fderiv ℝ (fun z => F (μ, i, j) t z w) x -
            fderiv ℝ (fun z => F (μ, i, j) t z w) y) q P ≤
              ENNReal.ofReal ((∑ l, B l) * ‖x - y‖) := by
        simp only [hD, Finset.sum_mul]
        exact sepJet_eLpNorm_spatialCoordinateDerivative_sub_le
          (fun l => (hme (l :: μ, i, j) t x).sub (hme (l :: μ, i, j) t y))
          (by omega) (fun l => mul_nonneg (hB l) (norm_nonneg _))
          (fun l => by simpa only [dist_eq_norm] using hb l t ht y x)
      have hsum : 0 ≤ ∑ l, B l := Finset.sum_nonneg fun l _ => hB l
      refine ⟨2 * (∑ l, B l) + 2 * A, by positivity, fun s hs t ht' x => ?_⟩
      have ha : a (e :: μ) = a μ / 2 := by simp [a, pow_succ]; ring
      rw [ha]
      simpa only [hFd, Pi.sub_def] using Smooth.eLpNorm_spatial_partial_time_sub_le
        (F := fun u w y => F (μ, i, j) u y w) (fun u w => (hFs (μ, i, j) u w).of_le (by simp))
        (hFm (μ, i, j)) (hDm (μ, i, j)) (by omega) hA (by positivity) ht hDb
        (EuclideanSpace.single e 1) (by simp) s hs t ht' x
  have hW (p : I) : ∃ W : ℝ≥0 → Space d → Ω → ℝ,
      Measurable (fun r : Ω × ℝ≥0 × Space d => W r.2.1 r.2.2 r.1) ∧
      (∀ w, Continuous fun r : ℝ≥0 × Space d => W r.1 r.2 w) ∧
      ∀ t x, W t x =ᵐ[P] F p t x := by
    obtain ⟨q, hq⟩ := exists_nat_gt (((d + 1 : ℕ) : ℝ) / a p.1 + 2)
    have hlarge : ((d + 1 : ℕ) : ℝ) < a p.1 * (q : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ (hapos p.1)).mp ((lt_add_of_pos_right _ (by norm_num)).trans hq)
    have hquot : 0 ≤ ((d + 1 : ℕ) : ℝ) / a p.1 := div_nonneg (by positivity) (hapos p.1).le
    have hq₂ : 2 ≤ q := by exact_mod_cast (show (2 : ℝ) ≤ q by linarith)
    refine Kolmogorov.exists_continuous_modification_timeSpace (hme p) (by omega)
      (hapos p.1) (hapt p.1) hlarge (fun T => ?_)
    obtain ⟨A, hA, ht⟩ := htime q hq₂ T p.1 p.2.1 p.2.2
    obtain ⟨B, hB, hx⟩ := hspace p q hq₂ T
    exact ⟨A, B, hA, hB, ht, hx⟩
  choose W hWm hWc hWa using hW
  obtain ⟨Z, hZm, hZc, hZa, hZs⟩ := Smooth.exists_smooth_timeSpace_jets
    (next := fun e (p : I) => (e :: p.1, p.2)) hWm hWc hWa hFs hFd
  let V (t : ℝ≥0) (w : Ω) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => Z ([], i, j) t x w
  have hVm : Measurable (fun r : Ω × ℝ≥0 × Space d => V r.2.1 r.1 r.2.2) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hZm ([], i, j)
  refine ⟨V, ⟨hVm, fun w x => continuous_matrix fun i j =>
    (hZc ([], i, j) w).comp (continuous_id.prodMk continuous_const),
    fun t => hVm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)), ?_⟩,
    fun t w i j => hZs ([], i, j) t w⟩
  intro t x
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    (hZa ([], i, j) t x).trans (hFa t x i j)] with w hw
  exact Matrix.ext hw

/-- The spatially smooth version used from `12-spectra.tex:49` on ("Let `E` be the spatially smooth version in
Proposition 4.3(i)"): under (K2) with `κ₀ = 1` the separable ordered chaos has a version which is jointly
measurable, continuous in `t`, smooth in `x` and everywhere invertible. Proposition 4.3(i)
(`exists_isContJointVersion_sepChaos` and `exists_smooth_version_sepChaos`) gives the two regularities for
separate versions; §12 uses one version with both. -/
theorem exists_isSmoothContVersion (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsSmoothContVersion hX β E' := by
  exact exists_isSmoothContVersion_of_spatially_smooth_witness hd hS hΩ hne hk₀ hX β
    (exists_isContJointVersion_spatially_smooth hd hS hΩ hne hk₀ hX β)

end MatrixChaos
