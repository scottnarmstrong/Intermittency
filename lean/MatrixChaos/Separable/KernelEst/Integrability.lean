module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! # Local integrability of the power singularity `|x - y|^{-a}`

For a compact `K ⊆ ℝ^d` with nonempty interior, `d ≥ 1`, `|x - y|^{-a}` is integrable on
`K × K` if and only if `a < d` (used at `sections/08-pf-separable.tex:30, 33, 35`). The value
on the diagonal is irrelevant, the diagonal being a null set. -/

public section

open MeasureTheory Set Metric

namespace MatrixChaos.Separable

variable {d : ℕ}

/-- `|z|^{-a}` is integrable on a ball about the origin of `ℝ^d` iff `a < d`. -/
theorem integrableOn_ball_norm_rpow_neg_iff (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ (-a)) (ball 0 r) ↔ a < d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [integrableOn_fun_norm_addHaar volume (f := fun y => y ^ (-a)), finrank_euclideanSpace_fin,
    integrableOn_congr_fun (g := fun y : ℝ => y ^ ((d : ℝ) - 1 - a)) _ measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  · constructor <;> intro h <;> linarith
  · intro y hy
    dsimp only
    rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1, Nat.cast_sub hd, Nat.cast_one,
      ← sub_eq_add_neg]

/-- `∫∫_{K × K} |x - y|^{-a} < ∞` iff `a < d`, for a compact `K` with nonempty interior. -/
theorem integrable_norm_sub_rpow_neg_iff (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKi : (interior K).Nonempty) (a : ℝ) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ‖p.1 - p.2‖ ^ (-a)) (K ×ˢ K) ↔ a < d := by
  -- the shear `(x, y) ↦ (x, y - x)`
  let T := (MeasurableEquiv.shearAddRight (EuclideanSpace ℝ (Fin d))).symm
  have hT : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_neg_add volume volume
  have hTa : ∀ p, T p = (p.1, -p.1 + p.2) := fun _ => rfl
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q => ‖q.2‖ ^ (-a)
  have hg : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖p.1 - p.2‖ ^ (-a))
      = g ∘ T := funext fun p => by
    simp only [g, Function.comp_apply, hTa, neg_add_eq_sub, norm_sub_rev]
  have key := fun s => hT.integrableOn_comp_preimage T.measurableEmbedding (f := g) (s := s)
  rw [hg, Measure.volume_eq_prod]
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hKi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
    have hsub : T ⁻¹' (ball x₀ (ε / 2) ×ˢ ball 0 (ε / 2)) ⊆ K ×ˢ K := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [hTa] at hx hy
      rw [mem_ball] at hx
      rw [mem_ball_zero_iff, neg_add_eq_sub, ← dist_eq_norm] at hy
      refine ⟨interior_subset (hball ?_), interior_subset (hball ?_)⟩
      · exact mem_ball.2 (by linarith)
      · exact mem_ball.2 (by linarith [dist_triangle y x x₀])
    have h' := (key _).1 (h.mono_set hsub)
    rw [IntegrableOn, ← Measure.prod_restrict] at h'
    have : NeZero (volume.restrict (ball x₀ (ε / 2))) :=
      ⟨by simpa using (measure_ball_pos volume x₀ (half_pos hε)).ne'⟩
    have : IsFiniteMeasure (volume.restrict (ball x₀ (ε / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (integrableOn_ball_norm_rpow_neg_iff hd (half_pos hε) a).1
      ((Integrable.comp_snd_iff (NeZero.ne _)).1 h')
  · intro ha
    obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
    have hsub : K ×ˢ K ⊆ T ⁻¹' (K ×ˢ ball 0 (2 * R + 1)) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      rw [hTa, mem_ball_zero_iff, neg_add_eq_sub]
      linarith [norm_sub_le y x, hR x hx, hR y hy]
    refine ((key _).2 ?_).mono_set hsub
    rw [IntegrableOn, ← Measure.prod_restrict]
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact ((integrableOn_ball_norm_rpow_neg_iff hd (by linarith) a).2 ha).comp_snd _

/-- `(|x - y| ∧ 1)^{-a}` is integrable on `K × K` for every compact `K` if `a < d`
(`sections/08-pf-separable.tex:30`). -/
theorem integrableOn_min_norm_sub_rpow_neg (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {a : ℝ} (ha : a < d) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (min ‖p.1 - p.2‖ 1) ^ (-a)) (K ×ˢ K) := by
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  have hB : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := isCompact_closedBall _ _
  have h := (integrable_norm_sub_rpow_neg_iff hd hB
    ((nonempty_ball.2 hR0).mono ball_subset_interior_closedBall) a).2 ha
  have h1 : IntegrableOn (fun _ => (1 : ℝ))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    integrableOn_const (hB.prod hB).measure_lt_top.ne
  have hsub : K ⊆ closedBall 0 R := fun x hx => mem_closedBall_zero_iff.2 (hR x hx)
  refine IntegrableOn.mono_set (t := closedBall 0 R ×ˢ closedBall 0 R)
    (Integrable.mono' (h.add h1) ?_ (.of_forall fun p => ?_)) (prod_mono hsub hsub)
  · exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (min ‖p.1 - p.2‖ 1) ^ (-a)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _),
      Pi.add_apply]
    rcases le_total ‖p.1 - p.2‖ 1 with hp | hp
    · rw [min_eq_left hp]
      exact le_add_of_nonneg_right zero_le_one
    · rw [min_eq_right hp, Real.one_rpow]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

end MatrixChaos.Separable
