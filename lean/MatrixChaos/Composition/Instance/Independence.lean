module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compSigma
public import Mathlib.Probability.Independence.Basic
import MatrixChaos.Common.Law.NullSets
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Independence of the composition noise on disjoint time intervals, including for the
filtrations generated from either endpoint. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private noncomputable def compCoord (i : Fin d) : Space d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private theorem compCoord_apply (i : Fin d) (x : Space d) : compCoord i x = x i := rfl

theorem IsCompNoise.gaussian_increment (hW : IsCompNoise P W Q) :
    IsGaussianProcess (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => W p.2.1 ω p.2.2 - W p.1 ω p.2.2) P := by
  classical
  refine hW.gaussian.of_isGaussianProcess ?_
  rintro ⟨a, b, x⟩
  let I : Finset (ℝ≥0 × Space d) := {(b, x), (a, x)}
  let L : (I → Space d) →L[ℝ] (Space d) :=
    ContinuousLinearMap.proj ⟨(b, x), by simp [I]⟩ -
      ContinuousLinearMap.proj ⟨(a, x), by simp [I]⟩
  exact ⟨I, L, fun _ => rfl⟩

private theorem compNoise_memLp_entry (hW : IsCompNoise P W Q) (t : ℝ≥0) (x : Space d) (i : Fin d) :
    MemLp (fun ω => W t ω x i) 2 P :=
  ((hW.gaussian.hasGaussianLaw_eval (t, x)).map (compCoord i)).memLp_two

private theorem compNoise_increment_entry_mean (hW : IsCompNoise P W Q)
    (a b : ℝ≥0) (x : Space d) (i : Fin d) :
    ∫ ω, (W b ω x i - W a ω x i) ∂P = 0 := by
  have hm (t : ℝ≥0) : ∫ ω, W t ω x i ∂P = 0 := by
    change ∫ ω, compCoord i (W t ω x) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hW.gaussian.hasGaussianLaw_eval (t, x)).integrable,
      hW.centred, map_zero]
  let := hW.gaussian.isProbabilityMeasure
  rw [integral_sub ((compNoise_memLp_entry hW b x i).integrable one_le_two)
    ((compNoise_memLp_entry hW a x i).integrable one_le_two), hm, hm, sub_self]

private theorem compNoise_integral_disjoint (hW : IsCompNoise P W Q) {a b c e : ℝ≥0}
    (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (x y : Space d) (i j : Fin d) :
    ∫ ω, (W b ω x i - W a ω x i) * (W e ω y j - W c ω y j) ∂P = 0 := by
  let F (v w : ℝ≥0) (ω : Ω) := W v ω x i * W w ω y j
  have hInt (v w : ℝ≥0) : Integrable (F v w) P :=
    (compNoise_memLp_entry hW v x i).integrable_mul (compNoise_memLp_entry hW w y j)
  calc
    _ = ∫ ω, (F b e - F b c - (F a e - F a c)) ω ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω => by simp only [Pi.sub_apply, F]; ring
    _ = _ := integral_sub ((hInt b e).sub (hInt b c)) ((hInt a e).sub (hInt a c))
    _ = 0 := by
      rw [show (∫ ω, (F b e - F b c) ω ∂P) = _ from integral_sub (hInt b e) (hInt b c),
        show (∫ ω, (F a e - F a c) ω ∂P) = _ from integral_sub (hInt a e) (hInt a c)]
      simp only [F, hW.cov, min_eq_left (hbc.trans hce), min_eq_left hbc,
        min_eq_left (hab.trans (hbc.trans hce)), min_eq_left (hab.trans hbc), sub_self]

private theorem compNoise_indep_fields {S T : Type*} (hW : IsCompNoise P W Q)
    (a b : S → ℝ≥0) (c e : T → ℝ≥0)
    (hab : ∀ s, a s ≤ b s) (hce : ∀ t, c t ≤ e t)
    (hdisj : ∀ s t, b s ≤ c t ∨ e t ≤ a s) :
    IndepFun (fun ω s (x : Space d) => W (b s) ω x - W (a s) ω x)
      (fun ω t (x : Space d) => W (e t) ω x - W (c t) ω x) P := by
  let X (p : S × Space d × Fin d) (ω : Ω) := W (b p.1) ω p.2.1 p.2.2 - W (a p.1) ω p.2.1 p.2.2
  let Y (p : T × Space d × Fin d) (ω : Ω) := W (e p.1) ω p.2.1 p.2.2 - W (c p.1) ω p.2.1 p.2.2
  let idx : (S × Space d × Fin d) ⊕ (T × Space d × Fin d) → ℝ≥0 × ℝ≥0 × Space d :=
    Sum.elim (fun p => (a p.1, b p.1, p.2.1)) (fun p => (c p.1, e p.1, p.2.1))
  have hg : IsGaussianProcess (Sum.elim X Y) P := by
    refine ((hW.gaussian_increment.comp_right idx).comp_left
      (fun p => compCoord (Sum.elim (fun p : S × Space d × Fin d => p.2.2)
        (fun p : T × Space d × Fin d => p.2.2) p))).congr ?_
    intro p
    cases p <;> exact .of_forall fun ω => by
      simp only [idx, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, map_sub, compCoord_apply, X, Y]
  have hX (p : S × Space d × Fin d) : MemLp (X p) 2 P :=
    (compNoise_memLp_entry hW _ _ _).sub (compNoise_memLp_entry hW _ _ _)
  have hY (q : T × Space d × Fin d) : MemLp (Y q) 2 P :=
    (compNoise_memLp_entry hW _ _ _).sub (compNoise_memLp_entry hW _ _ _)
  have hc (p : S × Space d × Fin d) (q : T × Space d × Fin d) : cov[X p, Y q; P] = 0 := by
    let := hW.gaussian.isProbabilityMeasure
    rw [covariance_eq_sub (hX p) (hY q)]
    have hm : ∫ ω, Y q ω ∂P = 0 := compNoise_increment_entry_mean hW _ _ _ _
    rw [hm, mul_zero, sub_zero]
    rcases hdisj p.1 q.1 with h | h
    · exact compNoise_integral_disjoint hW (hab _) h (hce _) _ _ _ _
    · simp only [Pi.mul_apply, mul_comm (X p _)]
      exact compNoise_integral_disjoint hW (hce _) h (hab _) _ _ _ _
  have hind := hg.indepFun_of_covariance_eq_zero (fun p => (hX p).aemeasurable)
    (fun q => (hY q).aemeasurable) hc
  refine hind.comp (φ := fun f s x => WithLp.toLp 2 (fun i => f (s, x, i)))
    (ψ := fun f t x => WithLp.toLp 2 (fun i => f (t, x, i))) ?_ ?_
  all_goals
    exact Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      Measurable.comp (WithLp.measurable_toLp 2 _) (Measurable.of_eval fun _ => measurable_pi_apply _)

/-- An interval increment is independent of the increments from s to times at most t,
if the interval is wholly to one side of [s,t]. -/
theorem IsCompNoise.indep_compSigma_of_disjoint (hW : IsCompNoise P W Q) {a b s t : ℝ≥0}
    (hab : a ≤ b) (hdisj : b ≤ s ∨ t ≤ a) :
    Indep (⨆ x, MeasurableSpace.comap (fun ω => W b ω x - W a ω x) inferInstance)
      (compSigma P W s t) P := by
  have h := compNoise_indep_fields (S := Unit) (T := Set.Icc s t) hW (fun _ => a) (fun _ => b)
    (fun _ => s) (fun r => r.1) (fun _ => hab) (fun r => r.2.1)
    (fun _ r => hdisj.imp id (fun h => r.2.2.trans h))
  have h' := h.comp (φ := fun f => f ()) (ψ := id) (measurable_pi_apply (X := fun _ : Unit => Space d → Space d) ()) measurable_id
  have hi : Indep (MeasurableSpace.comap (fun ω x => W b ω x - W a ω x) inferInstance)
      (MeasurableSpace.comap (fun ω (r : Set.Icc s t) x => W r ω x - W s ω x) inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp h'
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi] at hi
  simp only [MeasurableSpace.comap_process_pi] at hi
  rw [iSup_subtype'' (Set.Icc s t) (fun u => ⨆ x,
    MeasurableSpace.comap (fun ω => W u ω x - W s ω x) inferInstance)] at hi
  exact Indep.sup_nullSets hi

/-- Future increments are independent of the completed filtration based at s. -/
theorem IsCompNoise.indep_compSigma (hW : IsCompNoise P W Q) {s u u' : ℝ≥0}
    (_hsu : s ≤ u) (huu' : u ≤ u') :
    Indep (⨆ x, MeasurableSpace.comap (fun ω => W u' ω x - W u ω x) inferInstance)
      (compSigma P W s u) P :=
  hW.indep_compSigma_of_disjoint huu' (Or.inr le_rfl)

end MatrixChaos
