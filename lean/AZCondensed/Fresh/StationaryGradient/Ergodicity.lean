module

public import AZCondensed.Frozen.Defs.IsShellModel
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Dynamics.Ergodic.Function
import Homogenization.Probability.RegCoeffField.SliceMeasurability

/-! # Exhaustion of the zero-shell sigma-algebra by local integral observations -/

public section

open MeasureTheory ProbabilityTheory Homogenization Set
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.BadEvents
open scoped ENNReal Matrix.Norms.Elementwise symmDiff

namespace AZCondensed

variable {d : ℕ}

private theorem shell_local_sigma_mono {U V : Set (Vec d)} (h : U ⊆ V) :
    ShellField.lihLocalSigma U ≤ ShellField.lihLocalSigma V :=
  MeasurableSpace.comap_mono (localSigmaR_mono h)

private theorem shell_local_sigma_exhaustion :
    (⨆ n : ℕ, ShellField.lihLocalSigma (Metric.ball (0 : Vec d) n)) =
      (inferInstance : MeasurableSpace (ShellField d)) := by
  let m := ⨆ n : ℕ, ShellField.lihLocalSigma (Metric.ball (0 : Vec d) n)
  refine le_antisymm (iSup_le fun n ↦ ShellField.lihLocalSigma_le_borel _) ?_
  have hball (x : Vec d) : ∃ n : ℕ, Metric.closedBall x 1 ⊆ Metric.ball (0 : Vec d) n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0 + 1)
    refine ⟨n, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith [dist_triangle y x (0 : Vec d)]
  have hval (x : Vec d) : @Measurable (ShellField d) (Mat d) m _ (fun j ↦ j x) := by
    obtain ⟨n, hn⟩ := hball x
    let : MeasurableSpace (ShellField d) := m
    exact measurable_matrix_of_entries fun i k ↦
      (measurable_entry_eval_lihLocalSigma (by norm_num) hn i k).mono (le_iSup (fun n : ℕ ↦ ShellField.lihLocalSigma (Metric.ball (0 : Vec d) n)) n) le_rfl
  have hder (x : Vec d) : @Measurable (ShellField d) _ m _ (fun j ↦ ShellField.deriv j x) := by
    obtain ⟨n, hn⟩ := hball x
    exact (measurable_eval_deriv_lihLocalSigma (by norm_num) hn).mono (le_iSup (fun n : ℕ ↦ ShellField.lihLocalSigma (Metric.ball (0 : Vec d) n)) n) le_rfl
  have hsecond (x : Vec d) : @Measurable (ShellField d) _ m _
      (fun j ↦ ShellField.secondDeriv j x) := by
    obtain ⟨n, hn⟩ := hball x
    exact (measurable_eval_secondDeriv_lihLocalSigma (by norm_num) hn).mono
      (le_iSup (fun n : ℕ ↦ ShellField.lihLocalSigma (Metric.ball (0 : Vec d) n)) n) le_rfl
  let : MeasurableSpace (ShellField d) := m
  let D := Vec d →L[ℝ] Mat d
  let DD := Vec d →L[ℝ] D
  let : NormedAddCommGroup D := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ D := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup DD := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ DD := ContinuousLinearMap.toNormedSpace
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have sD : SecondCountableTopology D :=
    (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := Mat d) (Fin d)).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology D := sD
  have sDP : SecondCountableTopology (Fin d → D) :=
    TopologicalSpace.secondCountableTopology_iInf fun i ↦
      @TopologicalSpace.secondCountableTopology_induced (Fin d → D) D _ sD (fun f ↦ f i)
  have sDD : SecondCountableTopology DD :=
    @Homeomorph.secondCountableTopology DD (Fin d → D) _ _ sDP
      (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := D) (Fin d)).toHomeomorph
  let : SecondCountableTopology DD := sDD
  let mD : MeasurableSpace D := borel D
  let : MeasurableSpace D := mD
  have bD : BorelSpace D := ⟨rfl⟩
  let mDD : MeasurableSpace DD := borel DD
  let : MeasurableSpace DD := mDD
  have bDD : BorelSpace DD := ⟨rfl⟩
  have h₀ : Measurable (fun j : ShellField d ↦ j.1.1) :=
    ContinuousMap.measurable_iff_eval.mpr hval
  have h₁ : Measurable (fun j : ShellField d ↦ j.deriv : ShellField d → C(Vec d, D)) :=
    (@ContinuousMap.measurable_iff_eval (Vec d) D _ _ _ sD _ _ mD bD _ _ _).mpr hder
  have h₂ : Measurable (fun j : ShellField d ↦ j.secondDeriv : ShellField d → C(Vec d, DD)) :=
    (@ContinuousMap.measurable_iff_eval (Vec d) DD _ _ _ sDD _ _ mDD bDD _ _ _).mpr hsecond
  have h : Measurable (fun j : ShellField d ↦ j.1) := h₀.prodMk (h₁.prodMk h₂)
  let : SecondCountableTopology C(Vec d, Mat d) := inferInstance
  let : SecondCountableTopology C(Vec d, D) := inferInstance
  let : SecondCountableTopology C(Vec d, DD) := inferInstance
  have hle : borel (C(Vec d, Mat d) × (C(Vec d, D) × C(Vec d, DD))) ≤ _ :=
    OpensMeasurableSpace.borel_le
  change @borel (ShellField d)
    (TopologicalSpace.induced (fun j : ShellField d ↦ j.1) inferInstance) ≤ m
  rw [borel_comap]
  exact (h.mono le_rfl hle).comap_le

private theorem shell_translate_local_measurable (z : Vec d) (U V : Set (Vec d))
    (hUV : ∀ x ∈ U, x + z ∈ V) :
    @Measurable (ShellField d) (ShellField d) (ShellField.lihLocalSigma V)
      (ShellField.lihLocalSigma U) (ShellField.translate z) := by
  refine Measurable.of_comap_le ?_
  rw [ShellField.lihLocalSigma, MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  let : MeasurableSpace (ShellField d) := ShellField.lihLocalSigma V
  unfold LocalSigmaR
  apply measurable_generateFrom
  rintro s ⟨i, k, φ, hφ, hφU, t, ht, rfl⟩
  have heq : (fun j : ShellField d ↦ entryTestR i k φ
      (ShellField.forgetShell (ShellField.translate z j))) =
      fun j ↦ entryTestR i k (fun y ↦ φ (y - z)) (ShellField.forgetShell j) := by
    funext j
    rw [ShellField.forgetShell_translateReg, entryTestR_translateReg]
  change MeasurableSet[ShellField.lihLocalSigma V] ((fun j : ShellField d ↦
    entryTestR i k φ (ShellField.forgetShell (ShellField.translate z j))) ⁻¹' t)
  rw [heq]
  apply ShellField.measurable_entryTestR_forgetShell_lihLocalSigma V i k
    (hφ.comp_homeomorph (Homeomorph.subRight z)) _ ht
  intro y hy
  convert hUV (y - z) (hφU hy) using 1
  abel

private theorem shell_local_measure_dense (μ : Measure (ShellField d)) [IsFiniteMeasure μ] :
    μ.MeasureDense {s | ∃ n : ℕ, MeasurableSet[ShellField.lihLocalSigma
      (Metric.ball (0 : Vec d) n)] s} := by
  let m (n : ℕ) := ShellField.lihLocalSigma (Metric.ball (0 : Vec d) (n : ℝ))
  have hm : Monotone m := fun a b hab ↦ shell_local_sigma_mono
    (Metric.ball_subset_ball (Nat.cast_le.mpr hab))
  apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
  · refine ⟨⟨0, @MeasurableSet.empty _ (m 0)⟩, ?_, ?_⟩
    · rintro s ⟨n, hn⟩
      exact ⟨n, hn.compl⟩
    · rintro s t ⟨n, hn⟩ ⟨k, hk⟩
      exact ⟨max n k, (hm (le_max_left n k) s hn).union (hm (le_max_right n k) t hk)⟩
  · exact shell_local_sigma_exhaustion.symm.trans (MeasurableSpace.measurableSpace_iSup_eq _)

/-- Translation-invariant measurable events of a finite-range shell have probability
zero or one. No normalization or symmetry assumption is needed. -/
private theorem shell_invariant_event_zero_or_one
    (P : ProbabilityMeasure (ℤ → ShellField d)) (hJ1 : ShellLawJ1 d P) (hd : 0 < d)
    (s : Set (ShellField d)) (hs : MeasurableSet s)
    (hinv : ∀ z : Vec d, ShellField.translate z ⁻¹' s =ᵐ[(ShellField.zeroShellLaw P).toMeasure] s) :
    (ShellField.zeroShellLaw P).toMeasure s = 0 ∨
      (ShellField.zeroShellLaw P).toMeasure s = 1 := by
  let μ := (ShellField.zeroShellLaw P).toMeasure
  let p := μ.real s
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have happrox : ∀ ε : ℝ, 0 < ε → |p - p ^ 2| < 4 * ε := by
    intro ε hε
    obtain ⟨t, ⟨n, ht⟩, hst⟩ := (shell_local_measure_dense μ).approx s hs
      (measure_ne_top _ _) ε hε
    let U := Metric.ball (0 : Vec d) (n : ℝ)
    let z : Vec d := fun _ ↦ 2 * n + Real.sqrt d
    let V := (fun x : Vec d ↦ x - z) ⁻¹' U
    let t' := ShellField.translate z ⁻¹' t
    have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
    have hV : MeasurableSet V := (measurable_id.sub measurable_const) hU
    have ht' : MeasurableSet[ShellField.lihLocalSigma V] t' :=
      shell_translate_local_measurable z U V (fun x hx ↦ by
        simpa [V] using hx) ht
    have hsep {x y : Vec d} (hx : x ∈ U) (hy : y ∈ V) :
        Real.sqrt (d : ℝ) ≤ Book.Ch02.vecNorm (x - y) := by
      let i : Fin d := ⟨0, hd⟩
      have hx' : |x i| < (n : ℝ) := by
        have hxnorm : ‖x‖ < (n : ℝ) := by simpa [U, dist_zero_right] using hx
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) hxnorm
      have hy' : |y i - z i| < (n : ℝ) := by
        have hynorm : ‖y - z‖ < (n : ℝ) := by simpa [V, U, dist_zero_right] using hy
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - z) i) hynorm
      have hnorm : |(x - y) i| ≤ Book.Ch02.vecNorm (x - y) := by
        exact PiLp.norm_apply_le (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) i
      have hzi : z i = 2 * n + Real.sqrt d := rfl
      rw [abs_lt] at hx' hy'
      exact le_trans (by simp only [Pi.sub_apply]; rw [abs_sub_comm]; linarith [le_abs_self (y i - x i)]) hnorm
    have hind := (hJ1.range_dependence U V hU hV (fun _ _ hx hy ↦ hsep hx hy)).indepSet_of_measurableSet ht ht'
    have htm : MeasurableSet t := ShellField.lihLocalSigma_le_borel _ _ ht
    have ht'm : MeasurableSet t' := ShellField.lihLocalSigma_le_borel _ _ ht'
    have hpres : MeasurePreserving (ShellField.translate z) μ μ :=
      ⟨ShellField.measurable_translate z, hJ1.stationary z⟩
    have hmt' : μ t' = μ t := hpres.measure_preimage htm.nullMeasurableSet
    have hst' : μ (s ∆ t') = μ (s ∆ t) := by
      have he := (hinv z).symm.symmDiff (Filter.EventuallyEq.rfl : t' =ᵐ[μ] t')
      rw [measure_congr he, ← Set.preimage_symmDiff]
      exact hpres.measure_preimage (hs.symmDiff htm).nullMeasurableSet
    have hstR : μ.real (s ∆ t) < ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hst
    have hstR' : μ.real (s ∆ t') < ε := by simpa only [measureReal_def, hst'] using hstR
    have hsub : s ∆ (t ∩ t') ⊆ (s ∆ t) ∪ (s ∆ t') := by
      intro j
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union]
      tauto
    have herr : μ.real (s ∆ (t ∩ t')) < 2 * ε := by
      refine lt_of_le_of_lt ((measureReal_mono hsub).trans (measureReal_union_le _ _)) ?_
      linarith
    have hprob : μ.real (t ∩ t') = (μ.real t) ^ 2 := by
      rw [measureReal_def, hind.measure_inter_eq_mul, hmt', ENNReal.toReal_mul, pow_two]
      rfl
    have h1 := (abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet (htm.inter ht'm).nullMeasurableSet).trans_lt herr
    rw [hprob] at h1
    have h2 := (abs_measureReal_sub_le_measureReal_symmDiff hs.nullMeasurableSet htm.nullMeasurableSet).trans_lt hstR
    have hq0 : 0 ≤ μ.real t := measureReal_nonneg
    have hq1 : μ.real t ≤ 1 := measureReal_le_one
    have h3 : |p ^ 2 - (μ.real t) ^ 2| < 2 * ε := by
      rw [show p ^ 2 - (μ.real t) ^ 2 = (p - μ.real t) * (p + μ.real t) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hp0 hq0)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show p + μ.real t ≤ 2 by linarith) (abs_nonneg _))
        (by change |μ.real s - μ.real t| * 2 < 2 * ε; linarith)
    change |p - (μ.real t) ^ 2| < 2 * ε at h1
    calc |p - p ^ 2| = |(p - (μ.real t) ^ 2) + ((μ.real t) ^ 2 - p ^ 2)| := by
          congr 1
          ring
      _ ≤ |p - (μ.real t) ^ 2| + |(μ.real t) ^ 2 - p ^ 2| := abs_add_le _ _
      _ < 4 * ε := by rw [abs_sub_comm (μ.real t ^ 2)]; linarith
  have heq : p = p ^ 2 := by
    by_contra hn
    have hpos : 0 < |p - p ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hn)
    linarith [happrox (|p - p ^ 2| / 4) (by positivity)]
  have hp : p = 0 ∨ p = 1 := by
    have h : p * (p - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hp with hp | hp
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ s)).mp hp)
  · right
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (by simp)).mp
    simpa [p, measureReal_def] using hp

/-- A measurable translation-invariant scalar function of the zero shell is constant a.s. -/
theorem shell_invariant_function_ae_const
    (P : ProbabilityMeasure (ℤ → ShellField d)) (hJ1 : ShellLawJ1 d P) (hd : 0 < d)
    (f : ShellField d → ℝ) (hf : Measurable f)
    (hinv : ∀ z : Vec d, (fun j ↦ f (ShellField.translate z j)) =ᵐ[
      (ShellField.zeroShellLaw P).toMeasure] f) :
    ∃ c : ℝ, f =ᵐ[(ShellField.zeroShellLaw P).toMeasure] fun _ ↦ c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have h := shell_invariant_event_zero_or_one P hJ1 hd (f ⁻¹' U) (hf hU)
    (fun z ↦ (hinv z).mono fun j hj ↦ by
      simp only [Set.mem_preimage, hj])
  rcases h with h | h
  · right
    rw [ae_iff]
    simpa only [not_not, Set.preimage] using h
  · left
    exact (ae_iff_measure_eq (hf hU).nullMeasurableSet).mpr (by simpa only [Set.preimage, measure_univ] using h)

end AZCondensed
