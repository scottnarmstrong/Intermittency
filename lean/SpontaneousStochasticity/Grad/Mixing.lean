module

public import SpontaneousStochasticity.Ergodic.ShellStationarity
import SpontaneousStochasticity.Shell.SampleSpace
import SpontaneousStochasticity.Shell.WindowIndependence
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! # Mixing of the shell shifts

Events in the finite shell windows approximate every measurable event in
probability. The approximation error is uniform over translations.
-/

public section

namespace SpontaneousStochasticity.Grad

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Homogenization.Book.Ch02 MeasureTheory
  ProbabilityTheory Set
open scoped ENNReal symmDiff Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private def window (d n : ℕ) : Set (Vec d) := {x | vecNorm x < n}

private noncomputable def windowSigma (d n : ℕ) : MeasurableSpace (ShellSequence d) :=
  Shell.lowerSigma n (window d n)

private theorem windowSigma_mono {n m : ℕ} (h : n ≤ m) :
    windowSigma d n ≤ windowSigma d m :=
  Shell.restrictionSigma_mono
    (Iic_subset_Iic.mpr (Int.ofNat_le.mpr h))
    (fun _ hx => lt_of_lt_of_le hx (Nat.cast_le.mpr h : (n : ℝ) ≤ m))

private theorem iSup_windowSigma :
    (⨆ n, windowSigma d n) = (inferInstance : MeasurableSpace (ShellSequence d)) := by
  refine le_antisymm (iSup_le fun n => Shell.restrictionSigma_le_ambient _ _) ?_
  rw [Shell.shellSequence_measurableSpace_eq]
  refine iSup_le fun k => iSup_le fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (vecNorm x)
  let m := max n k.toNat
  have hk : k ∈ Iic (m : ℤ) := by
    change k ≤ (m : ℤ)
    exact le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr (le_max_right _ _))
  have hx : x ∈ window d m := hn.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  refine le_trans ?_ (le_iSup (windowSigma d) m)
  change _ ≤ Shell.restrictionSigma (Iic (m : ℤ)) (window d m)
  rw [Shell.restrictionSigma_eq_iSup]
  exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

private theorem approximate_window {s : Set (ShellSequence d)}
    (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (t : Set (ShellSequence d)),
      MeasurableSet[windowSigma d n] t ∧ P.toMeasure.real (t ∆ s) < ε := by
  let C := ⋃ n : ℕ, {t : Set (ShellSequence d) | MeasurableSet[windowSigma d n] t}
  have hC : IsSetRing C := by
    constructor
    · exact mem_iUnion.2 ⟨0, @MeasurableSet.empty _ (windowSigma d 0)⟩
    · intro a b ha hb
      obtain ⟨n, hn⟩ := mem_iUnion.1 ha
      obtain ⟨m, hm⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨max n m, (windowSigma_mono (le_max_left n m) _ hn).union
        (windowSigma_mono (le_max_right n m) _ hm)⟩
    · intro a b ha hb
      obtain ⟨n, hn⟩ := mem_iUnion.1 ha
      obtain ⟨m, hm⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨max n m, (windowSigma_mono (le_max_left n m) _ hn).diff
        (windowSigma_mono (le_max_right n m) _ hm)⟩
  have hcover : ∃ D ⊆ C, D.Countable ∧ P.toMeasure (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, singleton_subset_iff.mpr (mem_iUnion.2 ⟨0, @MeasurableSet.univ _ (windowSigma d 0)⟩), ?_, ?_⟩
    · exact countable_singleton _
    · simp
  have hgen : (inferInstance : MeasurableSpace (ShellSequence d)) =
      MeasurableSpace.generateFrom C := by
    exact (iSup_windowSigma (d := d)).symm.trans
      (MeasurableSpace.generateFrom_iUnion_measurableSet (windowSigma d)).symm
  obtain ⟨D, hDC, hD, hzero⟩ := hcover
  obtain ⟨t, ht, hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hC ⟨D, hD, hDC, hzero⟩ hgen hs (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, hn⟩ := mem_iUnion.1 ht
  exact ⟨n, t, hn, (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    ENNReal.ofReal_ne_top).2 hclose |>.trans_eq (ENNReal.toReal_ofReal hε.le)⟩

private theorem window_inter_factor (hP : ShellLaw d gamma cstar P)
    {n : ℕ} {s t : Set (ShellSequence d)}
    (hs : MeasurableSet[windowSigma d n] s) (ht : MeasurableSet[windowSigma d n] t)
    {v : Vec d} (hv : Real.sqrt (d : ℝ) * (3 : ℝ) ^ (n : ℤ) + 2 * n ≤ vecNorm v) :
    P.toMeasure (s ∩ ShellField.translateSequence v ⁻¹' t) =
      P.toMeasure s * P.toMeasure t := by
  let W := (fun x : Vec d => x + v) '' window d n
  have hsep {x y : Vec d} (hx : x ∈ window d n) (hy : y ∈ W) :
      Real.sqrt (d : ℝ) * (3 : ℝ) ^ (n : ℤ) ≤ vecNorm (x - y) := by
    obtain ⟨z, hz, rfl⟩ := hy
    change vecNorm x < (n : ℝ) at hx
    change vecNorm z < (n : ℝ) at hz
    have h₁ : vecNorm (x - z) ≤ vecNorm x + vecNorm z :=
      norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 z)
    have h₂ : vecNorm v ≤ vecNorm (x - z) + vecNorm (x - (z + v)) := by
      have h := norm_sub_le (WithLp.toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 (x - (z + v)))
      change vecNorm ((x - z) - (x - (z + v))) ≤
        vecNorm (x - z) + vecNorm (x - (z + v)) at h
      simpa only [show (x - z) - (x - (z + v)) = v by abel] using h
    linarith
  have hshift : @Measurable _ _ (Shell.lowerSigma n W) (windowSigma d n)
      (ShellField.translateSequence v) := by
    apply Measurable.of_comap_le
    unfold windowSigma
    rw [Shell.lowerSigma, Shell.restrictionSigma_eq_iSup, MeasurableSpace.comap_iSup]
    refine iSup_le fun k => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hk => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hx => ?_
    rw [MeasurableSpace.comap_comp]
    change (inferInstance : MeasurableSpace (Mat d)).comap
      (fun j : ShellSequence d => j k (x + v)) ≤ Shell.lowerSigma n W
    rw [Shell.lowerSigma, Shell.restrictionSigma_eq_iSup]
    exact le_iSup_of_le k (le_iSup_of_le hk
      (le_iSup_of_le (x + v) (le_iSup_of_le (mem_image_of_mem _ hx) le_rfl)))
  have ht' : MeasurableSet t := Shell.restrictionSigma_le_ambient _ _ _ ht
  rw [(Indep_iff _ _ _).1 (Shell.indep_lowerSigma_of_separated hP n
    (U := window d n) (V := W) (fun x y hx hy => hsep (x := x) (y := y) hx hy))
    _ _ hs (hshift ht),
    (Ergodic.shellLaw_measurePreserving_translate hP v).measure_preimage ht'.nullMeasurableSet]

private theorem abs_inter_measure_sub_le {s t u : Set (ShellSequence d)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    |P.toMeasure.real (s ∩ u) - P.toMeasure.real (t ∩ u)| ≤ P.toMeasure.real (s ∆ t) := by
  refine (abs_measureReal_sub_le_measureReal_symmDiff (hs.inter hu).nullMeasurableSet
    (ht.inter hu).nullMeasurableSet).trans ?_
  rw [← inter_symmDiff_distrib_right]
  exact measureReal_mono inter_subset_left

/-- All measurable shell events mix as the Euclidean displacement tends to infinity. -/
theorem shell_measure_inter_tendsto (hP : ShellLaw d gamma cstar P)
    {s t : Set (ShellSequence d)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Tendsto (fun v : Vec d => P.toMeasure.real (s ∩ ShellField.translateSequence v ⁻¹' t))
      (comap vecNorm atTop) (𝓝 (P.toMeasure.real s * P.toMeasure.real t)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨n, a, ha, hsa⟩ := approximate_window (P := P) hs hδ
  obtain ⟨m, b, hb, htb⟩ := approximate_window (P := P) ht hδ
  let k := max n m
  have ha' := windowSigma_mono (d := d) (le_max_left n m) _ ha
  have hb' := windowSigma_mono (d := d) (le_max_right n m) _ hb
  have hA : MeasurableSet a := Shell.restrictionSigma_le_ambient _ _ _ ha
  have hB : MeasurableSet b := Shell.restrictionSigma_le_ambient _ _ _ hb
  have hn : ∀ᶠ v : Vec d in comap vecNorm atTop,
      Real.sqrt (d : ℝ) * (3 : ℝ) ^ (k : ℤ) + 2 * k ≤ vecNorm v :=
    (eventually_ge_atTop _).comap vecNorm
  filter_upwards [hn] with v hv
  let τ := ShellField.translateSequence v
  have hτ := Ergodic.shellLaw_measurePreserving_translate hP v
  have hfact : P.toMeasure.real (a ∩ τ ⁻¹' b) = P.toMeasure.real a * P.toMeasure.real b := by
    simpa only [Measure.real, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (window_inter_factor hP ha' hb' hv)
  have h₁ := abs_inter_measure_sub_le (P := P) hA hs (hτ.measurable ht)
  have h₂ := abs_inter_measure_sub_le (P := P) (hτ.measurable hB) (hτ.measurable ht) hA
  have hdiff : P.toMeasure.real ((τ ⁻¹' b) ∆ (τ ⁻¹' t)) = P.toMeasure.real (b ∆ t) := by
    rw [← preimage_symmDiff]
    exact congrArg ENNReal.toReal (hτ.measure_preimage (hB.symmDiff ht).nullMeasurableSet)
  change |P.toMeasure.real (τ ⁻¹' b ∩ a) - P.toMeasure.real (τ ⁻¹' t ∩ a)| ≤
    P.toMeasure.real ((τ ⁻¹' b) ∆ (τ ⁻¹' t)) at h₂
  rw [hdiff, inter_comm (τ ⁻¹' b) a, inter_comm (τ ⁻¹' t) a] at h₂
  have h₃ := abs_measureReal_sub_le_measureReal_symmDiff (μ := P.toMeasure)
    hA.nullMeasurableSet hs.nullMeasurableSet
  have h₄ := abs_measureReal_sub_le_measureReal_symmDiff (μ := P.toMeasure)
    hB.nullMeasurableSet ht.nullMeasurableSet
  have hprod :
      |P.toMeasure.real a * P.toMeasure.real b - P.toMeasure.real s * P.toMeasure.real t| ≤
        |P.toMeasure.real a - P.toMeasure.real s| + |P.toMeasure.real b - P.toMeasure.real t| := by
    rw [show P.toMeasure.real a * P.toMeasure.real b - P.toMeasure.real s * P.toMeasure.real t =
      (P.toMeasure.real a - P.toMeasure.real s) * P.toMeasure.real b +
        P.toMeasure.real s * (P.toMeasure.real b - P.toMeasure.real t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)
      (mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one)
  rw [Real.dist_eq]
  have h12 := abs_sub_le (P.toMeasure.real (s ∩ τ ⁻¹' t)) (P.toMeasure.real (a ∩ τ ⁻¹' t))
    (P.toMeasure.real (a ∩ τ ⁻¹' b))
  have h123 := abs_sub_le (P.toMeasure.real (s ∩ τ ⁻¹' t)) (P.toMeasure.real (a ∩ τ ⁻¹' b))
    (P.toMeasure.real s * P.toMeasure.real t)
  have h12' :
      |P.toMeasure.real (s ∩ τ ⁻¹' t) - P.toMeasure.real a * P.toMeasure.real b| ≤
        |P.toMeasure.real (a ∩ τ ⁻¹' t) - P.toMeasure.real (s ∩ τ ⁻¹' t)| +
        |P.toMeasure.real (a ∩ τ ⁻¹' b) - P.toMeasure.real (a ∩ τ ⁻¹' t)| := by
    rw [← hfact, abs_sub_comm (P.toMeasure.real (a ∩ τ ⁻¹' t))
      (P.toMeasure.real (s ∩ τ ⁻¹' t)), abs_sub_comm (P.toMeasure.real (a ∩ τ ⁻¹' b))
      (P.toMeasure.real (a ∩ τ ⁻¹' t))]
    exact h12
  rw [hfact] at h123
  change _ ≤ P.toMeasure.real (b ∆ t) at h₂
  linarith only [h₁, h₂, h₃, h₄, hsa, htb, h12', h123, hprod]

/-- Lattice-invariant events have probability zero or one. In particular
this applies to events of every invariant sub-σ-algebra of the shell law. -/
theorem shell_lattice_ergodic (hP : ShellLaw d gamma cstar P)
    (s : Set (ShellSequence d)) (hs : MeasurableSet s)
    (hinv : ∀ z : Fin d → ℤ,
      ShellField.translateSequence (Ergodic.latticeCast z) ⁻¹' s =ᵐ[P.toMeasure] s) :
    EventuallyEmptyOrUniv s (ae P.toMeasure) := by
  have hd : 0 < d := by
    obtain ⟨hp, _, _, _, _⟩ := hP
    exact (by decide : 0 < 2).trans_le hp.dimension
  let v (n : ℕ) := Ergodic.latticeCast (fun _ : Fin d => (n : ℤ))
  have hv : Tendsto v atTop (comap vecNorm atTop) := by
    apply tendsto_comap_iff.2
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    let i : Fin d := ⟨0, hd⟩
    have hi := PiLp.norm_apply_le (p := 2) (WithLp.toLp 2 (v n)) i
    change ‖(n : ℝ)‖ ≤ vecNorm (v n) at hi
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg n)] at hi
  have hm := (shell_measure_inter_tendsto hP hs hs).comp hv
  have he (n : ℕ) :
      P.toMeasure.real (s ∩ ShellField.translateSequence (v n) ⁻¹' s) = P.toMeasure.real s := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hinv (fun _ => (n : ℤ))] with ω hω
    change (ω ∈ s ∧ ω ∈ ShellField.translateSequence (v n) ⁻¹' s) = (ω ∈ s)
    change (ω ∈ ShellField.translateSequence (v n) ⁻¹' s) = (ω ∈ s) at hω
    rw [hω, and_self]
  have hconst : Tendsto (fun n : ℕ => P.toMeasure.real (s ∩
      ShellField.translateSequence (v n) ⁻¹' s)) atTop (𝓝 (P.toMeasure.real s)) :=
    tendsto_const_nhds.congr (fun n => (he n).symm)
  have heq : P.toMeasure.real s * P.toMeasure.real s = P.toMeasure.real s :=
    tendsto_nhds_unique hm hconst
  rw [eventuallyEmptyOrUniv_iff]
  rcases eq_zero_or_one_of_sq_eq_self (by rwa [sq] : P.toMeasure.real s ^ 2 = _) with h | h
  · exact Or.inr (ae_iff.mpr (by simpa only [not_not] using
      (show P.toMeasure {a | a ∈ s} = 0 from
        (measureReal_eq_zero_iff (measure_ne_top P.toMeasure s)).1 h)))
  · exact Or.inl ((mem_ae_iff_prob_eq_one hs).2
      ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top P.toMeasure s) ENNReal.one_ne_top).1
        (h.trans ENNReal.toReal_one.symm)))

end SpontaneousStochasticity.Grad
