module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Law
import IntermittentField.Exponents.Dimension.Kernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Probability.Independence.Integration

/-! # Locality and independence of the tilted shell

Step D2(a), (b), (c) of `sections/13-bshells.tex` (lines 189–200): the tilted law is a probability
measure, has the law of `𝐣₀` at distance `√d` from the cubes of the sites, makes the values on sets
at distance `6√d` independent, and costs at most a square root on events which see one site. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ} {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

theorem shellTilt_absolutelyContinuous (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) :
    shellTilt M β Z A ≪ (ShellField.zeroShellLaw M.P).toMeasure :=
  withDensity_absolutelyContinuous _ _

theorem integral_shellTilt (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (F : ShellField d → ℝ) :
    ∫ j, F j ∂shellTilt M β Z A =
      ∫ j, F j * tiltDensity M β Z A j ∂(ShellField.zeroShellLaw M.P).toMeasure := by
  rw [shellTilt, integral_withDensity_eq_integral_toReal_smul
    (measurable_tiltDensity M β Z A).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun j ↦ ?_)
  simp only [ENNReal.toReal_ofReal (tiltDensity_nonneg M β Z A j), smul_eq_mul, mul_comm]

/-- The tilted law is a probability measure. -/
theorem isProbabilityMeasure_shellTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    IsProbabilityMeasure (shellTilt M β Z A) := by
  obtain ⟨h₁, h₂, -⟩ := tiltDensity_moments hs hA hβ hβ₁
  refine ⟨?_⟩
  rw [shellTilt, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h₁.integrable one_le_two)
      (.of_forall (tiltDensity_nonneg M β Z A)), h₂, ENNReal.ofReal_one]

/-- Square-integrable functions are integrable for the tilted law. -/
theorem integrable_shellTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {F : ShellField d → ℝ}
    (hF : MemLp F 2 (ShellField.zeroShellLaw M.P).toMeasure) :
    Integrable F (shellTilt M β Z A) := by
  have h := (tiltDensity_moments hs hA hβ hβ₁).1
  rw [shellTilt, integrable_withDensity_iff (measurable_tiltDensity M β Z A).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hF.integrable_mul h).congr (.of_forall fun j ↦ ?_)
  simp only [Pi.mul_apply, ENNReal.toReal_ofReal (tiltDensity_nonneg M β Z A j)]

theorem measureReal_shellTilt (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) {E : Set (ShellField d)} (hE : MeasurableSet E) :
    (shellTilt M β Z A).real E = ∫ j, E.indicator (fun _ ↦ (1 : ℝ)) j * tiltDensity M β Z A j
      ∂(ShellField.zeroShellLaw M.P).toMeasure := by
  rw [← integral_shellTilt, integral_indicator_const _ hE, smul_eq_mul, mul_one]

/-- Localization of the tilted law: on events of the values on `U`, only the sites near `U`
count. -/
theorem measureReal_shellTilt_eq (hs : PointRangeDependence M) {I : Finset (Fin d → ℤ)}
    (hI : I ⊆ Z) (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2)
    {U : Set (Vec d)} (hU : MeasurableSet U)
    (h : ∀ x ∈ U, ∀ z ∈ Z, z ∉ I → ∀ y ∈ siteCube z, Real.sqrt d ≤ vecNorm (x - y))
    {E : Set (ShellField d)} (hE : MeasurableSet[fieldSigma U] E) :
    (shellTilt M β Z A).real E = (shellTilt M β I A).real E := by
  have hE' := fieldSigma_le U _ hE
  rw [measureReal_shellTilt M β Z A hE', measureReal_shellTilt M β I A hE']
  exact integral_mul_tiltDensity_eq hs hI hA hβ hβ₁ hU h (measurable_const.indicator hE)

theorem shellTilt_empty (M : ABKModel d) (β : ℝ) (A : (Fin d → ℤ) → Mat d) :
    shellTilt M β ∅ A = (ShellField.zeroShellLaw M.P).toMeasure := by
  simp [shellTilt, tiltDensity]

/-- Step D2(b), first assertion: at distance `√d` from the cubes of the sites the values of the
shell have the same law under both measures. -/
theorem shellTilt_apply_eq_of_far (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {V : Set (Vec d)}
    (hV : MeasurableSet V) (h : ∀ x ∈ V, ∀ z ∈ Z, ∀ y ∈ siteCube z, Real.sqrt d ≤ vecNorm (x - y))
    {E : Set (ShellField d)} (hE : MeasurableSet[fieldSigma V] E) :
    shellTilt M β Z A E = (ShellField.zeroShellLaw M.P).toMeasure E := by
  have := isProbabilityMeasure_shellTilt hs hA hβ hβ₁
  rw [← measureReal_eq_measureReal_iff, measureReal_shellTilt_eq hs (Finset.empty_subset Z) hA hβ
    hβ₁ hV (fun x hx z hz _ ↦ h x hx z hz) hE, shellTilt_empty]

/-- Two points of one site cube are at distance at most `√d`. -/
private theorem vecNorm_sub_le_of_mem_siteCube {z : Fin d → ℤ} {x y : Vec d} (hx : x ∈ siteCube z)
    (hy : y ∈ siteCube z) : vecNorm (x - y) ≤ Real.sqrt d := by
  refine (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
  have h := norm_sub_le_norm_sub_add_norm_sub x (site z) y
  rw [norm_sub_rev (site z) y] at h
  linarith [mem_siteCube.1 hx, mem_siteCube.1 hy]

private theorem vecNorm_triangle (x y z : Vec d) :
    vecNorm (x - z) ≤ vecNorm (x - y) + vecNorm (y - z) := by
  have h : vecNorm (x - y + (y - z)) ≤ vecNorm (x - y) + vecNorm (y - z) :=
    norm_add_le (WithLp.toLp 2 (x - y)) (WithLp.toLp 2 (y - z))
  rwa [sub_add_sub_cancel] at h

private theorem vecNorm_rev (x y : Vec d) : vecNorm (x - y) = vecNorm (y - x) :=
  norm_sub_rev (WithLp.toLp 2 x) (WithLp.toLp 2 y)

private theorem vecNorm_zero : vecNorm (0 : Vec d) = 0 := norm_zero (E := EuclideanSpace ℝ (Fin d))

/-- Step D2(b), second assertion: the values of the shell on two sets at distance `6√d` are
independent under the tilted law. -/
theorem indep_shellTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {V W : Set (Vec d)}
    (hV : MeasurableSet V) (hW : MeasurableSet W)
    (h : ∀ x ∈ V, ∀ y ∈ W, 6 * Real.sqrt d ≤ vecNorm (x - y)) :
    Indep (fieldSigma V) (fieldSigma W) (shellTilt M β Z A) := by
  classical
  have := isProbabilityMeasure_shellTilt hs hA hβ hβ₁
  have hd := Real.sqrt_nonneg (d : ℝ)
  let near (S : Set (Vec d)) : Finset (Fin d → ℤ) :=
    {z ∈ Z | ∃ x ∈ S, ∃ y ∈ siteCube z, vecNorm (x - y) < Real.sqrt d}
  have hnear (S : Set (Vec d)) (x : Vec d) (hx : x ∈ S) (z : Fin d → ℤ) (hz : z ∈ Z)
      (hz' : z ∉ near S) (y : Vec d) (hy : y ∈ siteCube z) : Real.sqrt d ≤ vecNorm (x - y) :=
    not_lt.1 fun hc ↦ hz' (Finset.mem_filter.2 ⟨hz, x, hx, y, hy, hc⟩)
  have hsub (S : Set (Vec d)) : near S ⊆ Z := Finset.filter_subset _ _
  -- The sets with the cubes of their near sites are separated.
  have hsep : ∀ x ∈ V ∪ siteUnion (near V), ∀ y ∈ W ∪ siteUnion (near W),
      Real.sqrt d ≤ vecNorm (x - y) := by
    have hclose (S : Set (Vec d)) (x : Vec d) (hx : x ∈ S ∪ siteUnion (near S)) :
        ∃ s ∈ S, vecNorm (x - s) ≤ 2 * Real.sqrt d := by
      rcases hx with hx | hx
      · exact ⟨x, hx, by rw [sub_self, vecNorm_zero]; positivity⟩
      · obtain ⟨z, hz, hx⟩ := mem_siteUnion.1 hx
        obtain ⟨-, s, hs, q, hq, hsq⟩ := Finset.mem_filter.1 hz
        rw [vecNorm_rev] at hsq
        exact ⟨s, hs, by linarith [vecNorm_triangle x q s, vecNorm_sub_le_of_mem_siteCube hx hq]⟩
    intro x hx y hy
    obtain ⟨v, hv, hxv⟩ := hclose V x hx
    obtain ⟨w, hw, hyw⟩ := hclose W y hy
    rw [vecNorm_rev] at hxv
    linarith [h v hv w hw, vecNorm_triangle v x w, vecNorm_triangle x y w]
  have hdisj : Disjoint (near V) (near W) := by
    refine Finset.disjoint_left.2 fun z hz hz' ↦ ?_
    have hc : site z ∈ siteCube z := mem_siteCube.2 (by rw [sub_self, norm_zero]; norm_num)
    have h₁ := hsep _ (.inr (mem_siteUnion.2 ⟨z, hz, hc⟩)) _ (.inr (mem_siteUnion.2 ⟨z, hz', hc⟩))
    obtain ⟨-, s, hs, q, hq, hsq⟩ := Finset.mem_filter.1 hz
    rw [sub_self, vecNorm_zero] at h₁
    have h₂ : 0 ≤ vecNorm (s - q) := vecNorm_nonneg _
    linarith
  rw [Indep_iff]
  intro E F hE hF
  have hE' := fieldSigma_le V _ hE
  have hF' := fieldSigma_le W _ hF
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  change (shellTilt M β Z A).real (E ∩ F) = (shellTilt M β Z A).real E * (shellTilt M β Z A).real F
  rw [measureReal_shellTilt_eq hs (hsub V) hA hβ hβ₁ hV (hnear V) hE,
    measureReal_shellTilt_eq hs (hsub W) hA hβ hβ₁ hW (hnear W) hF,
    measureReal_shellTilt_eq hs (Finset.union_subset (hsub V) (hsub W)) hA hβ hβ₁ (hV.union hW)
      (fun x hx z hz hz' ↦ ?_)
      (MeasurableSet.inter (fieldSigma_mono Set.subset_union_left _ hE)
        (fieldSigma_mono Set.subset_union_right _ hF)),
    measureReal_shellTilt _ _ _ _ (hE'.inter hF'), measureReal_shellTilt _ _ _ _ hE',
    measureReal_shellTilt _ _ _ _ hF']
  · have hm (S : Set (Vec d)) {G : Set (ShellField d)} (hG : MeasurableSet[fieldSigma S] G) :
        Measurable[fieldSigma (S ∪ siteUnion (near S))] fun j ↦
          G.indicator (fun _ ↦ (1 : ℝ)) j * tiltDensity M β (near S) A j :=
      (measurable_const.indicator (fieldSigma_mono Set.subset_union_left _ hG)).mul
        ((measurable_tiltDensity_fieldSigma M β (near S) A).mono
          (fieldSigma_mono Set.subset_union_right) le_rfl)
    have hi := indepFun_of_separated hs (hV.union (measurableSet_siteUnion _))
      (hW.union (measurableSet_siteUnion _)) hsep (hm V hE) (hm W hF)
    refine Eq.trans (integral_congr_ae (.of_forall fun j ↦ ?_)) (hi.integral_mul_eq_mul_integral
      ((hm V hE).mono (fieldSigma_le _) le_rfl).aestronglyMeasurable
      ((hm W hF).mono (fieldSigma_le _) le_rfl).aestronglyMeasurable)
    simp only [tiltDensity, Finset.prod_union hdisj, Pi.mul_apply]
    by_cases h₁ : j ∈ E <;> by_cases h₂ : j ∈ F <;> simp [h₁, h₂]
  · rcases hx with hx | hx
    · exact hnear V x hx z hz fun hc ↦ hz' (Finset.mem_union_left _ hc)
    · exact hnear W x hx z hz fun hc ↦ hz' (Finset.mem_union_right _ hc)

/-- Step D2(c): an event of the values of the shell on a set near at most one site costs at most a
square root. -/
theorem measureReal_shellTilt_le_sqrt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {U : Set (Vec d)}
    (hU : MeasurableSet U) {I : Finset (Fin d → ℤ)} (hI : I ⊆ Z) (hI₁ : I.card ≤ 1)
    (h : ∀ x ∈ U, ∀ z ∈ Z, z ∉ I → ∀ y ∈ siteCube z, Real.sqrt d ≤ vecNorm (x - y))
    {E : Set (ShellField d)} (hE : MeasurableSet[fieldSigma U] E) :
    (shellTilt M β Z A).real E ≤ Real.exp (momentConst) *
      Real.sqrt ((ShellField.zeroShellLaw M.P).toMeasure.real E) := by
  have hE' := fieldSigma_le U _ hE
  have hK := momentConst_pos
  obtain ⟨h₁, -, h₂⟩ := tiltDensity_moments hs (fun z hz ↦ hA z (hI hz)) hβ hβ₁
  have hind : MemLp (E.indicator fun _ ↦ (1 : ℝ)) 2 (ShellField.zeroShellLaw M.P).toMeasure :=
    memLp_indicator_const 2 hE' 1 (.inr (measure_ne_top _ _))
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (μ := (ShellField.zeroShellLaw M.P).toMeasure) Real.HolderConjugate.two_two
    (f := E.indicator fun _ ↦ (1 : ℝ)) (g := tiltDensity M β I A)
    (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (.of_forall (tiltDensity_nonneg M β I A)) (by simpa using hind) (by simpa using h₁)
  rw [measureReal_shellTilt_eq hs hI hA hβ hβ₁ hU h hE, measureReal_shellTilt _ _ _ _ hE']
  refine hCS.trans ?_
  have e : ∫ j, E.indicator (fun _ ↦ (1 : ℝ)) j ^ (2 : ℝ) ∂(ShellField.zeroShellLaw M.P).toMeasure =
      (ShellField.zeroShellLaw M.P).toMeasure.real E := by
    rw [← mul_one ((ShellField.zeroShellLaw M.P).toMeasure.real E), ← smul_eq_mul,
      ← integral_indicator_const _ hE']
    refine integral_congr_ae (.of_forall fun j ↦ ?_)
    by_cases hj : j ∈ E <;> simp [hj]
  rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  simp only [Real.rpow_ofNat]
  refine h₂.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hc : (I.card : ℝ) ≤ 1 := by exact_mod_cast hI₁
  have hb : β ^ 2 ≤ 1 / 4 := by nlinarith only [hβ, hβ₁]
  have : β ^ 2 * I.card ≤ 1 / 4 * 1 := mul_le_mul hb hc (Nat.cast_nonneg _) (by norm_num)
  push_cast
  nlinarith only [this, hK]

end QuenchedIntermittency.ShellTilt
