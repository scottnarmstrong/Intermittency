module

public import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Root.CountA.Geometry
import AnomalousScaling.Root.Defs.Stability

/-!
# Measurability of the count outside the child's region

The restricted count in `sections/07-root.tex:397–399` is measurable for
both the outside σ-algebra of the child and the local σ-algebra of the parent.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_measurable_pathError_of {d : ℕ} [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (σbar : ℤ → ℝ) (T : Finset ℤ) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (z : Vec d) (i c : ℤ) (hσ : 0 < σbar i)
    {m : MeasurableSpace (ℤ → ShellField d)}
    (hm : ∀ L ∈ ({i, c} : Set ℤ), ∀ y ∈ closure (rotCube R (pathCentre T i z) i), ∀ a b,
      Measurable[m] fun ω ↦ coeffField ν L ω y a b) :
    Measurable[m] fun ω ↦ pathError ν σbar T R ω z i c := by
  let : MeasurableSpace (ℤ → ShellField d) := m
  let U := rotCube R (pathCentre T i z) i
  let f (ω : ℤ → ShellField d) (x : Vec d) := coeffField ν c ω x - coeffField ν i ω x
  let H (ω : ℤ → ShellField d) := volumeAverageMat U (f ω)
  let a (ω : ℤ → ShellField d) (x : Vec d) := coeffField ν c ω x - H ω
  have hU := rotCube_isDomain hR (pathCentre T i z) i
  have hcont (ω : ℤ → ShellField d) : Continuous (f ω) :=
    (continuous_coeffField ν c ω).sub (continuous_coeffField ν i ω)
  have hA (ω : ℤ → ShellField d) : Continuous (a ω) :=
    (continuous_coeffField ν c ω).sub continuous_const
  have hH (j k : Fin d) : Measurable fun ω ↦ H ω j k := by
    have hjoint := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (x : U) (ω : ℤ → ShellField d) ↦ f ω x j k)
      (fun ω ↦ ((hcont ω).matrix_elem j k).comp continuous_subtype_val)
      (fun (x : U) ↦ by
        have hx := subset_closure x.2
        exact ((hm c (by simp) x hx j k).sub (hm i (by simp) x hx j k)).stronglyMeasurable)
    have : IsFiniteMeasure (volume.comap (Subtype.val : U → Vec d)) := by
      refine ⟨?_⟩
      rw [comap_subtype_coe_apply hU.1.measurableSet, Set.image_univ, Subtype.range_coe]
      exact hU.2.1.measure_lt_top
    have hInt : Measurable fun ω ↦ ∫ x : U, f ω x j k ∂volume.comap Subtype.val :=
      hjoint.integral_prod_left'.measurable
    convert hInt.const_mul (volume U).toReal⁻¹ using 1
    funext ω
    exact congrArg ((volume U).toReal⁻¹ * ·)
      (integral_subtype_comap (μ := volume) hU.1.measurableSet (fun x ↦ f ω x j k)).symm
  have hs (ω : ℤ → ShellField d) (x : Vec d) (j k : Fin d) :
      f ω x k j = -f ω x j k := by
    change coeffField ν c ω x k j - coeffField ν i ω x k j =
      -(coeffField ν c ω x j k - coeffField ν i ω x j k)
    linarith only [coeffField_add_swap ν c ω x j k, coeffField_add_swap ν i ω x j k]
  have hHs (ω : ℤ → ShellField d) (j k : Fin d) : H ω k j = -H ω j k := by
    change volumeAverage U (fun x ↦ f ω x k j) = -volumeAverage U (fun x ↦ f ω x j k)
    rw [show (fun x ↦ f ω x k j) = (fun x ↦ -f ω x j k) from funext (fun x ↦ hs ω x j k),
      volumeAverage, volumeAverage, integral_neg, mul_neg]
  have hAs (ω : ℤ → ShellField d) (x : Vec d) (j k : Fin d) :
      a ω x j k + a ω x k j = 2 * ν * (1 : Mat d) j k := by
    change coeffField ν c ω x j k - H ω j k + (coeffField ν c ω x k j - H ω k j) = _
    linarith only [coeffField_add_swap ν c ω x j k, hHs ω j k]
  refine measurable_homogErrorS_of (A := a) hν hR _ _ (fun ω j k ↦ (hA ω).matrix_elem j k)
    hAs ?_ ?_ (by norm_num) hσ
  · rintro n _ ⟨p, hp, rfl⟩ y hy j k
    have hsub := perturb_subcube_subset R (pathCentre T i z) (show i - (n : ℤ) ≤ i by omega) hp
    exact (hm c (by simp) y (closure_mono hsub hy) j k).sub (hH j k)
  · intro ω
    refine isUniformlyElliptic_rotCube_of_continuousOn hR hν (hA ω).continuousOn fun y _ ↦ ?_
    ext j k
    change (a ω y j k + a ω y k j) / 2 = ν * (1 : Mat d) j k
    rw [hAs]
    ring

/-- The far count in the heredity proof is measurable for the intersection
of the child's outside σ-algebra and the parent's local σ-algebra. -/
theorem measurable_countA_farCount {d : ℕ} [NeZero d] (M : ABKModel d)
    {σbar : ℤ → ℝ} (hσ : ∀ i, 0 < σbar i) (T : Finset ℤ) {V₀ V₁ : Window d}
    (hR : V₀.rot = V₁.rot) (hscale : V₁.scale ≤ V₀.scale) {c₀ : ℤ} (hc₀ : V₀.scale ≤ c₀)
    (δ : ℝ) (ε : ℤ → ℝ) :
    Measurable[outsideSigma M V₁ ⊓ localSigma M V₀ c₀] fun ω ↦
      badScaleCount M.nu σbar T (V₀.rot : Mat d) ω V₁.scale c₀
        (matVecMul (V₀.rot : Mat d) ⁻¹' V₀.nbhd (rhoC d) \
          matVecMul (V₁.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d)) δ ε := by
  classical
  let m := outsideSigma M V₁ ⊓ localSigma M V₀ c₀
  let : MeasurableSpace (ℤ → ShellField d) := m
  refine Measurable.iSup fun l ↦ Measurable.iSup fun hl ↦ Measurable.iSup fun z ↦
    Measurable.iSup fun hz ↦ ENNReal.measurable_ofReal.comp (Measurable.sub_const ?_ _)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun i hi ↦ Measurable.ite
    (measurableSet_lt measurable_const ?_) measurable_const measurable_const
  have hi₁ := (Finset.mem_Icc.1 hi).2
  have hi₀ := hi₁.trans hscale
  refine countA_measurable_pathError_of M.nu_pos σbar T V₀.rot.2 _ i c₀ (hσ i)
    fun L hL y hy j k ↦ ?_
  have hLc : L ≤ c₀ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl
    · exact hi₀.trans hc₀
    · exact le_rfl
  have hloc := V₀.closure_rotCube_pathCentre_subset (T := T) hi₀ hz.1 hy
  rw [hR] at hy
  have hout : y ∉ closure (V₁.nbhd (rho2 d)) :=
    fun h ↦ Set.disjoint_left.1 (V₁.countA_pathCube_disjoint_nbhd T hi₁ hz.2) hy h
  exact measurable_iff_comap_le.2 (le_inf
    (measurable_iff_comap_le.1 (measurable_coeffField_outsideSigma M M.nu V₁ L hout j k))
    (measurable_iff_comap_le.1 (measurable_coeffField_sigmaLE M M.nu hLc hloc j k)))

end AnomalousScaling.Root
