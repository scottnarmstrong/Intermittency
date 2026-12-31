module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Moments
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Scalar
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Second.Spectrum.Basic
import Mathlib.Probability.Independence.Integration

/-! # The law of the single-shell tilt

Step D2 of `sections/13-bshells.tex` (lines 175–200): the tilted law `P̂₀` of `𝐣₀`, with density
`∏_{z ∈ Z} e^{β X_z} / E e^{β X_z}`. The key fact is `integral_mul_tiltDensity_eq`: for a function
of the values of the shell on a set `U`, only the sites whose cubes are at distance less than `√d`
from `U` count. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ}

/-- The density `e^{β X_z} / E e^{β X_z}` of one site. -/
@[expose] noncomputable def siteDensity (M : ABKModel d) (β : ℝ) (A : Mat d) (z : Fin d → ℤ)
    (j : ShellField d) : ℝ :=
  Real.exp (β * siteObs A z j) /
    ∫ j, Real.exp (β * siteObs A z j) ∂(ShellField.zeroShellLaw M.P).toMeasure

/-- The density of the tilted law. -/
@[expose] noncomputable def tiltDensity (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (j : ShellField d) : ℝ :=
  ∏ z ∈ Z, siteDensity M β (A z) z j

/-- The tilted law `P̂₀` of the shell. -/
@[expose] noncomputable def shellTilt (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) : Measure (ShellField d) :=
  (ShellField.zeroShellLaw M.P).toMeasure.withDensity fun j ↦ ENNReal.ofReal (tiltDensity M β Z A j)

/-- The union of the cubes of finitely many sites. -/
@[expose] def siteUnion (Z : Finset (Fin d → ℤ)) : Set (Vec d) := ⋃ z ∈ Z, siteCube z

theorem measurableSet_siteUnion (Z : Finset (Fin d → ℤ)) : MeasurableSet (siteUnion Z) :=
  Z.measurableSet_biUnion fun z _ ↦ measurableSet_siteCube z

theorem mem_siteUnion {Z : Finset (Fin d → ℤ)} {y : Vec d} :
    y ∈ siteUnion Z ↔ ∃ z ∈ Z, y ∈ siteCube z := by
  simp [siteUnion]

theorem siteDensity_nonneg (M : ABKModel d) (β : ℝ) (A : Mat d) (z : Fin d → ℤ)
    (j : ShellField d) : 0 ≤ siteDensity M β A z j :=
  div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

theorem tiltDensity_nonneg (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) (j : ShellField d) : 0 ≤ tiltDensity M β Z A j :=
  Finset.prod_nonneg fun z _ ↦ siteDensity_nonneg M β (A z) z j

theorem measurable_siteDensity_fieldSigma (M : ABKModel d) (β : ℝ) (A : Mat d) (z : Fin d → ℤ) :
    Measurable[fieldSigma (siteCube z)] (siteDensity M β A z) :=
  (((measurable_siteObs_fieldSigma A z).const_mul β).exp).div_const _

theorem measurable_siteDensity (M : ABKModel d) (β : ℝ) (A : Mat d) (z : Fin d → ℤ) :
    Measurable (siteDensity M β A z) :=
  (measurable_siteDensity_fieldSigma M β A z).mono (fieldSigma_le _) le_rfl

theorem measurable_tiltDensity_fieldSigma (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) : Measurable[fieldSigma (siteUnion Z)] (tiltDensity M β Z A) := by
  let _ : MeasurableSpace (ShellField d) := fieldSigma (siteUnion Z)
  exact Finset.measurable_fun_prod _ fun z hz ↦ (measurable_siteDensity_fieldSigma M β (A z) z).mono
    (fieldSigma_mono fun y hy ↦ mem_siteUnion.2 ⟨z, hz, hy⟩) le_rfl

theorem measurable_tiltDensity (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Mat d) : Measurable (tiltDensity M β Z A) :=
  (measurable_tiltDensity_fieldSigma M β Z A).mono (fieldSigma_le _) le_rfl

/-- The moments of the density of one site. -/
theorem siteDensity_moments (M : ABKModel d) {A : Mat d} (hA : IsTiltMatrix A) (z : Fin d → ℤ)
    {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    MemLp (siteDensity M β A z) 2 (ShellField.zeroShellLaw M.P).toMeasure ∧
      ∫ j, siteDensity M β A z j ∂(ShellField.zeroShellLaw M.P).toMeasure = 1 ∧
      ∫ j, siteDensity M β A z j ^ 2 ∂(ShellField.zeroShellLaw M.P).toMeasure ≤
        Real.exp (8 * momentConst * β ^ 2) ∧
      ∫ j, (siteDensity M β A z j - 1) ^ 2 ∂(ShellField.zeroShellLaw M.P).toMeasure ≤
        8 * momentConst * β ^ 2 :=
  density_moments (measurable_siteObs A z) (lintegral_exp_siteObs_sq_le M hA z)
    (integral_siteObs M A z) hβ hβ₁

/-- Functions of the shell on separated sets are independent. -/
theorem indepFun_of_separated {M : ABKModel d} (hs : PointRangeDependence M) {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : ∀ x ∈ U, ∀ y ∈ V, Real.sqrt d ≤ vecNorm (x - y)) {F G : ShellField d → ℝ}
    (hF : Measurable[fieldSigma U] F) (hG : Measurable[fieldSigma V] G) :
    IndepFun F G (ShellField.zeroShellLaw M.P).toMeasure :=
  indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_fieldSigma hs hU hV h)
    hG.comap_le) hF.comap_le

theorem le_vecNorm_sub_of_mem_siteCube {z w : Fin d → ℤ} (h : z ≠ w) {x y : Vec d}
    (hx : x ∈ siteCube z) (hy : y ∈ siteCube w) : Real.sqrt d ≤ vecNorm (x - y) := by
  have h₁ := le_vecNorm_sub_of_near h (x := x) (y := y)
    (by linarith [mem_siteCube.1 hx, spacing_ge d, Real.sqrt_nonneg (d : ℝ)]) hy
  linarith [Real.sqrt_nonneg (d : ℝ)]

/-- The density has mean one, and its second moment is at most `e^{C₀ β² #Z}` (Step D2(a)). -/
theorem tiltDensity_moments {M : ABKModel d} (hs : PointRangeDependence M)
    {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) {β : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) :
    MemLp (tiltDensity M β Z A) 2 (ShellField.zeroShellLaw M.P).toMeasure ∧
      ∫ j, tiltDensity M β Z A j ∂(ShellField.zeroShellLaw M.P).toMeasure = 1 ∧
      ∫ j, tiltDensity M β Z A j ^ 2 ∂(ShellField.zeroShellLaw M.P).toMeasure ≤
        Real.exp (8 * momentConst * β ^ 2 * Z.card) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    have : tiltDensity M β ∅ A = fun _ ↦ 1 := funext fun j ↦ Finset.prod_empty
    simp [this, memLp_const]
  | insert z Z hz ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw)
    obtain ⟨k₁, k₂, k₃, -⟩ := siteDensity_moments M (hA z (Finset.mem_insert_self _ _)) z hβ hβ₁
    have e : tiltDensity M β (insert z Z) A =
        fun j ↦ siteDensity M β (A z) z j * tiltDensity M β Z A j :=
      funext fun j ↦ Finset.prod_insert hz
    have hi : IndepFun (siteDensity M β (A z) z) (tiltDensity M β Z A)
        (ShellField.zeroShellLaw M.P).toMeasure := by
      refine indepFun_of_separated hs (measurableSet_siteCube z) (measurableSet_siteUnion Z)
        (fun x hx y hy ↦ ?_) (measurable_siteDensity_fieldSigma M β (A z) z)
        (measurable_tiltDensity_fieldSigma M β Z A)
      obtain ⟨w, hw, hy⟩ := mem_siteUnion.1 hy
      exact le_vecNorm_sub_of_mem_siteCube (ne_of_mem_of_not_mem hw hz).symm hx hy
    have km : AEStronglyMeasurable (siteDensity M β (A z) z)
        (ShellField.zeroShellLaw M.P).toMeasure :=
      (measurable_siteDensity M β (A z) z).aestronglyMeasurable
    have hm : AEStronglyMeasurable (tiltDensity M β Z A) (ShellField.zeroShellLaw M.P).toMeasure :=
      (measurable_tiltDensity M β Z A).aestronglyMeasurable
    have hi₂ := hi.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hint := hi₂.integrable_mul k₁.integrable_sq h₁.integrable_sq
    have hprod := hi₂.integral_mul_eq_mul_integral (km.pow 2) (hm.pow 2)
    have hsq (j : ShellField d) : (siteDensity M β (A z) z j * tiltDensity M β Z A j) ^ 2 =
        siteDensity M β (A z) z j ^ 2 * tiltDensity M β Z A j ^ 2 := mul_pow _ _ _
    rw [e]
    refine ⟨(memLp_two_iff_integrable_sq (km.mul hm)).2 (hint.congr (.of_forall fun j ↦
      (hsq j).symm)), ?_, ?_⟩
    · refine (hi.integral_mul_eq_mul_integral km hm).trans ?_
      rw [k₂, h₂, one_mul]
    · simp only [hsq]
      refine hprod.le.trans ((mul_le_mul k₃ h₃ (integral_nonneg fun _ ↦ sq_nonneg _)
        (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add, Finset.card_insert_of_notMem hz]
      push_cast
      ring_nf

/-- **Localization of the tilt.** For a function of the values of the shell on `U`, only the sites
near `U` count. -/
theorem integral_mul_tiltDensity_eq {M : ABKModel d} (hs : PointRangeDependence M)
    {Z I : Finset (Fin d → ℤ)} (hI : I ⊆ Z) {A : (Fin d → ℤ) → Mat d}
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2)
    {U : Set (Vec d)} (hU : MeasurableSet U)
    (h : ∀ x ∈ U, ∀ z ∈ Z, z ∉ I → ∀ y ∈ siteCube z, Real.sqrt d ≤ vecNorm (x - y))
    {F : ShellField d → ℝ} (hF : Measurable[fieldSigma U] F) :
    ∫ j, F j * tiltDensity M β Z A j ∂(ShellField.zeroShellLaw M.P).toMeasure =
      ∫ j, F j * tiltDensity M β I A j ∂(ShellField.zeroShellLaw M.P).toMeasure := by
  classical
  have e (j : ShellField d) : F j * tiltDensity M β Z A j =
      F j * tiltDensity M β I A j * tiltDensity M β (Z \ I) A j := by
    rw [mul_assoc, tiltDensity, ← Finset.prod_sdiff hI, mul_comm (∏ z ∈ Z \ I, _)]
    rfl
  have hm : Measurable[fieldSigma (U ∪ siteUnion I)] fun j ↦ F j * tiltDensity M β I A j :=
    (hF.mono (fieldSigma_mono Set.subset_union_left) le_rfl).mul
      ((measurable_tiltDensity_fieldSigma M β I A).mono
        (fieldSigma_mono Set.subset_union_right) le_rfl)
  have hi : IndepFun (fun j ↦ F j * tiltDensity M β I A j) (tiltDensity M β (Z \ I) A)
      (ShellField.zeroShellLaw M.P).toMeasure := by
    refine indepFun_of_separated hs (hU.union (measurableSet_siteUnion I))
      (measurableSet_siteUnion _) (fun x hx y hy ↦ ?_) hm
      (measurable_tiltDensity_fieldSigma M β (Z \ I) A)
    obtain ⟨w, hw, hy⟩ := mem_siteUnion.1 hy
    obtain ⟨hw, hw'⟩ := Finset.mem_sdiff.1 hw
    rcases hx with hx | hx
    · exact h x hx w hw hw' y hy
    · obtain ⟨z, hz, hx⟩ := mem_siteUnion.1 hx
      exact le_vecNorm_sub_of_mem_siteCube (ne_of_mem_of_not_mem hz hw') hx hy
  simp only [e]
  refine (hi.integral_mul_eq_mul_integral
    (hm.mono (fieldSigma_le _) le_rfl).aestronglyMeasurable
    (measurable_tiltDensity M β _ A).aestronglyMeasurable).trans ?_
  rw [(tiltDensity_moments hs (fun z hz ↦ hA z (Finset.mem_sdiff.1 hz).1) hβ hβ₁).2.1, mul_one]

end QuenchedIntermittency.ShellTilt
