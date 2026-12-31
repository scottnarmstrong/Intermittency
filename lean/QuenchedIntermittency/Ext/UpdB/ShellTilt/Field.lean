module

public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Law
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Weighted.TransferB.Shells
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Independence
import QuenchedIntermittency.Separation.CameronMartin.Shells

/-! # The mean field of the single-shell tilt

Step D2(c), (d) of `sections/13-bshells.tex` (lines 200–203): the Gaussian tail of the size of the
shell on a unit cube under the tilted law, and the mean field `𝐟 = E_{P̂₀} 𝐣₀`, a shell field which
vanishes off the blocks `B_z` and has `C²` size `C₁ β`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ} {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

/-- Step D2(c): the size of the shell on a unit cube keeps a Gaussian tail under the tilted law.
Here `shellSize` has the weights `1, 1, 1` on the three suprema, where `S(Q)` has `1, √d, d`. -/
theorem measureReal_lt_shellSize_le (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (x : Vec d) {t : ℝ}
    (ht : 1 ≤ t) :
    (shellTilt M β Z A).real {j | ENNReal.ofReal t < shellSize M.gamma 0 (cube x 0) j} ≤
      Real.exp momentConst * Real.exp (-(t ^ 2 / 2)) := by
  classical
  let U : Set (Vec d) := cube x 0
  have hU : IsOpen U := by
    have e : U = Metric.ball x ((3 : ℝ) ^ (0 : ℤ) / 2) := Set.ext fun y ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      exact mem_cube_iff_norm_sub_lt
    rw [e]
    exact Metric.isOpen_ball
  let I : Finset (Fin d → ℤ) := {z ∈ Z | ∃ u ∈ U, ∃ y ∈ siteCube z, vecNorm (u - y) < Real.sqrt d}
  have hc : ∀ z ∈ I, ‖x - site z‖ < (spacing d : ℝ) / 2 := fun z hz ↦ by
    obtain ⟨-, u, hu, y, hy, h⟩ := Finset.mem_filter.1 hz
    have h₁ := norm_sub_site_lt_of_mem_siteBlock (z := z) ⟨y, hy, h⟩
    have h₂ := norm_sub_le_norm_sub_add_norm_sub x u (site z)
    have h₃ := mem_cube_iff_norm_sub_lt.1 hu
    rw [zpow_zero, norm_sub_rev] at h₃
    linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)]
  have hE : MeasurableSet[fieldSigma U]
      {j | ENNReal.ofReal t < shellSize M.gamma 0 (cube x 0) j} := by
    let _ : MeasurableSpace (ShellField d) := fieldSigma U
    exact measurableSet_lt measurable_const (Weighted.measurable_shellSize_of_eval (j := id)
      M.gamma 0 hU subset_rfl fun y hy a b ↦ measurable_eval_fieldSigma hy a b)
  refine (measureReal_shellTilt_le_sqrt hs hA hβ hβ₁ hU.measurableSet (I := I)
    (Finset.filter_subset _ _) (Finset.card_le_one.2 fun z hz w hw ↦
      eq_of_near (hc z hz).le (hc w hw)) (fun u hu z hz hz' y hy ↦ not_lt.1 fun h ↦
        hz' (Finset.mem_filter.2 ⟨hz, u, hu, y, hy, h⟩)) hE).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩)
    (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(t ^ 2 / 2) = -t ^ 2 by push_cast; ring]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  change (M.P.toMeasure.map fun ω ↦ ω 0) _ ≤ _
  have hp : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  rw [Measure.map_apply hp (fieldSigma_le U _ hE)]
  refine (measure_lt_shellSize_le M 0 (n := 1) (fun _ ↦ x)
    (fun y hy ↦ Set.mem_iUnion.2 ⟨0, subset_closure hy⟩) ht).trans_eq ?_
  rw [Nat.cast_one, one_mul]

/-- The size of a shell field at a point depends only on the field near this point. -/
theorem shellWeight_congr {f g : ShellField d} {x : Vec d} (h : ∀ᶠ y in 𝓝 x, f y = g y) :
    shellWeight 0 f x = shellWeight 0 g x := by
  have h₁ : ∀ᶠ y in 𝓝 x, ShellField.deriv f y = ShellField.deriv g y := by
    filter_upwards [h.eventually_nhds] with y hy
    exact ((ShellField.hasFDerivAt f y).congr_of_eventuallyEq (hy.mono fun _ ↦ Eq.symm)).unique
      (ShellField.hasFDerivAt g y)
  have h₂ : ShellField.secondDeriv f x = ShellField.secondDeriv g x :=
    ((ShellField.deriv_hasFDerivAt f x).congr_of_eventuallyEq (h₁.mono fun _ ↦ Eq.symm)).unique
      (ShellField.deriv_hasFDerivAt g x)
  rw [shellWeight, shellWeight, h.self_of_nhds, h₁.self_of_nhds, h₂]

theorem tiltDensity_singleton (M : ABKModel d) (β : ℝ) (A : (Fin d → ℤ) → Mat d)
    (z : Fin d → ℤ) : tiltDensity M β {z} A = siteDensity M β (A z) z :=
  funext fun _ ↦ Finset.prod_singleton _ _

/-- In the cell of a site only this site counts for the mean field. -/
theorem integral_entry_shellTilt_of_near (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {z : Fin d → ℤ}
    (hz : z ∈ Z) {x : Vec d} (hx : ‖x - site z‖ ≤ (spacing d : ℝ) / 2) (a b : Fin d) :
    ∫ j : ShellField d, j x a b ∂shellTilt M β Z A =
      ∫ j : ShellField d, j x a b * siteDensity M β (A z) z j
        ∂(ShellField.zeroShellLaw M.P).toMeasure := by
  rw [integral_shellTilt, ← tiltDensity_singleton]
  refine integral_mul_tiltDensity_eq hs (Finset.singleton_subset_iff.2 hz) hA hβ hβ₁
    (measurableSet_singleton x) (fun u hu w _ hw y hy ↦ ?_)
    (measurable_eval_fieldSigma (Set.mem_singleton x) a b)
  rw [Set.mem_singleton_iff.1 hu]
  have := le_vecNorm_sub_of_near (Ne.symm fun h ↦ hw (Finset.mem_singleton.2 h)) hx hy
  linarith [Real.sqrt_nonneg (d : ℝ)]

/-- Off the blocks of the sites the mean field vanishes. -/
theorem integral_entry_shellTilt_of_far (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {x : Vec d}
    (hx : ∀ z ∈ Z, x ∉ siteBlock z) (a b : Fin d) :
    ∫ j : ShellField d, j x a b ∂shellTilt M β Z A = 0 := by
  rw [integral_shellTilt, integral_mul_tiltDensity_eq hs (Finset.empty_subset Z) hA hβ hβ₁
    (measurableSet_singleton x) (fun u hu z hz _ y hy ↦ ?_)
    (measurable_eval_fieldSigma (Set.mem_singleton x) a b)]
  · simp only [tiltDensity, Finset.prod_empty, mul_one]
    exact integral_entry M x a b
  · rw [Set.mem_singleton_iff.1 hu]
    exact le_vecNorm_sub_of_notMem (hx z hz) hy

/-- Step D2(d): the mean field `𝐟 = E_{P̂₀} 𝐣₀` of the tilted law is a shell field (`C²` and
antisymmetric), vanishes off `⋃_z B_z`, and has `|𝐟| + |∇𝐟| + |∇²𝐟| ≤ C₁ β`. -/
theorem exists_meanField :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (d : ℕ) (M : ABKModel d), PointRangeDependence M →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 →
      ∃ f : ShellField d, (∀ x a b, f x a b = ∫ j : ShellField d, j x a b ∂shellTilt M β Z A) ∧
        (∀ x, (∀ z ∈ Z, x ∉ siteBlock z) → f x = 0) ∧ ∀ x, shellWeight 0 f x ≤ C₁ * β := by
  obtain ⟨C, hC, hfield⟩ := Separation.qicm_exists_field
  have hK := momentConst_pos
  have hC₀ : 0 < C := by linarith
  refine ⟨C * Real.sqrt (8 * momentConst), by positivity, fun d M hs Z A hA β hβ hβ₁ ↦ ?_⟩
  obtain ⟨f, hf, -⟩ := hfield d M _ (tiltDensity_moments hs hA hβ hβ₁).1
  have hf' (x : Vec d) (a b : Fin d) :
      f x a b = ∫ j : ShellField d, j x a b ∂shellTilt M β Z A := by
    rw [hf, integral_shellTilt]
  have hfar (x : Vec d) (hx : ∀ z ∈ Z, x ∉ siteBlock z) : f x = 0 :=
    Matrix.ext fun a b ↦ (hf' x a b).trans
      (integral_entry_shellTilt_of_far hs hA hβ hβ₁ hx a b)
  refine ⟨f, hf', hfar, fun x ↦ ?_⟩
  by_cases hx : ∃ z ∈ Z, ‖x - site z‖ < (spacing d : ℝ) / 2
  · obtain ⟨z, hz, hx⟩ := hx
    obtain ⟨m₁, -, -, m₂⟩ := siteDensity_moments M (hA z hz) z hβ hβ₁
    obtain ⟨g, hg, hg'⟩ := hfield d M (fun j ↦ siteDensity M β (A z) z j - 1)
      (m₁.sub (memLp_const 1))
    have hop : IsOpen {y : Vec d | ‖y - site z‖ < (spacing d : ℝ) / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    rw [shellWeight_congr (g := g) ?_]
    · refine (hg' x).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt m₂).trans_eq ?_) hC₀.le
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hβ]
    · filter_upwards [hop.mem_nhds hx] with y hy
      refine Matrix.ext fun a b ↦ ?_
      have hL := (memLp_two_of_exp_sq (ShellField.measurable_eval_entry y a b)
        (lintegral_exp_entry_sq_le M y a b)).1
      have hi : Integrable (fun j : ShellField d ↦ j y a b * siteDensity M β (A z) z j)
          (ShellField.zeroShellLaw M.P).toMeasure := hL.integrable_mul m₁
      rw [hf', integral_entry_shellTilt_of_near hs hA hβ hβ₁ hz (le_of_lt hy), hg]
      simp only [mul_sub, mul_one]
      rw [integral_sub hi (hL.integrable one_le_two), integral_entry, sub_zero]
  · obtain ⟨g, hg, hg'⟩ := hfield d M (fun _ ↦ 0) (memLp_const 0)
    rw [shellWeight_congr (g := g) ?_]
    · refine (hg' x).trans ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
        Real.sqrt_zero, mul_zero]
      positivity
    · have hnear : ∀ᶠ y in 𝓝 x, ∀ z ∈ Z, y ∉ siteBlock z := by
        refine (Finset.eventually_all Z).2 fun z hz ↦ ?_
        have hop : IsOpen {y : Vec d | 1 / 2 + Real.sqrt d < ‖y - site z‖} :=
          isOpen_lt continuous_const (by fun_prop)
        have hxz : (spacing d : ℝ) / 2 ≤ ‖x - site z‖ := not_lt.1 fun h ↦ hx ⟨z, hz, h⟩
        filter_upwards [hop.mem_nhds (show 1 / 2 + Real.sqrt d < ‖x - site z‖ by
          linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)])] with y hy hc
        exact lt_asymm hy (norm_sub_site_lt_of_mem_siteBlock hc)
      filter_upwards [hnear] with y hy
      rw [hfar y hy]
      refine Matrix.ext fun a b ↦ ?_
      rw [hg]
      simp

end QuenchedIntermittency.ShellTilt
