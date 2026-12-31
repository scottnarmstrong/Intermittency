module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Count.AnnularMoments
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Maximal.Sigma

/-! # The event of the errors far from the window

Section 11, Step 6g (`12-order.tex:370–374`), centred at `0`. The cubes of scale `l` of the grid of
`U_* = □_{l+j_d+4}` which do not belong to the family `𝒜^+` of the window `w = □_l`, that is, which are not
contained in a triadic cube of scale `l + 2` close to `w`, are the far cubes. The event `farEvent M jd l t` is
that the error `ℰ_{1/128}` of the cutoff at `l` exceeds `t` on one of them.

* `cube_disjoint_nbhd_of_mem_farCells`: the far cubes do not meet `N_{ρ₂}(w)`.
* `measurableSet_farEvent_outsideSigma`: the event is measurable for the outside σ-algebra of `w`.
* `measurableSet_farEvent_shellObs`: it observes the shells `≤ l` on `U_*`.
* `exists_farEvent_le`: its probability tends to zero with `γ`, uniformly in `l`, `ν` and the law;
  `shellTilt_farEvent` gives the same probability under the tilt of the shells above `l`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

variable {d : ℕ}

/-- The centres of the cubes of scale `l` in `□_{l+j_d+4}` which are not in the family `𝒜^+` of the
window `□_l`. -/
@[expose] def farCells (d jd : ℕ) (l : ℤ) : Set (Vec d) :=
  {x | (∃ z ∈ cellIndex d l (l + jd + 4), x = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) ∧
    x ∉ (baseWindow d l).family .plus l}

/-- The event that the error exceeds `t` on a far cube. -/
@[expose] def farEvent [NeZero d] (M : ABKModel d) (jd : ℕ) (l : ℤ) (t : ℝ) :
    Set (ℤ → ShellField d) :=
  {ω | ∃ x ∈ farCells d jd l,
    t < homogErrorS (1 / 128) 1 x l (coeffField M.nu l ω) (sigmaBar M l)}

theorem finite_farCells (d jd : ℕ) (l : ℤ) : (farCells d jd l).Finite := by
  refine ((finite_cellIndex d l (l + jd + 4)).image
    fun z ↦ (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)).subset ?_
  rintro x ⟨⟨z, hz, rfl⟩, -⟩
  exact ⟨z, hz, rfl⟩

/-- The far cubes do not meet the neighbourhood `N_{ρ₂}(w)`. -/
theorem cube_disjoint_nbhd_of_mem_farCells {jd : ℕ} {l : ℤ} {x : Vec d} (hx : x ∈ farCells d jd l) :
    Disjoint (cube x l) ((baseWindow d l).nbhd (rho2 d)) := by
  obtain ⟨⟨z, -, rfl⟩, hx⟩ := hx
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy, hyn⟩
  refine hx ⟨show l ≤ l + 2 by lia, ⟨z, rfl⟩, fun i ↦ (z i + 4) / 9, ?_⟩
  -- the cube of scale `l + 2` around the point of `9 ℤ^d` next to `z`
  have hsub : cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l ⊆
      cube ((3 : ℝ) ^ (l + 2) • fun i ↦ (((z i + 4) / 9 : ℤ) : ℝ)) (l + 2) := by
    intro u hu
    rw [mem_cube_iff_norm_sub_lt] at hu ⊢
    have h3 : (0 : ℝ) < 3 ^ l := zpow_pos three_pos _
    have h9 : (3 : ℝ) ^ (l + 2) = 9 * 3 ^ l := by
      rw [zpow_add₀ three_ne_zero, mul_comm]
      norm_num
    have h1 : ‖(3 : ℝ) ^ l • (fun i ↦ (z i : ℝ)) -
        (3 : ℝ) ^ (l + 2) • fun i ↦ (((z i + 4) / 9 : ℤ) : ℝ)‖ ≤ 4 * 3 ^ l := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      have h2 : |z i - 9 * ((z i + 4) / 9)| ≤ 4 := abs_le.2 ⟨by lia, by lia⟩
      have h2' : |(z i : ℝ) - 9 * (((z i + 4) / 9 : ℤ) : ℝ)| ≤ 4 := by exact_mod_cast h2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [h9, show (3 : ℝ) ^ l * z i - 9 * 3 ^ l * (((z i + 4) / 9 : ℤ) : ℝ) =
        (z i - 9 * (((z i + 4) / 9 : ℤ) : ℝ)) * 3 ^ l by ring, abs_mul, abs_of_pos h3]
      exact mul_le_mul_of_nonneg_right h2' h3.le
    refine (norm_sub_le_norm_sub_add_norm_sub u
      ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) _).trans_lt ?_
    linarith only [hu, h1, h9]
  refine ⟨hsub, y, ?_, hyn⟩
  change y ∈ rotCube (1 : Mat d) _ _
  rw [compare_rotCube_one]
  exact hsub hy

/-- The far cubes lie in `U_*`. -/
theorem norm_le_of_mem_farCells {jd : ℕ} {l : ℤ} {x y : Vec d} (hx : x ∈ farCells d jd l)
    (hy : y ∈ cube x l) : ‖y‖ ≤ (3 : ℝ) ^ (l + jd + 4) / 2 := by
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := hx
  have h := perturb_subcube_subset (1 : Mat d) 0 (show l ≤ l + jd + 4 by lia) hz
  rw [compare_rotCube_one, compare_rotCube_one, zero_add] at h
  have h1 := mem_cube_iff_norm_sub_lt.1 (h hy)
  rw [sub_zero] at h1
  exact h1.le

variable [NeZero d]

/-- The error of a cube is measurable for a σ-algebra which contains the coefficients in the cube. -/
private theorem measurable_error_of (M : ABKModel d) {m : MeasurableSpace (ℤ → ShellField d)} {s : ℝ}
    (hs : 0 < s) {x : Vec d} {l : ℤ} (h : ∀ y ∈ cube x l, ∀ i j,
      Measurable[m] fun ω : ℤ → ShellField d ↦ coeffField M.nu l ω y i j) :
    Measurable[m] fun ω : ℤ → ShellField d ↦
      homogErrorS s 1 x l (coeffField M.nu l ω) (sigmaBar M l) := by
  let : MeasurableSpace (ℤ → ShellField d) := m
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  refine measurable_homogErrorS_of M.nu_pos hR x l
    (fun ω a b ↦ (continuous_coeffField M.nu l ω).matrix_elem a b)
    (fun ω z a b ↦ coeffField_add_swap M.nu l ω z a b) ?_
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain hR x l).2.1)
    hs (Annealed.sigmaBar M l).2
  rintro n Q ⟨z, hz, rfl⟩ y hy i j
  have hsub := perturb_subcube_subset (1 : Mat d) x (show l - (n : ℤ) ≤ l by lia) hz
  rw [compare_rotCube_one x l] at hsub
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (closure_mono hsub hy)
  refine measurable_of_tendsto_metrizable (fun k ↦ h (u k) (hu k) i j) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact (((continuous_coeffField M.nu l ω).matrix_elem i j).tendsto y).comp hlim

private theorem measurableSet_farEvent_of (M : ABKModel d) {m : MeasurableSpace (ℤ → ShellField d)}
    {jd : ℕ} {l : ℤ} (t : ℝ) (h : ∀ x ∈ farCells d jd l, ∀ y ∈ cube x l, ∀ i j,
      Measurable[m] fun ω : ℤ → ShellField d ↦ coeffField M.nu l ω y i j) :
    MeasurableSet[m] (farEvent M jd l t) := by
  let : MeasurableSpace (ℤ → ShellField d) := m
  have e : farEvent M jd l t = ⋃ x ∈ farCells d jd l,
      {ω | t < homogErrorS (1 / 128) 1 x l (coeffField M.nu l ω) (sigmaBar M l)} := by
    ext ω
    simp [farEvent]
  rw [e]
  exact .biUnion (finite_farCells d jd l).countable fun x hx ↦
    measurableSet_lt measurable_const (measurable_error_of M (by norm_num) (h x hx))

theorem measurableSet_farEvent (M : ABKModel d) (jd : ℕ) (l : ℤ) (t : ℝ) :
    MeasurableSet (farEvent M jd l t) :=
  measurableSet_farEvent_of M t fun _ _ y _ i j ↦
    measurable_coeffField_entry_of M.nu l y (Cutoff.measurableSet_lowerTailGoodSet d)
      (fun k _ a b ↦ (ShellField.measurable_eval_entry y a b).comp (measurable_pi_apply k)) i j

/-- **The event is measurable for the outside σ-algebra of the window** (`12-order.tex:374`). -/
theorem measurableSet_farEvent_outsideSigma (M : ABKModel d) (jd : ℕ) (l : ℤ) (t : ℝ) :
    MeasurableSet[outsideSigma M (baseWindow d l)] (farEvent M jd l t) := by
  refine measurableSet_farEvent_of M t fun x hx y hy i j ↦ ?_
  have h1 : y ∈ (closure ((baseWindow d l).nbhd (rho2 d)))ᶜ :=
    Set.disjoint_left.1 ((cube_disjoint_nbhd_of_mem_farCells hx).closure_right
      (cube_isDomain x l).1) hy
  exact (measurable_coeffField_entry_sigmaLE M M.nu l h1 i j).mono le_sup_right le_rfl

omit [NeZero d] in
/-- The completed σ-algebra of the shells `≤ l` on a set, as an observation. -/
theorem sigmaLE_le_completion_shellObs (M : ABKModel d) {l : ℤ} {S : Set (Vec d)}
    {A : ℤ → Set (Vec d)} (hA : ∀ k ≤ l, S ⊆ A k) :
    sigmaLE M l S ≤ completion M.P.toMeasure (shellObs A) := by
  refine completion_mono _ (iSup₂_le fun k hk ↦ iSup₂_le fun x hx ↦ ?_)
  refine le_trans ?_ (comap_le_shellObs A k)
  rw [show (fun ω : ℤ → ShellField d ↦ ω k x) = (fun j : ShellField d ↦ j x) ∘ (· k) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_eval_shellValues (hA k hk hx)).comap_le

/-- The event observes the shells `≤ l` on `U_*`. -/
theorem measurableSet_farEvent_shellObs (M : ABKModel d) {jd : ℕ} {l : ℤ} (t : ℝ)
    {A : ℤ → Set (Vec d)} (hA : ∀ k ≤ l, {x | ‖x‖ ≤ (3 : ℝ) ^ (l + jd + 4) / 2} ⊆ A k) :
    MeasurableSet[completion M.P.toMeasure (shellObs A)] (farEvent M jd l t) :=
  measurableSet_farEvent_of M t fun _ hx _ hy i j ↦
    (measurable_coeffField_entry_sigmaLE M M.nu l (S := {x | ‖x‖ ≤ (3 : ℝ) ^ (l + jd + 4) / 2})
      (norm_le_of_mem_farCells hx hy) i j).mono (sigmaLE_le_completion_shellObs M hA) le_rfl

/-- **The probability of the event tends to zero with `γ`** (`12-order.tex:374`), uniformly in the
scale, the viscosity and the law. -/
theorem exists_farEvent_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (jd : ℕ) {t η : ℝ}
    (ht : 0 < t) (hη : 0 < η) :
    ∃ γ₁ > 0, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₁ →
      ∀ l : ℤ, M.P.toMeasure (farEvent M jd l t) ≤ ENNReal.ofReal η := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let N : ℝ := (3 ^ (d * (jd + 4)) : ℕ)
  have hN : 0 < N := by positivity
  let q : ℝ := η * t / (N * (C * 128))
  have hq : 0 < q := by positivity
  refine ⟨min (min γ₀ (1 / 1024)) (min C⁻¹ (q ^ 2)), by have := hγ₀.1; positivity, ?_⟩
  intro γ M hM hR hγ l
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have h1 : γ ≤ γ₀ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : γ ≤ 1 / 1024 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : γ ≤ C⁻¹ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : Real.sqrt γ ≤ q :=
    (Real.sqrt_le_sqrt (hγ.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
      (Real.sqrt_sq hq.le)
  have hCγ : 1 ≤ (C * γ)⁻¹ := by
    refine (one_le_inv₀ (by positivity)).2 ?_
    calc C * γ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left h3 hC0.le
      _ = 1 := mul_inv_cancel₀ hC0.ne'
  -- one cube
  have hone (x : Vec d) : M.P.toMeasure
      {ω | t < homogErrorS (1 / 128) 1 x l (coeffField M.nu l ω) (sigmaBar M l)} ≤
        ENNReal.ofReal (η / N) := by
    have h5 := (H γ M hM hR h1 l (1 / 128) ⟨by linarith only [h2], by norm_num⟩ 1 (one_mem _) x).2 1
      le_rfl hCγ
    simp only [ENNReal.rpow_one, one_mul] at h5
    have hm : Measurable fun ω ↦ ENNReal.ofReal
        (homogErrorS (1 / 128) 1 x l (coeffField M.nu l ω) (sigmaBar M l)) :=
      (count_cutoff_error_measurable M x l l (by norm_num)).ennreal_ofReal
    calc _ ≤ M.P.toMeasure {ω | ENNReal.ofReal t ≤ ENNReal.ofReal
          (homogErrorS (1 / 128) 1 x l (coeffField M.nu l ω) (sigmaBar M l))} :=
          measure_mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (le_of_lt hω)
      _ ≤ _ := meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.2 ht).ne'
          ENNReal.ofReal_ne_top
      _ ≤ _ := ENNReal.div_le_div_right h5 _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_div_of_pos ht]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_div_iff₀ ht hN]
          calc C * (1 / 128)⁻¹ * Real.sqrt γ * N ≤ C * (1 / 128)⁻¹ * q * N := by gcongr
            _ = η * t := by
              have : N * (C * 128) ≠ 0 := by positivity
              simp only [q]
              field_simp
  -- the union over the cubes
  let F := (finite_cellIndex d l (l + jd + 4)).toFinset
  have hF : (F.card : ℝ) = N := by
    have h6 := AnomalousScaling.TwoLevel.ncard_cellIndex_eq_pow (d := d) (show l ≤ l + jd + 4 by lia)
    rw [Set.ncard_eq_toFinset_card _ (finite_cellIndex d l (l + jd + 4)),
      show (l + jd + 4 - l).toNat = jd + 4 by lia] at h6
    exact congrArg (Nat.cast (R := ℝ)) h6
  calc M.P.toMeasure (farEvent M jd l t)
      ≤ M.P.toMeasure (⋃ z ∈ F, {ω | t < homogErrorS (1 / 128) 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l
          (coeffField M.nu l ω) (sigmaBar M l)}) := by
        refine measure_mono ?_
        rintro ω ⟨x, ⟨⟨z, hz, rfl⟩, -⟩, hω⟩
        exact Set.mem_iUnion₂.2 ⟨z, (Set.Finite.mem_toFinset _).2 hz, hω⟩
    _ ≤ ∑ _z ∈ F, ENNReal.ofReal (η / N) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ ↦ hone _)
    _ = ENNReal.ofReal η := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hF,
          ← ENNReal.ofReal_mul hN.le, mul_div_cancel₀ _ hN.ne']

/-- The shells above `l` are independent of the event: its probability under the tilt of shells above
`l` is that under the model law. -/
theorem shellTilt_farEvent (cstar : ℝ) (hcstar : 0 < cstar) (M : ABKModel d) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (r : ℕ) (x₀ : Vec d) {I : Finset ℤ} (K : ℝ) (jd : ℕ) {l : ℤ}
    (hI : ∀ k ∈ I, l < k) (t : ℝ) :
    shellTilt M cstar r x₀ I K (farEvent M jd l t) = M.P.toMeasure (farEvent M jd l t) := by
  have h := shellTilt_apply_eq cstar hcstar M hM r x₀ (Finset.empty_subset I) K
    (A := fun k ↦ {_y : Vec d | k ≤ l}) (fun k ↦ MeasurableSet.const _)
    (fun k hk _ x hx ↦ absurd (hI k hk) (not_lt.2 hx))
    (measurableSet_farEvent_shellObs M (jd := jd) t fun _ hk _ _ ↦ hk)
  rw [h, shellTilt_eq_withDensity cstar hcstar M hM]
  simp

end QuenchedIntermittency.OrderLowerCopy
