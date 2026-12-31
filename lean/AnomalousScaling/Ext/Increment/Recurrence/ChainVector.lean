module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Ext.Increment.Recurrence.Grandchild
public import AnomalousScaling.Ext.Increment.Recurrence.RemainderReadout
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Pullback.Environment
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.SecondOrder.Crude.Chain
import AnomalousScaling.Ext.Increment.Recurrence.Observations
import AnomalousScaling.Ext.Increment.Recurrence.ObservedFamily
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Chain1.Geometry
import AnomalousScaling.SecondOrder.Crude.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Translate

/-!
# The increment vectors of the chain

AZ, Proposition 14.18 (`sections/14-increments.tex:252-262`): the vectors `𝐡_{V_s(y), y}` of the
windows `V_s(y)` of the chain, their measurability, their covariance under translations and their
means over the windows.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SecondOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ} {n l : ℤ} {r : ℝ} {e' : Vec d}

/-- The increment vector `𝐡_{V, y}` of a cell `y` in its window `V` of scale `l`. -/
@[expose] noncomputable def incrementChain (M : ABKModel d) (hl : n + 2 ≤ l) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Vec d :=
  haveI := neZero_of_model M
  incrementVector M.nu_pos n l hl (soCentre n l y) y (sub_soCentre_mem hl y) ϑ r hr e' he' ω

variable (ϑ : cube (0 : Vec d) 0) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
  (he' : vecNorm e' = 1)

private theorem incrementVector_congr [NeZero d] {ν : ℝ} (hν : 0 < ν) (hl : n + 2 ≤ l)
    {z z₁ y y₁ : Fin d → ℤ} (hz : z = z₁) (hy : y = y₁) (h : y - z ∈ cellIndex d n (l - 2))
    (h₁ : y₁ - z₁ ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    incrementVector hν n l hl z y h ϑ r hr e' he' ω =
      incrementVector hν n l hl z₁ y₁ h₁ ϑ r hr e' he' ω := by
  subst hz hy
  rfl

/-- The increment vector of a window is that of the centred window in the translated
environment. -/
private theorem incrementVector_origin [NeZero d] (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    (hl : n + 2 ≤ l) (z y : Fin d → ℤ) (h : y - z ∈ cellIndex d n (l - 2))
    (h₀ : y - z - 0 ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    incrementVector hν n l hl z y h ϑ r hr e' he' ω =
      incrementVector hν n l hl 0 (y - z) h₀ ϑ r hr e' he' (envPull 1 (latticePt n z) ω) := by
  let c := latticePt n z
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone (w : Vec d) : matVecMul (1 : Mat d) w = w := Matrix.one_mulVec w
  have hpre : cube (0 : Vec d) l = (fun x ↦ matVecMul (1 : Mat d) (x + c)) ⁻¹' cube c l := by
    have hrot' : rotCube (1 : Mat d) c l = cube c l := by
      rw [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
    simpa only [hone, hrot'] using cube_zero_eq_preimage_rotCube h1 c l
  have hm := measurePreserving_cubeMotion h1 c hpre
  obtain ⟨u, -, hu⟩ := exists_measurable_increment_coordinates hd hν c l
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [latticePt]
  funext i
  obtain ⟨huc, hui, hua⟩ := hu i ω
  let v (x : Vec d) : ℝ := u i ω (x + c) - vecDot (Pi.single i 1) c
  have hv (t : Vec d) (ht : t = 0) : ContinuousOn v (cube t l) ∧ IntegrableOn v (cube t l) ∧
      v =ᵐ[volume.restrict (cube t l)] TwoLevel.solutionFun (cube t l) (cube_isDomain t l)
        (coeffField ν l (envPull 1 c ω))
        (coeffField_isUniformlyElliptic hν l _ (cube_isDomain t l).2.1) (Pi.single i 1) 0 := by
    subst t
    refine ⟨(huc.comp (continuous_id.add continuous_const).continuousOn fun x hx ↦ ?_).sub
      continuousOn_const, ?_, ?_⟩
    · have : x ∈ (fun x ↦ matVecMul (1 : Mat d) (x + c)) ⁻¹' cube c l := hpre ▸ hx
      rw [Set.mem_preimage, hone] at this
      exact this
    · have hi := hm.integrable_comp_of_integrable hui
      simp only [Function.comp_def, hone] at hi
      have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
        ⟨by simpa using (cube_isDomain (0 : Vec d) l).2.1.measure_lt_top⟩
      exact hi.sub (integrable_const _)
    · filter_upwards [hm.quasiMeasurePreserving.ae hua, increment_solutionFun_ae_pullback h1 c l
        (LocalStability.isOpenBoundedConvexDomain_cube c l) (cube_isDomain c l) hpre hν ω
          (Pi.single i 1)] with x hx hp
      simp only [hone, matTranspose, Matrix.transpose_one] at hx hp
      dsimp only [v]
      rw [hx, hp, add_sub_cancel_right]
  obtain ⟨hvc, hvi, hva⟩ := hv _ h0
  rw [incrementVector_eq_continuousEndpoints hν hl z y h ϑ hr he' ω i huc hui hua,
    incrementVector_eq_continuousEndpoints hν hl 0 (y - z) h₀ ϑ hr he' _ i hvc hvi hva]
  have hx : latticePt n y + (3 : ℝ) ^ n • ϑ.1 = latticePt n (y - z) + (3 : ℝ) ^ n • ϑ.1 + c := by
    ext a
    simp only [c, latticePt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Int.cast_sub]
    ring
  dsimp only [v]
  rw [hx, add_right_comm _ c, sub_sub_sub_cancel_right]

private theorem latticePt_chain_add (z y : Fin d → ℤ) :
    latticePt n (z + y) = latticePt n z + latticePt n y := by
  ext i
  simp [latticePt, mul_add]

/-- The increment vectors are covariant under translations of the lattice. -/
theorem incrementVector_translate [NeZero d] (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν) (hl : n + 2 ≤ l)
    (w z y : Fin d → ℤ) (h : y - z ∈ cellIndex d n (l - 2))
    (h' : w + y - (w + z) ∈ cellIndex d n (l - 2)) (ω : ℤ → ShellField d) :
    incrementVector hν n l hl z y h ϑ r hr e' he' (envPull 1 (latticePt n w) ω) =
      incrementVector hν n l hl (w + z) (w + y) h' ϑ r hr e' he' ω := by
  rw [incrementVector_origin ϑ hr he' hd hν hl z y h (by simpa only [sub_zero] using h),
    incrementVector_origin ϑ hr he' hd hν hl (w + z) (w + y) h' (by simpa only [sub_zero] using h'),
    so_envPull_one_add, latticePt_chain_add, add_comm (latticePt n w)]
  exact incrementVector_congr ϑ hr he' hν hl rfl (add_sub_add_left_eq_sub _ _ _).symm _ _ _

/-- The vector of a cell of the grandchild `i` in the chain is the grandchild increment. -/
theorem incrementGrand_eq_chain (M : ABKModel d) {L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    incrementGrand M hs.1 i y ϑ hr he' ω = incrementChain M hs.1 ϑ hr he' y.1 ω := by
  have := neZero_of_model M
  exact incrementVector_congr ϑ hr he' M.nu_pos hs.1
    (so_chain_grandchild_centres (l := m) hs i y).1.symm rfl _ _ ω

/-- The vector of a cell of the child `z` in the chain is the child increment. -/
theorem incrementChild_eq_chain (M : ABKModel d) {L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    incrementChild M hs i y ϑ hr he' ω = incrementChain M (hs.1.trans hs.2.1) ϑ hr he' y.1 ω := by
  have := neZero_of_model M
  exact incrementVector_congr ϑ hr he' M.nu_pos (hs.1.trans hs.2.1)
    (so_chain_grandchild_centres (l := m) hs i y).2.1.symm rfl _ _ ω

/-- The vector of the parent window in the chain is the parent increment. -/
theorem incrementParent_eq_chain (M : ABKModel d) {L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    incrementParent M hs i y ϑ hr he' ω =
      incrementChain M (hs.1.trans (hs.2.1.trans hs.2.2)) ϑ hr he' y.1 ω := by
  have := neZero_of_model M
  exact incrementVector_congr ϑ hr he' M.nu_pos (hs.1.trans (hs.2.1.trans hs.2.2))
    (soCentre_eq (x := 0) (hs.1.trans (hs.2.1.trans hs.2.2)) (fun _ ↦ dvd_zero _)
      (sub_mem_cellIndex (by omega) (Proof.recurrence_childOffset_mem hs i y)
        ((sub_zero i.1.1).symm ▸ i.2.1))).symm rfl _ _ ω

/-- The vectors of the chain are measurable for the shells up to the scale of their window. -/
theorem incrementChain_measurable (hd : 2 ≤ d) (M : ABKModel d) (hl : n + 2 ≤ l)
    (y : Fin d → ℤ) :
    Measurable[sigmaLE M l Set.univ] (incrementChain M hl ϑ hr he' y) :=
  (incrementVector_measurable_sigmaLE (hr := hr) (he' := he') hd M hl _ y (sub_soCentre_mem hl y) ϑ).mono
    (sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _) le_rfl

/-- The vectors of the chain are covariant under translations by the lattice of their windows. -/
theorem incrementChain_translate (hd : 2 ≤ d) (M : ABKModel d) (hl : n + 2 ≤ l)
    {w : Fin d → ℤ} (hw : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ w j) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) :
    incrementChain M hl ϑ hr he' (w + y) ω =
      incrementChain M hl ϑ hr he' y (envPull 1 (latticePt n w) ω) := by
  have := neZero_of_model M
  unfold incrementChain
  rw [incrementVector_translate ϑ hr he' hd M.nu_pos hl w _ y _ (by
    rw [add_sub_add_left_eq_sub]
    exact sub_soCentre_mem hl y)]
  exact incrementVector_congr ϑ hr he' M.nu_pos hl (soCentre_translate hl le_rfl hw y) rfl _ _ ω

/-- The mean of the `p`-th powers of the increments of the window of scale `l` centred at
`3^n z`. -/
@[expose] noncomputable def incrementWindowMean (M : ABKModel d) (hl : n + 2 ≤ l) (p : ℝ)
    (z : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ENNReal.ofReal (cellAvg (cellIndex d n (l - 2)) fun y ↦
    vecNorm (incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p)

theorem incrementWindowMean_measurable (hd : 2 ≤ d) (M : ABKModel d) (hl : n + 2 ≤ l) (p : ℝ)
    (z : Fin d → ℤ) :
    Measurable[sigmaLE M l Set.univ] (incrementWindowMean ϑ hr he' M hl p z) := by
  have := neZero_of_model M
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l Set.univ
  have : Finite (cellIndex d n (l - 2)) := (finite_cellIndex d n _).to_subtype
  let : Fintype (cellIndex d n (l - 2)) := Fintype.ofFinite _
  unfold incrementWindowMean
  simp only [cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
  exact ((Finset.univ.measurable_fun_sum fun y _ ↦
    (Root.rootNear_continuous_vecNorm.measurable.comp
      ((incrementVector_measurable_sigmaLE (hr := hr) (he' := he') hd M hl z _ _ ϑ).mono (sup_le_sup_right
        (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _) le_rfl)).pow_const p).mul_const
          _).ennreal_ofReal

theorem incrementWindowMean_translate (hd : 2 ≤ d) (M : ABKModel d) (hl : n + 2 ≤ l) (p : ℝ)
    (w z : Fin d → ℤ) (ω : ℤ → ShellField d) :
    incrementWindowMean ϑ hr he' M hl p z (envPull 1 (latticePt n w) ω) =
      incrementWindowMean ϑ hr he' M hl p (w + z) ω := by
  have := neZero_of_model M
  unfold incrementWindowMean
  refine congrArg (fun f ↦ ENNReal.ofReal (cellAvg (cellIndex d n (l - 2)) f)) (funext fun y ↦ ?_)
  rw [incrementVector_translate ϑ hr he' hd M.nu_pos hl w z (z + y) _
    (by rw [add_sub_add_left_eq_sub]; simp)]
  exact congrArg (vecNorm · ^ p)
    (incrementVector_congr ϑ hr he' M.nu_pos hl rfl (add_assoc _ _ _).symm _ _ ω)

/-- The mean of the `p`-th powers of the vectors of the chain over a window. -/
theorem incrementChain_window_average (M : ABKModel d) {k₀ k m : ℤ} (hk₀ : n + 2 ≤ k₀)
    (hk : k₀ ≤ k) (p : ℝ) (i : pairIndex d n k₀ k m) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (cellAvg (pairCells d n k₀ i.1) fun y ↦
      vecNorm (incrementChain M hk₀ ϑ hr he' y.1 ω) ^ p) =
        incrementWindowMean ϑ hr he' M hk₀ p i.1.2 ω := by
  have := neZero_of_model M
  let e : cellIndex d n (k₀ - 2) ≃ pairCells d n k₀ i.1 :=
    { toFun := fun y ↦ ⟨i.1.2 + y.1, by
        change i.1.2 + y.1 - i.1.2 ∈ cellIndex d n (k₀ - 2)
        simpa only [add_sub_cancel_left] using y.2⟩
      invFun := fun y ↦ ⟨y.1 - i.1.2, y.2⟩
      left_inv := fun y ↦ Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel _ _) }
  rw [incrementWindowMean, cellAvg, cellAvg, Nat.card_congr e, ← finsum_comp_equiv e]
  refine congrArg (fun t : ℝ ↦ ENNReal.ofReal (t / _)) (finsum_congr fun y ↦
    congrArg (vecNorm · ^ p) ?_)
  exact incrementVector_congr ϑ hr he' M.nu_pos hk₀
    (soCentre_eq hk₀ (so_dvd_grandCentre hk i) (e y).2) rfl _ _ ω

/-- The window means have mean `𝒟(l)`. -/
theorem lintegral_incrementWindowMean (hd : 2 ≤ d) (M : ABKModel d) (hR : IsRotationInvariant M)
    (hl : n + 2 ≤ l) {p : ℝ} (hp : 2 ≤ p) (z : Fin d → ℤ)
    (hD : incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ < ⊤) :
    ∫⁻ ω, incrementWindowMean ϑ hr he' M hl p z ω ∂Root.completedLaw M =
      incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ := by
  rw [so_lintegral_completedLaw M (NullMeasurable.aemeasurable
    ((incrementWindowMean_measurable ϑ hr he' hd M hl p z).mono
      (Root.sigmaLE_le_completedSigma M _ _) le_rfl))]
  exact lintegral_incrementVector_average hd M hR hl z ϑ hr he' hp hD

end AnomalousScaling
