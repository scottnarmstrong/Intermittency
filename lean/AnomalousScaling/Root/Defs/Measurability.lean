module

public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Root.Defs.JMeasurable
import AnomalousScaling.Root.Defs.Stability

/-!
# Measurability of the objects of a window

AZ `sections/07-root.tex:92`: the canonical errors and the count of bad scales are
`ℒ_V`-measurable, and `a_L` away from `V`, as well as the averages of the shells of scales
`> c`, are `𝒰_V`-measurable.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- Averages of a field which is continuous in space and measurable in the sample. -/
theorem measurable_volumeAverage_of_continuous {Ω : Type*} [MeasurableSpace Ω] {G : Set (Vec d)}
    (hG : MeasurableSet G) (hGfin : volume G ≠ ∞) (f : Ω → Vec d → ℝ)
    (hc : ∀ ω, Continuous (f ω)) (hm : ∀ y ∈ G, Measurable fun ω ↦ f ω y) :
    Measurable fun ω ↦ volumeAverage G (f ω) := by
  have : IsFiniteMeasure (volume.comap (Subtype.val : G → Vec d)) := by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply hG, Set.image_univ, Subtype.range_coe]
    exact hGfin.lt_top
  have hjoint : StronglyMeasurable (Function.uncurry fun (y : G) (ω : Ω) ↦ f ω y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun ω ↦ (hc ω).comp continuous_subtype_val) fun y ↦ (hm y y.2).stronglyMeasurable
  have hint := (hjoint.integral_prod_left' (μ := volume.comap (Subtype.val : G → Vec d))).measurable
  convert hint.const_mul (volume G).toReal⁻¹ using 1
  funext ω
  exact congrArg ((volume G).toReal⁻¹ * ·) (integral_subtype_comap (μ := volume) hG (f ω)).symm

end AnomalousScaling.Weighted

namespace AnomalousScaling.Root

variable {d : ℕ}

/-! ### The coefficient field -/

/-- The symmetric part of `a_m` is `ν Id`. -/
private theorem rootSymmPart_coeffField (ν : ℝ) (m : ℤ) (ω : ℤ → ShellField d) (y : Vec d) :
    symmPart (coeffField ν m ω y) = ν • (1 : Mat d) := by
  ext i j
  simp only [symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
  ring

theorem rootMeasurableSet_good (M : ABKModel d) :
    MeasurableSet[MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}]
      {ω | Cutoff.LowerTailGood ω} :=
  (MeasurableSpace.measurableSet_generateFrom
    (s := {s | M.P.toMeasure s = 0}) (t := {ω | Cutoff.LowerTailGood ω}ᶜ)
    (ae_iff.1 (Cutoff.ae_lowerTailGood M))).of_compl

private theorem rootMeasurable_shell {k : ℤ} (x : Vec d) (i j : Fin d)
    {m' : MeasurableSpace (ℤ → ShellField d)}
    (h : MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance ≤ m') :
    Measurable[m'] fun ω : ℤ → ShellField d ↦ ω k x i j :=
  (ShellField.measurable_eval_entry x i j).comp (measurable_iff_comap_le.2 h)

/-- `a_m(x)`, `x ∈ U`, `m ≤ l`, is `𝓕_{≤l}(U)`-measurable. -/
theorem measurable_coeffField_sigmaLE (M : ABKModel d) (ν : ℝ) {m l : ℤ} (hm : m ≤ l)
    {U : Set (Vec d)} {x : Vec d} (hx : x ∈ U) (i j : Fin d) :
    Measurable[sigmaLE M l U] fun ω ↦ coeffField ν m ω x i j := by
  refine measurable_coeffField_entry_of ν m x
    ((le_sup_right : _ ≤ sigmaLE M l U) _ (rootMeasurableSet_good M)) (fun k hk a b ↦ ?_) i j
  have h : Measurable[sigmaLE M l U] fun ω : ℤ → ShellField d ↦ ω k x := by
    refine measurable_iff_comap_le.2 (le_trans ?_ le_sup_left)
    exact le_iSup_of_le k (le_iSup_of_le (hk.trans hm)
      (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
  exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

/-! ### Averages -/

/-- The average of a field which is skew on `G` is skew. -/
private theorem rootSymmPart_volumeAverageMat {G : Set (Vec d)} (hG : MeasurableSet G)
    {K : Vec d → Mat d} (hK : ∀ y ∈ G, ∀ i j, K y j i = -K y i j) :
    symmPart (volumeAverageMat G K) = 0 := by
  ext i j
  have h : volumeAverage G (fun y ↦ K y j i) = -volumeAverage G (fun y ↦ K y i j) := by
    unfold volumeAverage
    rw [setIntegral_congr_fun hG fun y hy ↦ hK y hy i j, integral_neg, mul_neg]
  change (volumeAverage G (fun y ↦ K y i j) + volumeAverage G (fun y ↦ K y j i)) / 2 = 0
  rw [h, add_neg_cancel, zero_div]

private theorem rootSymmPart_sub (A B : Mat d) : symmPart (A - B) = symmPart A - symmPart B := by
  ext i j
  simp only [symmPart, Matrix.sub_apply]
  ring

private theorem rootSkew_of_symmPart_eq {A B : Mat d} (h : symmPart A = symmPart B)
    (i j : Fin d) : (A - B) j i = -(A - B) i j := by
  have h1 := congrFun (congrFun h i) j
  simp only [symmPart] at h1
  simp only [Matrix.sub_apply]
  linarith only [h1]

/-- The field `a_m - (a_m - a_l)_G`: continuity, symmetric part and measurability. -/
private theorem rootSubtracted (M : ABKModel d) (ν : ℝ) {m l L : ℤ} (hm : m ≤ L) (hl : l ≤ L)
    {U G : Set (Vec d)} (hG : MeasurableSet G) (hGb : Bornology.IsBounded G) (hGU : G ⊆ U) :
    let A : (ℤ → ShellField d) → CoeffField d := fun ω y ↦ coeffField ν m ω y -
      volumeAverageMat G (fun z ↦ coeffField ν m ω z - coeffField ν l ω z)
    (∀ ω, Continuous (A ω)) ∧ (∀ ω y, symmPart (A ω y) = ν • (1 : Mat d)) ∧
      ∀ y ∈ U, ∀ i j, Measurable[sigmaLE M L U] fun ω ↦ A ω y i j := by
  intro A
  refine ⟨fun ω ↦ (continuous_coeffField ν m ω).sub continuous_const, fun ω y ↦ ?_,
    fun y hy i j ↦ ?_⟩
  · change symmPart (coeffField ν m ω y - volumeAverageMat G _) = _
    rw [rootSymmPart_sub, rootSymmPart_coeffField, rootSymmPart_volumeAverageMat hG, sub_zero]
    exact fun z _ ↦ rootSkew_of_symmPart_eq
      ((rootSymmPart_coeffField ν m ω z).trans (rootSymmPart_coeffField ν l ω z).symm)
  · refine (measurable_coeffField_sigmaLE M ν hm hy i j).sub ?_
    refine @Weighted.measurable_volumeAverage_of_continuous d _ (sigmaLE M L U) G hG hGb.measure_lt_top.ne
      (fun ω z ↦ (coeffField ν m ω z - coeffField ν l ω z : Mat d) i j)
      (fun ω ↦ ((continuous_coeffField ν m ω).sub (continuous_coeffField ν l ω)).matrix_elem i j)
      fun z hz ↦ ?_
    exact (measurable_coeffField_sigmaLE M ν hm (hGU hz) i j).sub
      (measurable_coeffField_sigmaLE M ν hl (hGU hz) i j)

/-! ### The canonical errors -/

/-- The entries of `a_{c^◇_V} - H^◇_V` on `N_{ρ_c+3}(V)` are `ℒ_V`-measurable. -/
theorem measurable_canonicalField [NeZero d] (M : ABKModel d) (ν : ℝ) (V : Window d) {cV : ℤ}
    (hcV : V.scale ≤ cV) (F : Flavor) {y : Vec d} (hy : y ∈ V.nbhd (rhoC d + 3)) (i j : Fin d) :
    Measurable[localSigma M V cV] fun ω ↦ canonicalField ν V cV F ω y i j := by
  have hF : F.cutoff V.scale cV ≤ cV := by
    cases F <;> first | exact le_rfl | exact hcV
  have hGd := rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)
  exact (rootSubtracted M ν hF hcV (G := V.bigCube) hGd.1.measurableSet hGd.2.1
    (subset_closure.trans V.closure_bigCube_subset)).2.2 y hy i j

/-- The canonical errors are `ℒ_V`-measurable. -/
theorem measurable_canonicalError [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) (γ : ℝ)
    {σbar : ℤ → ℝ} (V : Window d) (hσ : 0 < σbar V.scale) {cV : ℤ} (hcV : V.scale ≤ cV)
    (F : Flavor) (s r : ℝ) :
    Measurable[localSigma M V cV] (canonicalError ν γ σbar V cV F s r) := by
  have hF : F.cutoff V.scale cV ≤ cV := by
    cases F <;> first | exact le_rfl | exact hcV
  have hGd := rotCube_isDomain V.rot.2 V.centre (V.scale + cG d)
  have hGU : V.bigCube ⊆ V.nbhd (rhoC d + 3) := subset_closure.trans V.closure_bigCube_subset
  obtain ⟨hAc, hAs, -⟩ := rootSubtracted M ν hF hcV (G := V.bigCube)
    hGd.1.measurableSet hGd.2.1 hGU
  have hlevel : ∀ l : ℤ, Measurable[localSigma M V cV] (canonicalLevel ν γ σbar V cV F r l) := by
    intro l
    let : MeasurableSpace (ℤ → ShellField d) := localSigma M V cV
    refine Measurable.biSup (V.family F l) (V.countable_family F l) fun x hx ↦ ?_
    have hQ := V.closure_rotCube_family_subset hx
    refine @measurable_iSup_coarseJ d _ _ (localSigma M V cV) _ V.rot.2 x l ν (σbar V.scale) hν hσ
      (canonicalField ν V cV F) (fun ω ↦ (hAc ω).continuousOn) (fun ω y _ ↦ hAs ω y)
      (fun y hy ↦ measurable_canonicalField M ν V hcV F (hQ hy))
      (fun K z ↦ K z - volumeAverageMat V.bigCube K) (V.perturbations γ r)
      (fun K hK z hz ↦ ((hK.1 z (hQ hz)).continuousAt.sub continuousAt_const).continuousWithinAt)
      fun K hK z hz ↦ ?_
    have hskew : ∀ w ∈ V.nbhd (rhoC d + 3), ∀ i j, K w j i = -K w i j := fun w hw i j ↦
      congrFun (congrFun (hK.2.1 w hw) i) j
    have h0 : symmPart (K z) = 0 := by
      ext i j
      change (K z i j + K z j i) / 2 = 0
      rw [hskew z (hQ hz) i j, add_neg_cancel, zero_div]
    rw [rootSymmPart_sub, h0, rootSymmPart_volumeAverageMat (G := V.bigCube)
      hGd.1.measurableSet (fun w hw ↦ hskew w (hGU hw)), sub_zero]
  let : MeasurableSpace (ℤ → ShellField d) := localSigma M V cV
  exact (measurable_const.mul (Measurable.tsum fun n ↦
    measurable_const.mul (hlevel _))).pow_const _

/-! ### The count of bad scales -/

/-- The cubes of `𝒬_k(Q)` lie in `Q`. -/
private theorem rootSubcube_subset {R : Mat d} {x : Vec d} {l k : ℤ} (hk : k ≤ l)
    {Q : Set (Vec d)} (hQ : Q ∈ triadicSubcubes R x l k) : Q ⊆ rotCube R x l := by
  obtain ⟨z, hz, rfl⟩ := hQ
  refine Set.image_mono fun p hp ↦ ?_
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hp ⊢
  intro i
  obtain ⟨n, hn⟩ : ∃ n : ℕ, l = k + n := ⟨(l - k).toNat, by lia⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hl : (3 : ℝ) ^ l = (3 : ℝ) ^ k * (3 : ℝ) ^ n := by
    rw [hn, zpow_add₀ three_ne_zero, zpow_natCast]
  have hz' := (mem_openCubeSet_originCube_iff.1 hz) i
  simp only [Pi.smul_apply, smul_eq_mul, hl] at hz'
  have hzi : 2 * |z i| < 3 ^ n := by
    have h : |(z i : ℝ)| < (3 : ℝ) ^ n / 2 := by
      rw [abs_lt]
      constructor <;> nlinarith only [hz'.1, hz'.2, h3]
    have h' : (2 : ℝ) * |(z i : ℝ)| < (3 : ℝ) ^ n := by linarith only [h]
    exact_mod_cast h'
  have hodd : Odd ((3 : ℤ) ^ n) := Odd.pow (by decide)
  have hzi' : 2 * |z i| + 1 ≤ 3 ^ n := by
    obtain ⟨t, ht⟩ := hodd
    lia
  have hzr : 2 * |(z i : ℝ)| + 1 ≤ (3 : ℝ) ^ n := by exact_mod_cast hzi'
  have m := mul_le_mul_of_nonneg_left hzr h3.le
  have a1 := mul_le_mul_of_nonneg_left (neg_abs_le (z i : ℝ)) h3.le
  have a2 := mul_le_mul_of_nonneg_left (le_abs_self (z i : ℝ)) h3.le
  have hpi := hp i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hpi ⊢
  rw [hl]
  constructor <;> nlinarith only [hpi.1, hpi.2, m, a1, a2]

/-- The count of bad scales is `ℒ_V`-measurable. -/
theorem measurable_windowCount [NeZero d] (M : ABKModel d) {ν : ℝ} (hν : 0 < ν)
    {σbar : ℤ → ℝ} (hσ : ∀ l, 0 < σbar l) (δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d)
    {cV : ℤ} (hcV : V.scale ≤ cV) :
    Measurable[localSigma M V cV] (windowCount ν σbar δcnt ε₀ h T V cV) := by
  classical
  have herr : ∀ (z : Vec d), matVecMul (V.rot : Mat d) z ∈ V.nbhd (rhoC d) → ∀ i ≤ V.scale,
      Measurable[localSigma M V cV] fun ω ↦
        pathError ν σbar T (V.rot : Mat d) ω z i cV := by
    intro z hz i hi
    have hGd := rotCube_isDomain V.rot.2 (pathCentre T i z) i
    have hQ := V.closure_rotCube_pathCentre_subset (T := T) hi hz
    obtain ⟨hAc, hAs, hAm⟩ := rootSubtracted M ν (le_refl cV) (hi.trans hcV)
      hGd.1.measurableSet hGd.2.1 (subset_closure.trans hQ)
    let : MeasurableSpace (ℤ → ShellField d) := localSigma M V cV
    exact measurable_homogErrorS_of hν V.rot.2 _ i (fun ω ↦ (hAc ω).matrix_elem)
      (fun ω y ↦ rootAdd_swap_of_symmPart (hAs ω y))
      (fun n U hU y hy ↦ hAm y (hQ (closure_mono (rootSubcube_subset (by lia) hU) hy)))
      (fun ω ↦ isUniformlyElliptic_rotCube_of_continuousOn V.rot.2 hν (hAc ω).continuousOn
        fun y _ ↦ hAs ω y) (by norm_num : (0 : ℝ) < 1 / 32) (hσ i)
  let : MeasurableSpace (ℤ → ShellField d) := localSigma M V cV
  refine Measurable.iSup fun l₀ ↦ Measurable.iSup fun _ ↦ Measurable.iSup fun z ↦
    Measurable.iSup fun hz ↦ ENNReal.measurable_ofReal.comp (Measurable.sub_const ?_ _)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun i hi ↦ Measurable.ite ?_ measurable_const
    measurable_const
  exact measurableSet_lt measurable_const (herr _ hz i (Finset.mem_Icc.1 hi).2)

/-! ### Away from the window -/

theorem rootShell_le_outside (M : ABKModel d) (V : Window d) {k : ℤ}
    (hk : V.scale < k) :
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance ≤ outsideSigma M V := by
  refine le_trans (le_trans ?_ le_sup_left) le_sup_left
  exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)

/-- `a_L` away from `V` is `𝒰_V`-measurable. -/
theorem measurable_coeffField_outsideSigma (M : ABKModel d) (ν : ℝ) (V : Window d) (L : ℤ)
    {x : Vec d} (hx : x ∉ closure (V.nbhd (rho2 d))) (i j : Fin d) :
    Measurable[outsideSigma M V] fun ω ↦ coeffField ν L ω x i j := by
  refine measurable_coeffField_entry_of ν L x
    ((le_sup_left : sigmaGT M V.scale ≤ outsideSigma M V) _
      ((le_sup_right : _ ≤ sigmaGT M V.scale) _ (rootMeasurableSet_good M))) (fun k _ a b ↦ ?_) i j
  rcases le_or_gt k V.scale with hk | hk
  · have h : Measurable[outsideSigma M V] fun ω : ℤ → ShellField d ↦ ω k x := by
      refine measurable_iff_comap_le.2 (le_trans (le_trans ?_ le_sup_left) le_sup_right)
      exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)
  · exact rootMeasurable_shell x a b (rootShell_le_outside M V hk)

/-- A point of an open set which does not meet `N_{ρ₂}(V)` is away from `V`. -/
theorem notMem_closure_nbhd_of_disjoint (V : Window d) {Q : Set (Vec d)} (hQ : IsOpen Q)
    (h : Disjoint Q (V.nbhd (rho2 d))) {x : Vec d} (hx : x ∈ Q) :
    x ∉ closure (V.nbhd (rho2 d)) :=
  Set.disjoint_left.1 (h.closure_right hQ) hx

/-- Averages of the shells of scales `> c` are `𝒰_V`-measurable. -/
theorem measurable_volumeAverage_shell_outsideSigma (M : ABKModel d) (V : Window d) {k : ℤ}
    (hk : V.scale < k) {G : Set (Vec d)} (hG : MeasurableSet G) (hGb : Bornology.IsBounded G)
    (i j : Fin d) :
    Measurable[outsideSigma M V] fun ω ↦ volumeAverage G (fun y ↦ ω k y i j) :=
  @Weighted.measurable_volumeAverage_of_continuous d _ (outsideSigma M V) G hG hGb.measure_lt_top.ne
    (fun ω y ↦ ω k y i j)
    (fun ω ↦ (continuous_iff_continuousAt.2 fun y ↦
      (ShellField.hasFDerivAt (ω k) y).continuousAt).matrix_elem i j)
    fun y _ ↦ rootMeasurable_shell y i j (rootShell_le_outside M V hk)

end AnomalousScaling.Root
