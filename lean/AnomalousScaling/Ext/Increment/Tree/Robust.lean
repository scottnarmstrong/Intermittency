module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Increment.Tree.Pair
import all AnomalousScaling.Weighted.Defs.Measurability
import all AnomalousScaling.Weighted.Robust.Observable
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Shells.Radius
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.TwoLevel.Window.Linear
import Mathlib.Probability.Independence.Integration

/-!
# The robust observable, for observables of windows

AZ Lemma `l.wt.robust` for an observable of windows (`sections/14-increments.tex`, Lemma
`l.inc.level`): the measurability of `S'°`, `S'^{°♭}` and `S'^rob`, the pullback identity and the
mean of `S'^rob`, and the conditional bound at a child.
-/

public section

open MeasureTheory ProbabilityTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d] {n : ℤ} {h : ℕ} {p : ℝ} {O : Window d → (Vec d → ℝ) → ℝ≥0∞}

/-! ### Measurability -/

private theorem obsAffine_congr (V : Window d) {a b : CoeffField d}
    (hab : Set.EqOn a b V.carrier) : obsAffine O V a = obsAffine O V b := by
  have hU := isDomain_window V
  have hm : MeasurableSet V.carrier := hU.1.measurableSet
  refine iSup_congr_Prop ⟨wtElliptic_congr hm hab, wtElliptic_congr hm hab.symm⟩ fun hb ↦ ?_
  have ha := wtElliptic_congr hm hab.symm hb
  refine iSup_congr fun ξ ↦ iSup_congr fun _ ↦ ?_
  unfold TwoLevel.solutionFun
  rw [wtSolution_congr hU hab ha hb]

private theorem obsAffine_lsc (hO : IsWindowObservable n h p O) {ν : ℝ} (hν : 0 < ν)
    {V : Window d} (hV : n + 2 ≤ V.scale) [CompactSpace (closure V.carrier)]
    {K : CoeffField d} (hKc : ∀ i j, ContinuousOn (fun y ↦ K y i j) (closure V.carrier))
    (hKs : ∀ y ∈ closure V.carrier, ∀ i j, K y i j + K y j i = 0) :
    LowerSemicontinuous fun b : SkewField ν (closure V.carrier) ↦
      obsAffine O V fun y ↦ skewExt b y + K y := by
  have hU := isDomain_window V
  have h := wtElliptic_add hν (U := V.carrier) hU.1 hU.2.1 hKc hKs
  simp only [fun b ↦ obsAffine_eq (O := O) (h b).1]
  refine lowerSemicontinuous_iSup fun ξ ↦ lowerSemicontinuous_iSup fun _ ↦ ?_
  have hc (b : SkewField ν (closure V.carrier)) :
      ContinuousOn (fun y ↦ skewExt b y + K y) (closure V.carrier) := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ContinuousOn.add ?_ (hKc i j)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (((continuous_apply j).comp (continuous_apply i)).comp b.1.continuous).congr fun x ↦ ?_
    simp only [Set.domRestrict_apply, skewExt, dite_eq_left x.2, Matrix.of_apply, Function.comp_apply]
  have hs (b : SkewField ν (closure V.carrier)) : ∀ x ∈ closure V.carrier,
      symmPart (skewExt b x + K x) = ν • (1 : Mat d) := fun x hx ↦ by
    ext i j
    change ((skewExt b x i j + K x i j) + (skewExt b x j i + K x j i)) / 2 = ν * (1 : Mat d) i j
    linarith only [skewExt_add_swap b x i j, hKs x hx i j]
  intro b c hlt
  refine eventually_iff_seq_eventually.2 fun b' hb' ↦ ?_
  refine hO.lsc hV hν (fun k ↦ (h (b' k)).1) (h b).1 (fun k ↦ hc _) (hc b) (fun k ↦ hs _) (hs b)
    (fun ε hε ↦ ?_) ξ hlt
  filter_upwards [(tendsto_iff_dist_tendsto_zero.1 hb').eventually_lt_const hε] with k hk x _ i j
  simp only [Matrix.add_apply, add_sub_add_right_eq_sub]
  exact (abs_skewExt_sub_le _ _ x i j).trans hk.le

/-- `S'°_V` is measurable. -/
theorem IsWindowObservable.measurable_obsAffine (hO : IsWindowObservable n h p O) {Ω : Type*}
    [MeasurableSpace Ω] {ν : ℝ} (hν : 0 < ν) {V : Window d} (hV : n + 2 ≤ V.scale)
    {A : Ω → CoeffField d} (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure V.carrier, ∀ i j, Measurable fun ω ↦ A ω x i j) :
    Measurable fun ω ↦ obsAffine O V (A ω) := by
  refine measurable_of_lowerSemicontinuous_skew (isDomain_window V).2.1 hAc hAs hAm _
    (fun a b hab ↦ obsAffine_congr V hab) ?_
  intro
  have h := obsAffine_lsc hO (ν := ν) hν hV (K := 0) (fun i j ↦ continuousOn_const)
    fun y _ i j ↦ add_zero 0
  simpa only [Pi.zero_apply, add_zero] using h

/-- `S'^rob_w` is measurable for every `σ`-algebra which makes `a_{l_w}` on `closure W_w`
measurable. -/
theorem IsWindowObservable.measurable_obsRobust (hO : IsWindowObservable n h p O)
    {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ} (hν : 0 < ν) (γ θ₁ : ℝ) {w : Window d}
    (hw : n + 2 ≤ w.scale)
    (hm : ∀ x ∈ closure w.carrier, ∀ i j, Measurable fun ω ↦ coeffField ν w.scale ω x i j) :
    Measurable fun ω ↦ obsRobust O ν γ θ₁ w ω := by
  have hU := isDomain_window w
  have hsub : closure w.carrier ⊆ w.nbhd (rhoC d + 3) := by
    refine (closure_carrier_subset_nbhd_one w).trans fun x ⟨y, hy, h⟩ ↦ ⟨y, hy, h.trans_le ?_⟩
    have : (1 : ℝ) ≤ rhoC d + 3 := by
      have : (0 : ℝ) ≤ rhoC d := by unfold rhoC rho2; positivity
      linarith only [this]
    gcongr
  refine measurable_of_lowerSemicontinuous_skew hU.2.1 (A := fun ω ↦ coeffField ν w.scale ω)
    (fun ω ↦ (continuous_coeffField ν w.scale ω).matrix_elem)
    (fun ω ↦ coeffField_add_swap ν w.scale ω) hm
    (fun a ↦ ⨆ K ∈ w.perturbations γ (2 * θ₁), obsAffine O w fun y ↦ a y + K y)
    (fun a b hab ↦ iSup_congr fun K ↦ iSup_congr fun _ ↦ obsAffine_congr w fun y hy ↦ by
      simp only [hab hy]) ?_
  intro
  refine lowerSemicontinuous_iSup fun K ↦ lowerSemicontinuous_iSup fun hK ↦
    obsAffine_lsc hO hν hw (fun i j y hy ↦ ?_) fun y hy i j ↦ ?_
  · exact (((continuous_id.matrix_elem i j).continuousAt).comp
      (hK.1 y (hsub hy)).continuousAt).continuousWithinAt
  · have h : K y i j = -K y j i := congrFun (congrFun (hK.2.1 y (hsub hy)) j) i
    rw [h, neg_add_cancel]

/-- `S'^{°♭}_w` is measurable. -/
theorem IsWindowObservable.measurable_obsFlatAffine (hO : IsWindowObservable n h p O)
    {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ} (hν : 0 < ν) {top : ℤ} {w : Window d}
    (hw : n + 2 ≤ w.scale)
    (hm : ∀ l ∈ Finset.Icc w.scale top, ∀ x ∈ closure w.carrier, ∀ i j,
      Measurable fun ω ↦ coeffField ν l ω x i j) :
    Measurable fun ω ↦ obsFlatAffine O ν top w ω := by
  simp only [obsFlatAffine, Finset.sup_eq_iSup]
  exact .iSup fun l ↦ .iSup fun hl ↦ hO.measurable_obsAffine hν hw
    (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem)
    (fun ω ↦ coeffField_add_swap ν l ω) (hm l hl)

/-! ### Domination -/

/-- `S'^{°♭}_w ≤ S'^rob_w` on `{x_w ≤ θ₁}`. -/
theorem obsFlatAffine_le_obsRobust (ν γ θ₁ : ℝ) (top : ℤ) (w : Window d) (ω : ℤ → ShellField d)
    (hx : windowShellSum γ top w ω ≤ θ₁) :
    obsFlatAffine O ν top w ω ≤ obsRobust O ν γ θ₁ w ω := by
  refine Finset.sup_le fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rcases hl.1.eq_or_lt with rfl | hlt
  · refine le_iSup₂_of_le 0 (robustZero_mem_perturbations w γ _) (le_of_eq ?_)
    simp only [Pi.zero_apply, add_zero]
  have hK := shellBand_mem_windowPerturbations γ w hlt hl.2 ω
  have h2 : windowShellSum γ top w ω ≤ 2 * θ₁ := by
    linarith only [hx, windowShellSum_nonneg γ top w ω]
  refine le_iSup₂_of_le (shellBand ω w.scale l)
    ⟨hK.1, hK.2.1, hK.2.2.trans (ENNReal.ofReal_le_ofReal h2)⟩ (le_of_eq ?_)
  exact congrArg _ (funext fun y ↦ coeffField_eq_add_shellBand ν ω w.scale l y)

/-! ### Pullback and the mean -/

/-- The pullback identity for `S'°`. -/
theorem IsWindowObservable.obsAffine_rigidPull (hO : IsWindowObservable n h p O) {V : Window d}
    (hn : n + 2 ≤ V.scale) (a : CoeffField d) :
    obsAffine O V a = obsAffine O (baseWindow d V.scale) (rigidPull V.rot V.centre a) := by
  have hQ := V.rot.2
  have hV := carrier_baseWindow_eq_preimage V
  have hell : IsUniformlyElliptic V.carrier a ↔
      IsUniformlyElliptic (baseWindow d V.scale).carrier (rigidPull V.rot V.centre a) := by
    refine ⟨fun h ↦ h.rigidPull hQ hV, fun h ↦ ?_⟩
    have hback : V.carrier = (fun x ↦ matVecMul (matTranspose (V.rot : Mat d))
        (x + -matVecMul (V.rot : Mat d) V.centre)) ⁻¹' (baseWindow d V.scale).carrier := by
      ext x
      have e : matVecMul (V.rot : Mat d) (matVecMul (matTranspose (V.rot : Mat d))
          (x + -matVecMul (V.rot : Mat d) V.centre) + V.centre) = x := by
        rw [show ∀ w, matVecMul (V.rot : Mat d) (w + V.centre) = matVecMul (V.rot : Mat d) w +
            matVecMul (V.rot : Mat d) V.centre from fun w ↦ Matrix.mulVec_add _ w _,
          matVecMul_matVecMul_transpose hQ, neg_add_cancel_right]
      rw [hV, Set.mem_preimage, Set.mem_preimage, e]
    have h' := h.rigidPull (orthogonal_transpose_mem hQ) hback
    rwa [rigidPull_rigidPull (orthogonal_transpose_mem hQ), orthogonal_mul_transpose hQ,
      show matTranspose (matTranspose (V.rot : Mat d)) = V.rot from Matrix.transpose_transpose _,
      neg_add_cancel, show rigidPull 1 0 a = a from funext fun x ↦ by
        simp only [rigidPull, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one, add_zero,
          show matVecMul (1 : Mat d) x = x from Matrix.one_mulVec x]] at h'
  refine iSup_congr_Prop hell fun hb ↦ ?_
  have ha := hell.2 hb
  have hC : ∀ ξ : Vec d,
      O V (TwoLevel.solutionFun V.carrier (isDomain_window V) a ha ξ 0) =
        O (baseWindow d V.scale) (TwoLevel.solutionFun (baseWindow d V.scale).carrier
          (isDomain_window _) (rigidPull V.rot V.centre a) hb
          (matVecMul (matTranspose (V.rot : Mat d)) ξ) 0) := fun ξ ↦ by
    obtain ⟨Φ, hΦ, -, -⟩ := hO.exists_affine hn ha ξ
    obtain ⟨Ψ, hΨ, -, -⟩ := hO.exists_affine (V := baseWindow d V.scale) hn hb
      (matVecMul (matTranspose (V.rot : Mat d)) ξ)
    rw [hO.pullback hn (Φ.memL2.ae_eq hΦ)]
    have h := (solution_rigidPull (U := V.carrier) (V := (baseWindow d V.scale).carrier) hQ V.centre
      (isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale)
      (isOpenBoundedConvexDomain_rotCube (baseWindow d V.scale).rot.2 _ _) hV
      (isDomain_window V) (isDomain_window _) ha hb ξ 0 0 ?_).1
    · refine hO.congr_add_const (V := baseWindow d V.scale) hn (Ψ.memL2.ae_eq hΨ)
        (vecDot ξ (matVecMul (V.rot : Mat d) V.centre)) ?_
      filter_upwards [h] with x hx
      exact hx
    · filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (baseWindow d V.scale).carrier),
        (measurePreserving_cubeMotion hQ V.centre hV).quasiMeasurePreserving.ae
          (Lp.coeFn_zero (Vec d) 2 (volume.restrict V.carrier))] with x h1 h2
      refine h1.trans ?_
      change (0 : Vec d) = matVecMul (matTranspose (V.rot : Mat d)) _
      rw [h2]
      exact (Matrix.mulVec_zero _).symm
  refine le_antisymm (iSup₂_le fun ξ hξ ↦ ?_) (iSup₂_le fun η hη ↦ ?_)
  · refine (hC ξ).trans_le ?_
    exact le_iSup₂_of_le (matVecMul (matTranspose (V.rot : Mat d)) ξ)
      (by rwa [vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hQ)]) le_rfl
  · refine le_iSup₂_of_le (matVecMul (V.rot : Mat d) η)
      (by rwa [vecNorm_matVecMul_orthogonal hQ]) (le_of_eq ?_)
    refine Eq.trans ?_ (hC _).symm
    rw [matVecMul_transpose_matVecMul hQ]

/-- The pullback identity `S'^rob_w(ω) = S'^rob_{(I,0,l)}(ω^{R,x})`. -/
private theorem IsWindowObservable.obsRobust_envPull (hO : IsWindowObservable n h p O) (ν γ θ₁ : ℝ)
    {w : Window d} (hn : n + 2 ≤ w.scale) (ω : ℤ → ShellField d) :
    obsRobust O ν γ θ₁ w ω =
      obsRobust O ν γ θ₁ (baseWindow d w.scale) (envPull w.rot w.centre ω) := by
  have hQ := w.rot.2
  have hQt := orthogonal_transpose_mem hQ
  set Q : Mat d := (w.rot : Mat d)
  set x := w.centre
  have hQQ : matTranspose (matTranspose Q) = Q := Matrix.transpose_transpose Q
  have hcar : ∀ z, z ∈ (baseWindow d w.scale).carrier ↔ matVecMul Q (z + x) ∈ w.carrier :=
    fun z ↦ by rw [carrier_baseWindow_eq_preimage w]; rfl
  -- the inverse motion
  have hinv : ∀ z, matVecMul Q (matVecMul (matTranspose Q) (z + -matVecMul Q x) + x) = z :=
    fun z ↦ by
      rw [show ∀ u, matVecMul Q (u + x) = matVecMul Q u + matVecMul Q x from
        fun u ↦ Matrix.mulVec_add Q u x, matVecMul_matVecMul_transpose hQ, neg_add_cancel_right]
  have hdist : ∀ z u : Vec d,
      vecNorm (matVecMul Q (z + x) - matVecMul Q (u + x)) = vecNorm (z - u) := fun z u ↦ by
    rw [show matVecMul Q (z + x) - matVecMul Q (u + x) = matVecMul Q (z - u) by
      change Q.mulVec (z + x) - Q.mulVec (u + x) = Q.mulVec (z - u)
      rw [← Matrix.mulVec_sub, add_sub_add_right_eq_sub], vecNorm_matVecMul_orthogonal hQ]
  have hnbhd : ∀ (a : ℝ) z,
      z ∈ (baseWindow d w.scale).nbhd a ↔ matVecMul Q (z + x) ∈ w.nbhd a := fun a z ↦ by
    refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨_, (hcar u).1 hu, (hdist z u).trans_lt h⟩, fun ⟨u, hu, h⟩ ↦ ?_⟩
    refine ⟨_, (hcar _).2 ((hinv u).symm ▸ hu), ?_⟩
    rw [← hinv u, hdist] at h
    exact h
  have hadd : ∀ K : Vec d → Mat d,
      obsAffine O w (fun z ↦ coeffField ν w.scale ω z + K z) =
        obsAffine O (baseWindow d w.scale)
          (fun z ↦ coeffField ν w.scale (envPull Q x ω) z + rigidPull Q x K z) := fun K ↦ by
    rw [hO.obsAffine_rigidPull hn, ← rigidPull_coeffField hQ]
    refine congrArg _ (funext fun z ↦ ?_)
    simp only [rigidPull, Matrix.mul_add, Matrix.add_mul, Q, x]
  change _ = ⨆ K ∈ (baseWindow d w.scale).perturbations γ (2 * θ₁),
    obsAffine O (baseWindow d w.scale)
      fun z ↦ coeffField ν w.scale (envPull Q x ω) z + K z
  refine le_antisymm (iSup₂_le fun K hK ↦ ?_) (iSup₂_le fun K hK ↦ ?_)
  · rw [hadd]
    exact le_iSup₂_of_le (rigidPull Q x K) (robustRigidPull_mem_perturbations hQ x
      (v := baseWindow d w.scale) (w := w) rfl (fun z hz ↦ (hnbhd _ z).1 hz) hK) le_rfl
  · have hK' := robustRigidPull_mem_perturbations hQt (-matVecMul Q x) (v := w)
      (w := baseWindow d w.scale) rfl
      (fun z hz ↦ (hnbhd _ _).2 ((hinv z).symm ▸ hz)) hK
    have hcancel : rigidPull Q x (rigidPull (matTranspose Q) (-matVecMul Q x) K) = K := by
      funext z
      have h1 : matVecMul (matTranspose Q) (matVecMul Q (z + x) + -matVecMul Q x) = z := by
        rw [show matVecMul Q (z + x) = matVecMul Q z + matVecMul Q x from Matrix.mulVec_add Q z x,
          add_neg_cancel_right, matVecMul_transpose_matVecMul hQ]
      simp only [rigidPull, h1, hQQ]
      rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc (matTranspose Q) Q,
        orthogonal_transpose_mul hQ, Matrix.one_mul, Matrix.mul_assoc,
        orthogonal_transpose_mul hQ, Matrix.mul_one]
    refine le_iSup₂_of_le _ hK' (le_of_eq ?_)
    rw [hadd, hcancel]

/-- The mean of `S'^rob_w` is `S̄'^rob_l`, `l` the scale of `w`. -/
theorem IsWindowObservable.lintegral_obsRobust (hO : IsWindowObservable n h p O) (M : ABKModel d) (hR : IsRotationInvariant M)
    (γ θ₁ : ℝ) {w : Window d}
    (hn : n + 2 ≤ w.scale) :
    (∫⁻ ω, obsRobust O M.nu γ θ₁ w ω ∂M.P.toMeasure) =
      obsRobustMean M O γ θ₁ w.scale := by
  have hm : Measurable fun ω ↦ obsRobust O M.nu γ θ₁ (baseWindow d w.scale) ω :=
    hO.measurable_obsRobust M.nu_pos γ θ₁ (w := baseWindow d w.scale) hn fun y _ i j ↦
      (measurable_apply_entry y i j).comp (measurable_coeffField M.nu w.scale)
  simp only [hO.obsRobust_envPull M.nu γ θ₁ hn]
  rw [← lintegral_map hm (measurable_envPull _ _), map_envPull M hR w.rot.2]
  rfl

/-! ### The conditional bound at a child -/

/-- For a child `v` of `w` and a `𝒰_v`-measurable `U ≥ 0`,
`E[U^p S'^{°♭}_v 1_{x_v ≤ θ₁} | 𝒰_w] ≤ S̄'^rob_{l-h} E[U^p | 𝒰_w]` almost surely. -/
theorem IsWindowObservable.condLExp_obsFlatAffine_le (hO : IsWindowObservable n h p O) (M : ABKModel d)
    (hrange : PointRangeDependence M) (hR : IsRotationInvariant M)
    (γ θ₁ : ℝ) (top : ℤ) {w : Window d}
    (hn : n + 2 ≤ w.scale - h) (hh : rhoC d + 3 ≤ (3 : ℝ) ^ h) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) {U : (ℤ → ShellField d) → ℝ≥0∞}
    (hU : Measurable[outsideSigma M (childWindow h w z)] U) :
    (completedLaw M)⁻[{ω | windowShellSum γ top (childWindow h w z) ω ≤ θ₁}.indicator
          (fun ω ↦ U ω ^ p * obsFlatAffine O M.nu top (childWindow h w z) ω) |
        outsideSigma M w]
      ≤ᵐ[completedLaw M] fun ω ↦ obsRobustMean M O γ θ₁ (w.scale - h) *
        (completedLaw M)⁻[fun η ↦ U η ^ p | outsideSigma M w] ω := by
  set v := childWindow h w z
  let S := fun ω ↦ obsRobust O M.nu γ θ₁ v ω
  set R := obsRobustMean M O γ θ₁ (w.scale - h)
  have hwv : outsideSigma M w ≤ outsideSigma M v :=
    (treeWindow_child_sigma M hrange (n := n) (r := 0) (cV := w.scale) le_rfl .root hh hz).2.1
  have hSI : Measurable[insideSigma M v] S :=
    hO.measurable_obsRobust (mΩ := insideSigma M v) M.nu_pos γ θ₁ hn fun _ hx i j ↦
      measurable_coeffField_entry_sigmaLE M M.nu v.scale (closure_carrier_subset_nbhd_one v hx) i j
  have hSpi : Measurable S :=
    hO.measurable_obsRobust M.nu_pos γ θ₁ (w := v) hn fun y _ i j ↦
      (measurable_apply_entry y i j).comp (measurable_coeffField M.nu v.scale)
  have hind : Indep (insideSigma M v) (outsideSigma M v) (completedLaw M) :=
    (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 (indep_insideSigma_outsideSigma M hrange v))
  have hvc := outsideSigma_le_completedSigma M v
  have hwc := outsideSigma_le_completedSigma M w
  have hIc : insideSigma M v ≤ completedSigma M := sigmaLE_le_completedSigma M _ _
  have hmean : (∫⁻ ω, S ω ∂completedLaw M) = R := by
    have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
      Measure.ext fun s hs ↦ by
        rw [trim_measurableSet_eq _ hs]
        rfl
    rw [← lintegral_trim (pi_le_completedSigma M) hSpi, htrim]
    exact hO.lintegral_obsRobust M hR γ θ₁ hn
  have hUp : Measurable[outsideSigma M v] fun ω ↦ U ω ^ p := hU.pow_const p
  have hg : Measurable[outsideSigma M w]
      fun ω ↦ R * (completedLaw M)⁻[fun η ↦ U η ^ p | outsideSigma M w] ω :=
    (measurable_condLExp _ _ _).const_mul R
  -- `E[U^p S'^rob_v | 𝒰_w] = S̄'^rob E[U^p | 𝒰_w]`, by independence and the tower property
  have heq : (fun ω ↦ R * (completedLaw M)⁻[fun η ↦ U η ^ p | outsideSigma M w] ω)
      =ᵐ[completedLaw M]
        (completedLaw M)⁻[fun ω ↦ U ω ^ p * S ω | outsideSigma M w] := by
    let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
    refine ae_eq_condLExp (hm := hwc) (completedLaw M) _ hg fun s hs ↦ ?_
    have hsv : MeasurableSet[outsideSigma M v] s := hwv s hs
    have hprod : (∫⁻ ω in s, U ω ^ p * S ω ∂completedLaw M) =
        (∫⁻ ω in s, U ω ^ p ∂completedLaw M) * R := by
      rw [← hmean, ← lintegral_indicator (hwc s hs), ← lintegral_indicator (hwc s hs),
        ← lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hvc hIc
          hind.symm (hUp.indicator hsv) hSI]
      exact lintegral_congr fun ω ↦ Set.indicator_mul_left s (fun η ↦ U η ^ p) S
    rw [hprod, lintegral_const_mul R ((measurable_condLExp _ _ _).mono hwc le_rfl),
      setLIntegral_condLExp hwc (completedLaw M) _ hs, mul_comm]
  refine (condLExp_mono (mΩ := outsideSigma M w) (ae_of_all _ fun ω ↦ ?_)).trans heq.symm.le
  refine Set.indicator_apply_le' (fun hη ↦ ?_) fun _ ↦ zero_le
  exact mul_le_mul_right
    (obsFlatAffine_le_obsRobust M.nu γ θ₁ top v ω hη) _

end AnomalousScaling.Weighted
