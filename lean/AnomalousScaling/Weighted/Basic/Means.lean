module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.neZero_of_model
public import AnomalousScaling.Prelim.Defs.Rotation
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Frozen.haar_stationarity
import AnomalousScaling.Ext.Range.Haar
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Measurability.Structure
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Defs.Measurability
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The means of the observables of a window

AZ Lemma `l.wt.basic`(c),(d) (`sections/08-weighted.tex:59-61,102-108`): the law of the pulled
back fields, `E S°_V(a_l) ≤ 𝒮_p(l) ≤ C_χ^p B_p^{-1} E S*_V(a_l)`, and, for `R = I`,
`𝖰_V ≤ (d C_χ)^p S*_V(a_l)` and `E 𝖰_V = 𝒮_p(l)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem measurable_coeffField_apply (ν : ℝ) (k : ℤ) (y : Vec d) (i j : Fin d) :
    Measurable fun ω ↦ coeffField ν k ω y i j :=
  (measurable_apply_entry y i j).comp (measurable_coeffField ν k)

/-- The mean of an observable of `a^V_k` is its mean at `a_k`. -/
private theorem lintegral_rigidPull_coeffField (M : ABKModel d) (hR : IsRotationInvariant M)
    (ν : ℝ) (k : ℤ) (V : Window d) {Φ : CoeffField d → ℝ≥0∞}
    (hΦ : Measurable fun ω ↦ Φ (coeffField ν k ω)) :
    (∫⁻ ω, Φ (rigidPull V.rot V.centre (coeffField ν k ω)) ∂M.P.toMeasure) =
      ∫⁻ ω, Φ (coeffField ν k ω) ∂M.P.toMeasure := by
  simp only [rigidPull_coeffField V.rot.2]
  rw [← lintegral_map hΦ (measurable_envPull _ _), map_envPull M hR V.rot.2]

/-- The mean of `S*_V(a_k)` depends on the window only through its scale. -/
theorem lintegral_maximalObservable_coeffField [NeZero d] (M : ABKModel d)
    (hR : IsRotationInvariant M) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ}
    (hp : 0 ≤ p) {V : Window d} (hn : n + 2 ≤ V.scale) (k : ℤ) :
    (∫⁻ ω, maximalObservable σbar Cδ n e' p V (coeffField M.nu k ω) ∂M.P.toMeasure) =
      ∫⁻ ω, maximalObservable σbar Cδ n e' p (baseWindow d V.scale) (coeffField M.nu k ω)
        ∂M.P.toMeasure := by
  simp only [maximalObservable_rigidPull σbar Cδ e' p hn]
  exact lintegral_rigidPull_coeffField M hR M.nu k V
    (measurable_maximalObservable M.nu_pos σbar Cδ e' (V := baseWindow d V.scale) hn hp
      (fun ω ↦ (continuous_coeffField M.nu k ω).matrix_elem)
      (fun ω ↦ coeffField_add_swap M.nu k ω) fun y _ i j ↦
        measurable_coeffField_apply M.nu k y i j)

/-- The mean of `S°_V(a_k)` depends on the window only through its scale. -/
theorem lintegral_affineObservable_coeffField [NeZero d] (M : ABKModel d)
    (hR : IsRotationInvariant M) {n : ℤ} (e' : Vec d) {p : ℝ} (hp : 0 ≤ p) {V : Window d}
    (hn : n + 2 ≤ V.scale) (k : ℤ) :
    (∫⁻ ω, affineObservable n e' p V (coeffField M.nu k ω) ∂M.P.toMeasure) =
      ∫⁻ ω, affineObservable n e' p (baseWindow d V.scale) (coeffField M.nu k ω)
        ∂M.P.toMeasure := by
  simp only [affineObservable_rigidPull e' p hn]
  exact lintegral_rigidPull_coeffField M hR M.nu k V
    (measurable_affineObservable M.nu_pos e' (V := baseWindow d V.scale) hn hp
      (fun ω ↦ (continuous_coeffField M.nu k ω).matrix_elem)
      (fun ω ↦ coeffField_add_swap M.nu k ω) fun y _ i j ↦
        measurable_coeffField_apply M.nu k y i j)

/-- `Q_{x+□_l,y} ξ = (∇F(W, ξ, 0; a_l))_{y+□_n}` for any presentation `W` of the cube `x + □_l`. -/
private theorem matVecMul_cellMatrix_eq [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) {z z' : Fin d → ℤ} (hz : z' - z ∈ cellIndex d n (l - 2))
    (ω : ℤ → ShellField d) {W : Set (Vec d)}
    (hW : W = cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) l)
    (hdom : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
    (ha : IsUniformlyElliptic W (coeffField ν l ω)) (ξ : Vec d) :
    matVecMul (cellMatrix hν hl hz ω) ξ =
      volumeAverageVec (cube ((3 : ℝ) ^ n • fun i ↦ (z' i : ℝ)) n)
        (solutionGrad W hdom (coeffField ν l ω) ha ξ 0) := by
  subst hW
  exact (eq_cellMatrix_iff hν hl hz ω _).1 rfl ξ

private theorem rotCube_one (x : Vec d) (l : ℤ) : rotCube (1 : Mat d) x l = cube x l := by
  have h : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
  rw [rotCube, h, Set.image_id]

private theorem vecDot_matVecMul_eq_transpose (A : Mat d) (v w : Vec d) :
    vecDot v (matVecMul A w) = vecDot (matVecMul (matTranspose A) v) w := by
  rw [show matVecMul (matTranspose A) v = Matrix.vecMul v A from Matrix.mulVec_transpose _ _]
  exact Matrix.dotProduct_mulVec _ _ _

/-- The affine observable bound of AZ Lemma 8.3(c) at positive orders. -/
theorem lintegral_affineObservable_le_structureFunction_of_pos (M : ABKModel d)
    (hR : IsRotationInvariant M) {n : ℤ} {e e' : Vec d}
    (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ} (hp : 0 < p) {V : Window d}
    (hn : n + 2 ≤ V.scale) :
    haveI := neZero_of_model M
    (∫⁻ ω, affineObservable n e' p V (coeffField M.nu V.scale ω) ∂M.P.toMeasure) ≤
      structureFunction M n e e' p V.scale := by
  have := neZero_of_model M
  rw [lintegral_affineObservable_coeffField M hR e' hp.le hn,
    structureFunction_eq_cellAvg_of_pos M hR hn he he' hp]
  refine lintegral_mono fun ω ↦ ?_
  set W := baseWindow d V.scale with hW
  have hfin : (cellIndex d n (V.scale - 2)).Finite := finite_cellIndex d n _
  have := hfin.fintype
  have ha : IsUniformlyElliptic W.carrier (coeffField M.nu V.scale ω) :=
    coeffField_isUniformlyElliptic M.nu_pos _ ω (isDomain_window W).2.1
  rw [affineObservable_eq n e' p ha]
  refine iSup₂_le fun ξ hξ ↦ ENNReal.ofReal_le_ofReal ?_
  change (∑ᶠ z ∈ cellIndex d n (V.scale - 2), _) / _ ≤ _
  rw [cellAvg, ← finsum_subtype_eq_finsum_cond, Nat.card_coe_set_eq,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
  have hz : (y : Fin d → ℤ) - 0 ∈ cellIndex d n (V.scale - 2) := by
    rw [sub_zero]
    exact y.2
  have hcube : W.carrier = cube ((3 : ℝ) ^ n • fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ))
      V.scale := by
    rw [hW, carrier_baseWindow]
    congr 1
    funext i
    simp
  have hQ := matVecMul_cellMatrix_eq M.nu_pos hn hz ω hcube (isDomain_window W) ha ξ
  have hcell : rotCube (W.rot : Mat d) (W.centre + (3 : ℝ) ^ n • fun i ↦ ((y : Fin d → ℤ) i : ℝ))
      n = cube ((3 : ℝ) ^ n • fun i ↦ ((y : Fin d → ℤ) i : ℝ)) n := by
    rw [show W.centre + (3 : ℝ) ^ n • (fun i ↦ ((y : Fin d → ℤ) i : ℝ)) =
      (3 : ℝ) ^ n • fun i ↦ ((y : Fin d → ℤ) i : ℝ) from zero_add _]
    exact rotCube_one _ _
  rw [hcell, show matVecMul (W.rot : Mat d) e' = e' from Matrix.one_mulVec e', ← hQ,
    vecDot_matVecMul_eq_transpose]
  refine (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans_eq ?_
  rw [hξ, mul_one]

/-- **`l.wt.basic`(c), the upper bound**: `E S°_V(a_l) ≤ 𝒮_p(l)`. -/
theorem lintegral_affineObservable_le_structureFunction (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n : ℤ} {e e' : Vec d}
    (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p) {V : Window d}
    (hn : n + 2 ≤ V.scale) :
    haveI := neZero_of_model M
    (∫⁻ ω, affineObservable n e' p V (coeffField M.nu V.scale ω) ∂M.P.toMeasure) ≤
      structureFunction M n e e' p V.scale := by
  have := And.intro hd (And.intro hcstar (And.intro hγ hM))
  exact lintegral_affineObservable_le_structureFunction_of_pos M hR he he' (zero_lt_two.trans_le hp) hn

/-- **`l.wt.basic`(c), the lower bound**: `𝒮_p(l) ≤ C_χ^p B_p^{-1} E S*_V(a_l)`. -/
theorem structureFunction_le_lintegral_maximalObservable (M : ABKModel d)
    (hR : IsRotationInvariant M) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} {e : Vec d} (e' : Vec d)
    (he : vecNorm e = 1) {p : ℝ} (hp : 2 ≤ p) {V : Window d} (hn : n + 2 ≤ V.scale) :
    haveI := neZero_of_model M
    structureFunction M n e e' p V.scale ≤
      ENNReal.ofReal (chiConstant d ^ p * (normalization e' p)⁻¹) *
        ∫⁻ ω, maximalObservable σbar Cδ n e' p V (coeffField M.nu V.scale ω)
          ∂M.P.toMeasure := by
  have := neZero_of_model M
  have := isProbabilityMeasure_haarO (d := d)
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hχ : 0 ≤ chiConstant d ^ p := Real.rpow_nonneg
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) _
  set E := ∫⁻ ω, maximalObservable σbar Cδ n e' p V (coeffField M.nu V.scale ω) ∂M.P.toMeasure
    with hE
  have hmeas : Measurable fun q : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      ENNReal.ofReal (cellMoment M n e e' p V.scale q.2 q.1) :=
    (measurable_cellMoment M n V.scale e e' (by lia) hp).ennreal_ofReal
  have hrot : ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      (∫⁻ ω, ENNReal.ofReal (cellMoment M n e e' p V.scale R ω) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (chiConstant d ^ p) * E := by
    intro R
    set W : Window d := ⟨R, 0, V.scale, 0, funext fun i ↦ by simp⟩ with hW
    have hmean : (∫⁻ ω, maximalObservable σbar Cδ n e' p W (coeffField M.nu V.scale ω)
        ∂M.P.toMeasure) = E := by
      rw [hE, lintegral_maximalObservable_coeffField M hR σbar Cδ e' hp0 (V := W) hn,
        lintegral_maximalObservable_coeffField M hR σbar Cδ e' hp0 hn]
    rw [← hmean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    have ha : IsUniformlyElliptic W.carrier (coeffField M.nu V.scale ω) :=
      coeffField_isUniformlyElliptic M.nu_pos _ ω (isDomain_window W).2.1
    have h := ofReal_windowCellMoment_solutionGrad_le σbar Cδ e' (by linarith only [hp])
      (V := W) hn ha he
    have heq : cellMoment M n e e' p V.scale R ω = windowCellMoment n e' p W
        (solutionGrad W.carrier (isDomain_window W) (coeffField M.nu V.scale ω) ha e 0) := by
      refine congrArg (· / _) (finsum_mem_congr rfl fun z _ ↦ ?_)
      rw [show W.centre + (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) =
        (3 : ℝ) ^ n • fun i ↦ (z i : ℝ) from zero_add _]
      rfl
    rw [heq]
    exact h
  rw [structureFunction, ENNReal.ofReal_mul hχ,
    mul_comm (ENNReal.ofReal (chiConstant d ^ p)), mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  exact (lintegral_mono hrot).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

/-- The cells of `V = (I, 3^n z, l)`. -/
theorem windowCellMoment_eq_of_rot_one {n : ℤ} {V : Window d}
    (hrot : V.rot = 1) {z : Fin d → ℤ}
    (hz : V.centre = (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) (e' : Vec d) (p : ℝ) (G : Vec d → Vec d)
    [Fintype (cellIndex d n (V.scale - 2))] :
    windowCellMoment n e' p V G = (∑ y : cellIndex d n (V.scale - 2),
        |vecDot e' (volumeAverageVec
          (cube ((3 : ℝ) ^ n • fun i ↦ (((z + y.1) i : ℤ) : ℝ)) n) G)| ^ p) /
      (cellIndex d n (V.scale - 2)).ncard := by
  have h1 : (V.rot : Mat d) = 1 := by rw [hrot]; rfl
  rw [windowCellMoment, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ ?_)
  have hc : V.centre + (3 : ℝ) ^ n • (fun i ↦ (y.1 i : ℝ)) =
      (3 : ℝ) ^ n • fun i ↦ (((z + y.1) i : ℤ) : ℝ) := by
    rw [hz, ← smul_add]
    congr 1
    funext i
    simp
  rw [h1, hc, rotCube_one, show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec e']

/-- `𝖰_V` as the average over `y ∈ 3^nℤ^d ∩ □_{l-2}` of the cells `z + y`. -/
private theorem windowCellMatrixMoment_eq_sum [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) (z : Fin d → ℤ) (e' : Vec d) (p : ℝ) (ω : ℤ → ShellField d)
    [Fintype (cellIndex d n (l - 2))] :
    windowCellMatrixMoment hν hl z e' p ω = (∑ y : cellIndex d n (l - 2),
        vecNorm (matVecMul (matTranspose (cellMatrix hν hl (z := z) (z' := z + y.1)
          (by rw [add_sub_cancel_left]; exact y.2) ω)) e') ^ p) /
      (cellIndex d n (l - 2)).ncard := by
  let E : cellIndex d n (l - 2) ≃ {z' : Fin d → ℤ | z' - z ∈ cellIndex d n (l - 2)} :=
    { toFun := fun y ↦ ⟨z + y.1, by
        change z + y.1 - z ∈ cellIndex d n (l - 2)
        rw [add_sub_cancel_left]
        exact y.2⟩
      invFun := fun y ↦ ⟨y.1 - z, y.2⟩
      left_inv := fun y ↦ Subtype.ext (add_sub_cancel_left z y.1)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel z y.1) }
  rw [windowCellMatrixMoment, ← finsum_comp_equiv E, finsum_eq_sum_of_fintype]

/-- **`l.wt.basic`(d), the bound**: `𝖰_V ≤ (d C_χ)^p S*_V(a_l)` for `V = (I, 3^n z, l)`. -/
theorem ofReal_windowCellMatrixMoment_le [NeZero d] {ν : ℝ} (hν : 0 < ν) (σbar : ℤ → ℝ)
    (Cδ : ℝ) {n : ℤ} {V : Window d} (hn : n + 2 ≤ V.scale) (hrot : V.rot = 1)
    {z : Fin d → ℤ} (hz : V.centre = (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) (e' : Vec d) {p : ℝ}
    (hp : 1 ≤ p) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (windowCellMatrixMoment hν hn z e' p ω) ≤
      ENNReal.ofReal (((d : ℝ) * chiConstant d) ^ p) *
        maximalObservable σbar Cδ n e' p V (coeffField ν V.scale ω) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  have hχ : 0 ≤ chiConstant d :=
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hfin : (cellIndex d n (V.scale - 2)).Finite := finite_cellIndex d n _
  have := hfin.fintype
  have ha : IsUniformlyElliptic V.carrier (coeffField ν V.scale ω) :=
    coeffField_isUniformlyElliptic hν _ ω (isDomain_window V).2.1
  have hcube : V.carrier = cube ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) V.scale := by
    change rotCube (V.rot : Mat d) V.centre V.scale = _
    rw [show (V.rot : Mat d) = 1 by rw [hrot]; rfl, hz, rotCube_one]
  set F : Fin d → Vec d → Vec d := fun i ↦ solutionGrad V.carrier (isDomain_window V)
    (coeffField ν V.scale ω) ha (basisVec i) 0
  have hle : windowCellMatrixMoment hν hn z e' p ω ≤
      (d : ℝ) ^ (p - 1) * ∑ i, windowCellMoment n e' p V (F i) := by
    simp only [windowCellMatrixMoment_eq_sum, windowCellMoment_eq_of_rot_one hrot hz]
    rw [← Finset.sum_div, ← mul_div_assoc, Finset.sum_comm, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
    have hy : z + y.1 - z ∈ cellIndex d n (V.scale - 2) := by
      rw [add_sub_cancel_left]
      exact y.2
    set v := matVecMul (matTranspose (cellMatrix hν hn hy ω)) e' with hv
    have hvi : ∀ i, v i = vecDot e' (volumeAverageVec
        (cube ((3 : ℝ) ^ n • fun j ↦ (((z + y.1) j : ℤ) : ℝ)) n) (F i)) := fun i ↦ by
      rw [← matVecMul_cellMatrix_eq hν hn hy ω hcube (isDomain_window V) ha,
        vecDot_matVecMul_eq_transpose, ← hv]
      simp [vecDot, basisVec_apply]
    simp only [← hvi]
    have hnorm : vecNorm v ≤ ∑ i, |v i| := by
      rw [vecNorm, PiLp.norm_eq_of_L2,
        Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    refine (Real.rpow_le_rpow (vecNorm_nonneg v) hnorm hp0.le).trans ?_
    have h := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ v hp
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have he : ∀ i : Fin d, vecNorm (basisVec i : Vec d) = 1 := fun i ↦ by
    have h : (basisVec i : Vec d) = Pi.single i 1 := by
      funext j
      simp only [basisVec_apply, Pi.single_apply]
    rw [h, vecNorm, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hC : ∀ i, ENNReal.ofReal (windowCellMoment n e' p V (F i)) ≤
      ENNReal.ofReal (chiConstant d ^ p) *
        maximalObservable σbar Cδ n e' p V (coeffField ν V.scale ω) := fun i ↦
    ofReal_windowCellMoment_solutionGrad_le σbar Cδ e' hp0 hn ha (he i)
  have hdp : (d : ℝ) ^ (p - 1) * d = (d : ℝ) ^ p := by
    rw [← Real.rpow_add_one hd.ne', sub_add_cancel]
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ windowCellMoment_nonneg _ _ _ _ _]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ ↦ hC i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
    hdp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), ← Real.mul_rpow hd.le hχ]

/-- The mean cell moment of AZ Lemma 8.3(d) at every positive order. -/
theorem lintegral_windowCellMatrixMoment_of_pos (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l)
    (z : Fin d → ℤ) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ}
    (hp : 0 < p) :
    haveI := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω) ∂M.P.toMeasure) =
      structureFunction M n e e' p l := by
  have := neZero_of_model M
  have hfin : (cellIndex d n (l - 2)).Finite := finite_cellIndex d n _
  have := hfin.fintype
  set f : (cellIndex d n (l - 2) → Mat d) → ℝ≥0∞ := fun Q ↦ ENNReal.ofReal
    ((∑ y, vecNorm (matVecMul (matTranspose (Q y)) e') ^ p) /
      (cellIndex d n (l - 2)).ncard)
  have hf : Measurable f := by
    refine ((Finset.measurable_sum _ fun y _ ↦ ?_).div_const _).ennreal_ofReal
    refine (Real.continuous_rpow_const hp.le).measurable.comp ?_
    have hv : Measurable fun Q : cellIndex d n (l - 2) → Mat d ↦
        matVecMul (matTranspose (Q y)) e' :=
      Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun j _ ↦
        (((measurable_pi_apply y).eval (a := j)).eval (a := i)).mul_const _
    exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable.comp hv
  have hQm : ∀ w : Fin d → ℤ, Measurable fun ω (y : cellIndex d n (l - 2)) ↦
      cellMatrix M.nu_pos hl (z := w) (z' := w + y)
        (by rw [add_sub_cancel_left]; exact y.2) ω := fun w ↦
    Measurable.of_eval fun y ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_cellMatrix M.nu_pos hl _ i j
  have h0 : structureFunction M n e e' p l = ∫⁻ ω, f (fun y ↦
      cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ∂M.P.toMeasure := by
    rw [structureFunction_eq_cellAvg_of_pos M hR hl he he' hp]
    refine lintegral_congr fun ω ↦ ?_
    rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_coe_set_eq]
  have h0m : Measurable fun (ω : ℤ → ShellField d) (y : cellIndex d n (l - 2)) ↦
      cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω :=
    Measurable.of_eval fun y ↦ Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_cellMatrix M.nu_pos hl _ i j
  have h1 : (∫⁻ ω, ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω)
        ∂M.P.toMeasure) =
      ∫⁻ ω, f (fun y : cellIndex d n (l - 2) ↦ cellMatrix M.nu_pos hl (z := z)
        (z' := z + y.1) (by rw [add_sub_cancel_left]; exact y.2) ω) ∂M.P.toMeasure :=
    lintegral_congr fun ω ↦ congrArg ENNReal.ofReal
      (windowCellMatrixMoment_eq_sum M.nu_pos hl z e' p ω)
  have haar := AnomalousScaling.haar_stationarity d hd cstar hcstar γ hγ M hM hR n e e' he he'
  rw [h1, h0, ← lintegral_map hf (hQm z), (haar.2 l hl z).2, lintegral_map hf h0m]

/-- **`l.wt.basic`(d), the mean**: `E 𝖰_V = 𝒮_p(l)` for `V = (I, 3^n z, l)`. -/
theorem lintegral_windowCellMatrixMoment (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l)
    (z : Fin d → ℤ) {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1) {p : ℝ}
    (hp : 2 ≤ p) :
    haveI := neZero_of_model M
    (∫⁻ ω, ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω) ∂M.P.toMeasure) =
      structureFunction M n e e' p l := by
  exact lintegral_windowCellMatrixMoment_of_pos hd hcstar hγ M hM hR hl z he he' (zero_lt_two.trans_le hp)

end AnomalousScaling.Weighted
