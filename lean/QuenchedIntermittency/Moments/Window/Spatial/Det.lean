module

public import QuenchedIntermittency.Moments.Window.Spatial.Osc
public import QuenchedIntermittency.Moments.Window.Spatial.Cell
public import AnomalousScaling.Frozen.Defs.solutionFun
import IntermittentField.Exponents.Joining.Window.Pair
import QuenchedIntermittency.Moments.Window.Spatial.Prod
public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Exponents.Joining.Chain.Event
public import AnomalousScaling.Weighted.Defs.Observables
import IntermittentField.Exponents.Maximal.Geometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import IntermittentField.Exponents.Joining.Window.Det
import IntermittentField.Frozen.eq_cubeMatrix_iff
import AnomalousScaling.Weighted.Defs.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# Proposition 5.4(b), Step 1: the pointwise bound (e.mom.det)

`sections/03-moments.tex:96-99`. For two realizations `ω, ω'` of the shells with `a_m(ω) = a_m(ω')` off the cubes
`Q_α = x_α + □_{l+j_d}`, the product over the windows `w_β` of the averages `A_β` of `|𝔹_{□_m,Q} ξ|^p` over the cells
of the inner cubes satisfies `∏_β A_β ≤ C^p ∏_β F_β ∑_α R_α^{rp/2}`, with `F_β = Z_β^p ∑_j S^♭_{β,e_j}` and
`R_α = (Z_α Z'_α)⁴ M(U_{*,α}; v)²`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace QuenchedIntermittency.Moments

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The centring matrix of `qiresampleZ` is skew. -/
theorem qiresample_H_skew (ω : ℤ → ShellField d) (x : Vec d) (i m : ℤ) :
    matTranspose (volumeAverageMat (rotCube 1 x i) (TwoLevel.shellBand ω i m)) =
      -volumeAverageMat (rotCube 1 x i) (TwoLevel.shellBand ω i m) :=
  matTranspose_volumeAverageMat_of_skew
    (rotCube_isDomain (one_mem _) x i).1.measurableSet (fun y _ ↦ TwoLevel.matTranspose_shellBand ω i m y)

/-- Each cube of the family is controlled by `qiresampleZ`. -/
theorem qiresampleZ_ge (M : ABKModel d) (i m : ℤ) {N : ℕ} (x : Fin (N + 1) → Vec d) (ω : ℤ → ShellField d)
    (j : Fin (N + 1)) :
    1 + homogErrorS (1 / 32) 1 (x j) i
      (fun y ↦ (coeffField M.nu m ω).toFun y - volumeAverageMat (rotCube 1 (x 0) i) (TwoLevel.shellBand ω i m))
      (Annealed.sigmaBar M i) ≤ qiresampleZ M i m x ω :=
  add_le_add_right (le_ciSup (f := fun j : Fin (N + 1) ↦ homogErrorS (1 / 32) 1 (x j) i
    (fun y ↦ (coeffField M.nu m ω).toFun y - volumeAverageMat (rotCube 1 (x 0) i) (TwoLevel.shellBand ω i m))
    (Annealed.sigmaBar M i)) (Finite.bddAbove_range _) j) 1

/-- `1 ≤ qiresampleZ`. -/
theorem qiresampleZ_one_le (M : ABKModel d) (i m : ℤ) {N : ℕ} (x : Fin (N + 1) → Vec d) (ω : ℤ → ShellField d) :
    1 ≤ qiresampleZ M i m x ω :=
  le_add_of_nonneg_right (Real.iSup_nonneg fun _ ↦ homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..)

/-- From `M² ≤ C Z² T` to `M^p ≤ C^{p/2} Z^p T^{p/2}`, in `ℝ≥0∞`. -/
private theorem qiwinB2_osc_pow_le {p : ℝ} (hp : 0 < p) {M C Z T : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (hT : 0 ≤ T) (h : M ^ 2 ≤ C * Z ^ 2 * T) :
    ENNReal.ofReal M ^ p ≤ ENNReal.ofReal (C ^ (p / 2)) * ENNReal.ofReal Z ^ p * ENNReal.ofReal T ^ (p / 2) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hM hp.le, ENNReal.ofReal_rpow_of_nonneg hZ hp.le,
    ENNReal.ofReal_rpow_of_nonneg hT (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : M ^ p = (M ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
    congr 1
    push_cast
    ring
  have e' : Z ^ p = (Z ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]
    congr 1
    push_cast
    ring
  rw [e, e', ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

/-- The oscillation chain with the variables `Z` of `qiresampleZ`: for the solutions `u`, `v` of `a_m(ω)`, `a_m(ω')` in
`□_m` with `u - v ∈ H¹₀`, `M(W_β;u)² ≤ C Z_β² ∑_α R_α`. -/
theorem qiwinB2_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m l : ℤ) (ι : Type) [Fintype ι] (x xW : ι → Vec d),
      (∀ α, cube (x α) (l + jd + 4) ⊆ cube 0 m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (l + jd + 2)) →
      (∀ α, rotCube 1 (xW α) l ⊆ cube (x α) (l + jd)) →
      ∀ ω ω' : ℤ → ShellField d,
      (∀ y, (∀ α, y ∉ cube (x α) (l + jd)) → coeffField M.nu m ω y = coeffField M.nu m ω' y) →
      ∀ u v : H1Function (cube 0 m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω') (cube 0 m) v 0 →
      (∃ w : H10Function (cube 0 m), w.toH1Function = u - v) →
      ∀ β, cubeOscillation (rotCube 1 (xW β) l) l u.toFun ^ 2 ≤
        C * qiresampleZ M l m (fun _ : Fin 1 ↦ xW β) ω ^ 2 * ∑ α,
          (qiresampleZ M (l + jd - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω *
            qiresampleZ M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω') ^ 4 *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2 := by
  obtain ⟨C₁, γ₀, hC₁, hγ₀, Hosc⟩ := qiwinB2_osc d hd cstar hcstar jd
  refine ⟨C₁, γ₀, hC₁, hγ₀, fun γ hγ hle M hM hrot m l ι _ x xW hQ hdisj hWQ ω ω' hag u v hu hv hw' ↦ ?_⟩
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (d := d) 0 m).2.1
  have ha' := coeffField_isUniformlyElliptic M.nu_pos m ω' (cube_isDomain (d := d) 0 m).2.1
  have h1 := Hosc γ hγ hle M hM hrot 0 m l ι x xW hQ hdisj hWQ M.nu M.nu_pos _ _ ha ha'
    (Filter.Eventually.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu m ω p)
    (Filter.Eventually.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu m ω' p)
    (Filter.Eventually.of_forall fun p hp ↦ hag p hp) u v hu hv hw'
  refine h1 (fun β ↦ volumeAverageMat (rotCube 1 (xW β) l) (TwoLevel.shellBand ω l m))
    (fun α ↦ volumeAverageMat (rotCube 1 (exreplCentre (x α) (l + jd) (exjIdx 0)) (l + jd - 2))
      (TwoLevel.shellBand ω (l + jd - 2) m))
    (fun α ↦ volumeAverageMat (rotCube 1 (x α) (l + jd + 4)) (TwoLevel.shellBand ω' (l + jd + 4) m))
    (fun β ↦ qiresample_H_skew ω _ _ _) (fun α ↦ qiresample_H_skew ω _ _ _)
    (fun α ↦ qiresample_H_skew ω' _ _ _) (fun β ↦ qiresampleZ M l m (fun _ : Fin 1 ↦ xW β) ω)
    (fun α ↦ qiresampleZ M (l + jd - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω)
    (fun α ↦ qiresampleZ M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω') ?_ ?_ ?_
  · intro β
    exact qiresampleZ_ge M l m (fun _ : Fin 1 ↦ xW β) ω 0
  · intro α k hk
    obtain ⟨j, rfl⟩ := exjIdx_surj hk
    exact qiresampleZ_ge M (l + jd - 2) m (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω j
  · intro α
    exact qiresampleZ_ge M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω' 0

/-- The oscillation form of (e.mom.det): the product over the windows of `M(W_β;u)^t F_β`, with arbitrary
factors `F_β`, is at most `C^t ∏_β Z_β^t F_β ∑_α R_α^{rt/2}`. -/
theorem qiwin_oscillation_det (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (jd : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (t : ℝ), 1 ≤ t → ∀ (m l : ℤ) (ι : Type) [Fintype ι] [Nonempty ι],
      Fintype.card ι ≤ 2 → ∀ (F : ι → ℝ≥0∞) (x xW : ι → Vec d),
      (∀ α, cube (x α) (l + jd + 4) ⊆ cube 0 m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (l + jd + 2)) →
      (∀ β, cube (xW β) l ⊆ cube (x β) (l + jd)) →
      ∀ ω ω' : ℤ → ShellField d,
      (∀ y, (∀ α, y ∉ cube (x α) (l + jd)) → coeffField M.nu m ω y = coeffField M.nu m ω' y) →
      ∀ ξ : Vec d,
      ∏ β, (ENNReal.ofReal (cubeOscillation (cube (xW β) l) l
            (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) ^ t * F β) ≤
        ENNReal.ofReal (C ^ t) *
          (∏ β, ENNReal.ofReal (qiresampleZ M l m (fun _ : Fin 1 ↦ xW β) ω) ^ t * F β) *
        ∑ α, ENNReal.ofReal ((qiresampleZ M (l + jd - 2) m
              (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω *
              qiresampleZ M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω') ^ 4 *
            cubeOscillation (cube (x α) (l + jd + 4)) (l + jd + 4)
              (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω')
              (coeffField_isUniformlyElliptic M.nu_pos m ω' (cube_isDomain 0 m).2.1) ξ 0) ^ 2) ^
          ((Fintype.card ι : ℝ) * t / 2) := by
  obtain ⟨C₁, γ₀, hC₁, hγ₀, Hch⟩ := qiwinB2_chain d hd cstar hcstar jd
  set k : ℝ := 1 + C₁ with hk
  have hk1 : 1 ≤ k := by linarith only [hk, hC₁]
  refine ⟨2 * k ^ 2, γ₀, by nlinarith only [hk1], hγ₀, fun γ hγ hle M hM hrot t ht m l ι _ _ hcard F x xW hQ
    hdisj hWQ ω ω' hag ξ ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (d := d) 0 m).2.1
  have ha' := coeffField_isUniformlyElliptic M.nu_pos m ω' (cube_isDomain (d := d) 0 m).2.1
  obtain ⟨u, v, hu, hv, hw', hufun, -, hvfun⟩ :=
    exjwin_pair_cube 0 m (coeffField M.nu m ω) (coeffField M.nu m ω') ha ha' ξ
  have hosc := Hch γ hγ hle M hM hrot m l ι x xW hQ hdisj
    (fun β ↦ by rw [compare_rotCube_one]; exact hWQ β) ω ω' hag u v hu hv hw'
  have hsub (β) : cube (xW β) l ⊆ cube 0 m :=
    (hWQ β).trans ((exjwin_cube_mono (x β) (by omega)).trans (hQ β))
  have huosc (β) := exjwin_osc_congr l (ae_restrict_of_ae_restrict_of_subset (hsub β) hufun)
  have hvosc (α) := exjwin_osc_congr (l + jd + 4) (ae_restrict_of_ae_restrict_of_subset (hQ α) hvfun)
  simp only [compare_rotCube_one, huosc, hvosc] at hosc
  refine qiwinB2_prod_le_of_one_le hcard ht hk1 fun β ↦ ?_
  have hR0 (α : ι) : 0 ≤ (qiresampleZ M (l + jd - 2) m
        (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω *
        qiresampleZ M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω') ^ 4 *
      cubeOscillation (cube (x α) (l + jd + 4)) (l + jd + 4)
        (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω')
              (coeffField_isUniformlyElliptic M.nu_pos m ω' (cube_isDomain 0 m).2.1) ξ 0) ^ 2 := by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun α _ ↦ hR0 α]
  have hb := qiwinB2_osc_pow_le ht0 (mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)) hC₁.le
    (zero_le_one.trans (qiresampleZ_one_le M l m _ ω)) (Finset.sum_nonneg fun α _ ↦ hR0 α) (hosc β)
  have hkc : ENNReal.ofReal (C₁ ^ (t / 2)) ≤ ENNReal.ofReal (k ^ t) :=
    ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hC₁.le (by linarith only [hk]) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hk1 (by linarith only [ht0])))
  refine (mul_le_mul' (hb.trans (mul_le_mul' (mul_le_mul' hkc le_rfl) le_rfl)) le_rfl).trans_eq ?_
  ring

/-- The cell averages of the windows against their oscillations and maximal observables, in the product over
at most two windows: the cell bound of each window, with the normalized oscillation of the solution. -/
theorem qiwin_prod_cellAvg_le (M : ABKModel d) (Cδ : ℝ) {n m l : ℤ} {p : ℝ} (hp : 1 ≤ p) {ι : Type}
    [Fintype ι] (hcard : Fintype.card ι ≤ 2) (w : ι → Window d) (hw : ∀ β, (w β).rot = 1 ∧ (w β).scale = l)
    (hn : n + 2 ≤ l) (hm : l ≤ m) (hsub : ∀ β, (w β).carrier ⊆ cube 0 m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ∏ β, ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (w β).centre (l - 2)} fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) ≤
      ENNReal.ofReal (((d : ℝ) ^ 2) ^ p) *
        ∏ β, (ENNReal.ofReal (cubeOscillation (cube (w β).centre l) l
            (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0)) ^ p *
          ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w β) ω) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain (d := d) 0 m).2.1
  obtain ⟨u, -, hu, -, -, hufun, hugrad, -⟩ :=
    exjwin_pair_cube 0 m (coeffField M.nu m ω) (coeffField M.nu m ω) ha ha ξ
  refine (Finset.prod_le_prod fun β _ ↦ ?_).trans ((Finset.prod_mul_distrib
    (f := fun _ : ι ↦ ENNReal.ofReal ((d : ℝ) ^ p))).le.trans (mul_le_mul' ?_ le_rfl))
  · have hcell := qiwinB2_cell_le M Cδ hp (w β) (hw β).1 (by rwa [(hw β).2]) (by rwa [(hw β).2]) (hsub β)
      ω ξ u hu hugrad
    have hcar : (w β).carrier = cube (w β).centre l := by
      rw [exmax_carrier_of_rot_one (hw β).1, (hw β).2]
    rw [(hw β).2, exjwin_osc_congr l (ae_restrict_of_ae_restrict_of_subset (hcar ▸ hsub β) hufun),
      mul_assoc] at hcell
    exact hcell
  · rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hd1 ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (zero_le_one.trans hp)

/-- **(e.mom.det)**, in `ℝ≥0∞`. -/
theorem qiwinB2_det_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (Cδ : ℝ) (n : ℤ) (p : ℝ), 1 ≤ p → ∀ (m l : ℤ) (ι : Type) [Fintype ι] [Nonempty ι],
      Fintype.card ι ≤ 2 → ∀ (w : ι → Window d) (x : ι → Vec d),
      (∀ β, (w β).rot = 1 ∧ (w β).scale = l) → n + 2 ≤ l → l ≤ m →
      (∀ α, cube (x α) (l + jd + 4) ⊆ cube 0 m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (l + jd + 2)) →
      (∀ β, (w β).carrier ⊆ cube (x β) (l + jd)) →
      ∀ ω ω' : ℤ → ShellField d,
      (∀ y, (∀ α, y ∉ cube (x α) (l + jd)) → coeffField M.nu m ω y = coeffField M.nu m ω' y) →
      ∀ ξ : Vec d,
      ENNReal.ofReal (∏ β, cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (w β).centre (l - 2)} fun z ↦
          vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) ≤
        ENNReal.ofReal (C ^ p) *
          (∏ β, ENNReal.ofReal (qiresampleZ M l m (fun _ : Fin 1 ↦ (w β).centre) ω) ^ p *
            ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w β) ω) *
        ∑ α, ENNReal.ofReal ((qiresampleZ M (l + jd - 2) m
              (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω *
              qiresampleZ M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω') ^ 4 *
            cubeOscillation (cube (x α) (l + jd + 4)) (l + jd + 4)
              (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω')
                (coeffField_isUniformlyElliptic M.nu_pos m ω' (cube_isDomain 0 m).2.1) ξ 0) ^ 2) ^
          ((Fintype.card ι : ℝ) * p / 2) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := qiwin_oscillation_det d hd cstar hcstar jd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨(d : ℝ) ^ 2 * C, γ₀, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hC, hγ₀,
    fun γ hγ hle M hM hrot Cδ n p hp m l ι _ _ hcard w x hw hnl hlm hQ hdisj hWQ ω ω' hag ξ ↦ ?_⟩
  have hsub (β) : (w β).carrier ⊆ cube 0 m :=
    (hWQ β).trans ((exjwin_cube_mono (x β) (by omega)).trans (hQ β))
  have hnn : ∀ β, 0 ≤ cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (w β).centre (l - 2)} fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p := fun β ↦
    div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_prod_of_nonneg fun β _ ↦ hnn β]
  refine (qiwin_prod_cellAvg_le M Cδ hp hcard w hw hnl hlm hsub ω ξ).trans ((mul_le_mul' le_rfl
    (H γ hγ hle M hM hrot p hp m l ι hcard _ x (fun β ↦ (w β).centre) hQ hdisj (fun β ↦ ?_)
      ω ω' hag ξ)).trans_eq ?_)
  · rw [← (hw β).2, ← exmax_carrier_of_rot_one (hw β).1, (hw β).2]
    exact hWQ β
  · rw [Real.mul_rpow (by positivity) (zero_le_one.trans hC), ENNReal.ofReal_mul (by positivity)]
    simp only [mul_assoc]

/-- **(e.mom.det)**, in `ℝ≥0∞`. -/
theorem qiwinB2_det (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (Cδ : ℝ) (n : ℤ) (p : ℝ), 2 ≤ p → ∀ (m l : ℤ) (ι : Type) [Fintype ι] [Nonempty ι],
      Fintype.card ι ≤ 2 → ∀ (w : ι → Window d) (x : ι → Vec d),
      (∀ β, (w β).rot = 1 ∧ (w β).scale = l) → n + 2 ≤ l → l ≤ m →
      (∀ α, cube (x α) (l + jd + 4) ⊆ cube 0 m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (l + jd + 2)) →
      (∀ β, (w β).carrier ⊆ cube (x β) (l + jd)) →
      ∀ ω ω' : ℤ → ShellField d,
      (∀ y, (∀ α, y ∉ cube (x α) (l + jd)) → coeffField M.nu m ω y = coeffField M.nu m ω' y) →
      ∀ ξ : Vec d,
      ENNReal.ofReal (∏ β, cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (w β).centre (l - 2)} fun z ↦
          vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) ≤
        ENNReal.ofReal (C ^ p) *
          (∏ β, ENNReal.ofReal (qiresampleZ M l m (fun _ : Fin 1 ↦ (w β).centre) ω) ^ p *
            ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w β) ω) *
        ∑ α, ENNReal.ofReal ((qiresampleZ M (l + jd - 2) m
              (fun k : Fin (exjN d + 1) ↦ exreplCentre (x α) (l + jd) (exjIdx k)) ω *
              qiresampleZ M (l + jd + 4) m (fun _ : Fin 1 ↦ x α) ω') ^ 4 *
            cubeOscillation (cube (x α) (l + jd + 4)) (l + jd + 4)
              (TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω')
                (coeffField_isUniformlyElliptic M.nu_pos m ω' (cube_isDomain 0 m).2.1) ξ 0) ^ 2) ^
          ((Fintype.card ι : ℝ) * p / 2) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := qiwinB2_det_of_one_le d hd cstar hcstar jd
  exact ⟨C, γ₀, hC, hγ₀, fun γ hγ hγ₁ M hM hrot Cδ n p hp ↦
    H γ hγ hγ₁ M hM hrot Cδ n p (one_le_two.trans hp)⟩

end QuenchedIntermittency.Moments
