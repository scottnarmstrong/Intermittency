module

public import AnomalousScaling.Ext.Increment.Tree.Defs
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Affine.Decomposition
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Homogeneity
import AnomalousScaling.Weighted.Tree.RecursionMoments

/-!
# Observables of admissible pairs

AZ Lemmas `l.wt.basic`(a),(b) and `l.wt.affine` for an observable of windows (used in
`sections/14-increments.tex`, Lemma `l.inc.level`): homogeneity over the pairs of finite size,
`S'° ≤ C_χ^p S'*`, and the affine decomposition of a solution.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ} [NeZero d] {n : ℤ} {h : ℕ} {p : ℝ} {O : Window d → (Vec d → ℝ) → ℝ≥0∞}

private theorem obs_root (hp : 0 < p) (x : ℝ≥0∞) : (x ^ p) ^ (1 / p) = x := by
  rw [one_div, ENNReal.rpow_rpow_inv hp.ne']

/-- An observable vanishes on the functions which are constant in the window. -/
theorem IsWindowObservable.eq_zero (hO : IsWindowObservable n h p O) (hp : 0 < p) {V : Window d}
    (hV : n + 2 ≤ V.scale) {u : Vec d → ℝ} (k : ℝ)
    (hu : u =ᵐ[volume.restrict V.carrier] fun _ ↦ k) : O V u = 0 := by
  have h0 : MemLp (fun _ : Vec d ↦ (0 : ℝ)) 2 (volume.restrict V.carrier) := MemLp.zero'
  have h1 := hO.smul hV h0 (le_refl (0 : ℝ))
  simp only [mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, zero_mul] at h1
  rw [← h1]
  exact hO.congr_add_const hV h0 k (by simpa only [zero_add] using hu)

theorem IsWindowObservable.congr_ae (hO : IsWindowObservable n h p O) {V : Window d}
    (hV : n + 2 ≤ V.scale) {u v : Vec d → ℝ} (hv : MemLp v 2 (volume.restrict V.carrier))
    (h : u =ᵐ[volume.restrict V.carrier] v) : O V u = O V v :=
  hO.congr_add_const hV hv 0 (by simpa only [add_zero] using h)

/-- Homogeneity: a pair of finite size `N` has observable at most `N^p S'*_V`. -/
theorem IsWindowObservable.le_obsMaximal (hO : IsWindowObservable n h p O) (hp : 0 < p)
    {V : Window d} (hV : n + 2 ≤ V.scale) {σbar : ℤ → ℝ} {Cδ : ℝ} {a : CoeffField d}
    {u : H1Function V.carrier} {g : Vec d → Vec d} (hu : IsAdmissiblePair V a u g) {N : ℝ≥0∞}
    (hN : N ≠ ⊤) (h : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≤ N) :
    O V u.toFun ≤ N ^ p * obsMaximal O σbar Cδ V a := by
  -- the bound at every larger positive number
  have key : ∀ N' : ℝ, 0 < N' → N ≤ ENNReal.ofReal N' →
      O V u.toFun ≤ ENNReal.ofReal N' ^ p * obsMaximal O σbar Cδ V a := fun N' hN' hle ↦ by
    have hs : normalizedSize σbar Cδ V.scale V.carrier (N'⁻¹ • u).toFun (fun y ↦ N'⁻¹ • g y) ≤ 1 := by
      change normalizedSize σbar Cδ V.scale V.carrier (fun y ↦ N'⁻¹ * u.toFun y) _ ≤ 1
      rw [normalizedSize_smul σbar Cδ V.scale V.carrier (inv_pos.2 hN')]
      refine (mul_le_mul_right (h.trans hle) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hN'.le), inv_mul_cancel₀ hN'.ne', ENNReal.ofReal_one]
    have h1 : O V (N'⁻¹ • u).toFun ≤ obsMaximal O σbar Cδ V a :=
      le_iSup₂_of_le (N'⁻¹ • u) (fun y ↦ N'⁻¹ • g y) (le_iSup₂_of_le (hu.smul N'⁻¹) hs le_rfl)
    have h2 := hO.smul hV (N'⁻¹ • u).memL2 hN'.le
    have h3 : (fun x ↦ N' * (N'⁻¹ • u).toFun x) = u.toFun := by
      funext x
      change N' * (N'⁻¹ * u.toFun x) = _
      rw [mul_inv_cancel_left₀ hN'.ne']
    rw [← h3, h2]
    exact mul_le_mul_right h1 _
  rcases eq_or_ne N 0 with rfl | h0
  · -- a pair of size zero is constant
    have hosc : cubeOscillation V.carrier V.scale u.toFun ≤ 0 := by
      have := (le_self_add.trans h : ENNReal.ofReal _ ≤ 0)
      exact ENNReal.ofReal_eq_zero.1 (le_antisymm this zero_le)
    have hdom := isDomain_window V
    have hvol : 0 < (volume V.carrier).toReal := ENNReal.toReal_pos
      (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict V.carrier) :=
      isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
    set k := volumeAverage V.carrier u.toFun
    have hL : MemLp (fun x ↦ u.toFun x - k) 2 (volume.restrict V.carrier) :=
      u.memL2.sub (memLp_const k)
    have hn : normalizedL2On V.carrier (fun x ↦ u.toFun x - k) = 0 := by
      refine le_antisymm ?_ (normalizedL2On_nonneg _ _)
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (-V.scale) := zpow_pos three_pos _
      exact nonpos_of_mul_nonpos_right hosc h3
    have hi : ∫ x in V.carrier, (u.toFun x - k) ^ 2 = 0 := by
      have h1 := (Real.sqrt_eq_zero (mul_nonneg (inv_nonneg.2 hvol.le)
        (integral_nonneg fun x ↦ sq_nonneg _))).1 hn
      exact (mul_eq_zero.1 h1).resolve_left (inv_pos.2 hvol).ne'
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (u.toFun x - k))
      hL.integrable_sq).1 hi
    rw [hO.eq_zero hp hV k (hae.mono fun x hx ↦ sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))]
    exact zero_le
  · have h1 := key N.toReal (ENNReal.toReal_pos h0 hN) (ENNReal.ofReal_toReal hN).ge
    rwa [ENNReal.ofReal_toReal hN] at h1

/-- The affine solution of slope `ξ` as an `H¹` function, with the same observable. -/
theorem IsWindowObservable.exists_affine (hO : IsWindowObservable n h p O) {V : Window d}
    (hV : n + 2 ≤ V.scale) {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) (ξ : Vec d) :
    ∃ Φ : H1Function V.carrier,
      Φ.toFun =ᵐ[volume.restrict V.carrier] TwoLevel.solutionFun V.carrier
        (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0 ∧
      IsAdmissiblePair V a Φ (fun _ ↦ 0) ∧
      O V (TwoLevel.solutionFun V.carrier (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0) =
        O V Φ.toFun := by
  obtain ⟨Φ, -, hfun, -, hsol⟩ := exists_h1_of_isWeakSolution
    (isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale)
    ((eq_solution_iff _ (isDomain_window V) a ha ξ 0 _).1 rfl)
  refine ⟨Φ, hfun, ⟨MemLp.zero', fun φ ↦ ?_⟩, hO.congr_ae hV Φ.memL2 hfun.symm⟩
  refine (hsol φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V.carrier)] with x hx
  exact congrArg (fun z : Vec d ↦ vecDot z (φ.toH1Function.grad x)) hx

theorem obsAffine_eq {V : Window d} {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) :
    obsAffine O V a = ⨆ (ξ : Vec d) (_ : vecNorm ξ = 1), O V (TwoLevel.solutionFun V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0) :=
  iSup_pos ha

/-- `S'°_V ≤ C_χ^p S'*_V`. -/
theorem IsWindowObservable.obsAffine_le_obsMaximal (hO : IsWindowObservable n h p O) (hp : 0 < p)
    {V : Window d} (hV : n + 2 ≤ V.scale) (σbar : ℤ → ℝ) (Cδ : ℝ) (a : CoeffField d) :
    obsAffine O V a ≤ ENNReal.ofReal (chiConstant d) ^ p * obsMaximal O σbar Cδ V a := by
  refine iSup_le fun ha ↦ iSup₂_le fun ξ hξ ↦ ?_
  obtain ⟨Φ, hfun, hadm, h⟩ := hO.exists_affine hV ha ξ
  have hsize := normalizedSize_solution_le σbar Cδ V ha ξ hfun
  rw [hξ, mul_one] at hsize
  exact h.trans_le (hO.le_obsMaximal hp hV hadm ENNReal.ofReal_ne_top hsize)

/-- **AZ Lemma 14.3 for `l.wt.affine`**: the affine decomposition of a solution on a window, for an
observable and a pair of finite normalized size. With `ξ = ∇ℓ(u, W_V)`, for every `t ≥ 0`,
`𝒞'_V(u)^{1/p} ≤ min{|ξ|,t} S'°_V^{1/p}`
`+ ((|ξ|-t)_+ (12^{-1/2} + χ_V) + E(u,W_V) + |ξ| χ_V + C_δ δ_l(W_V;g)) S'*_V^{1/p}`. -/
theorem IsWindowObservable.root_le_truncated_affine_add_maximal (hO : IsWindowObservable n h p O)
    (hp : 0 < p) {V : Window d} (hV : n + 2 ≤ V.scale) (σbar : ℤ → ℝ) (Cδ : ℝ) {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) {u : H1Function V.carrier} {g : Vec d → Vec d}
    (hu : IsAdmissiblePair V a u g)
    (hfin : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≠ ⊤) {c : ℝ} {ξ : Vec d}
    (hmin : IsAffineMinimizer V.carrier u.toFun c ξ) {t : ℝ} (ht : 0 ≤ t) :
    O V u.toFun ^ (1 / p) ≤ ENNReal.ofReal (min (vecNorm ξ) t) * obsAffine O V a ^ (1 / p) +
      (ENNReal.ofReal (max (vecNorm ξ - t) 0) *
            (ENNReal.ofReal (√12)⁻¹ + defectObservable V a) +
          ENNReal.ofReal (affineExcess V.carrier u.toFun) +
          ENNReal.ofReal (vecNorm ξ) * defectObservable V a +
          ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier g) *
        obsMaximal O σbar Cδ V a ^ (1 / p) := by
  have hip : 0 ≤ 1 / p := div_nonneg zero_le_one hp.le
  obtain ⟨eh, Φ, v, heh, hΦ, -, hv, hvadm, hsize⟩ :=
    exists_affine_splitting σbar Cδ ha hu hmin t
  have ha₁ : 0 ≤ min (vecNorm ξ) t := le_min (vecNorm_nonneg _) ht
  have hvfin : normalizedSize σbar Cδ V.scale V.carrier v.toFun g ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, (ENNReal.add_ne_top.1 hfin).2⟩
  have hsum : (fun x ↦ min (vecNorm ξ) t * Φ.toFun x + v.toFun x) = u.toFun := by
    funext x
    have hvx : v.toFun x = u.toFun x - min (vecNorm ξ) t * Φ.toFun x := by
      rw [hv, H1Function.sub_toFun]
      rfl
    rw [hvx]
    ring
  have hadd := hO.add_le hV (Φ.memL2.const_mul (min (vecNorm ξ) t)) v.memL2
  rw [hsum, hO.smul hV Φ.memL2 ha₁, ENNReal.mul_rpow_of_nonneg _ _ hip, obs_root hp] at hadd
  refine hadd.trans (add_le_add (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ hip)) ?_)
  · rw [obsAffine_eq ha, ← hO.congr_ae hV Φ.memL2 hΦ.symm]
    exact le_iSup₂_of_le eh heh le_rfl
  · have h1 := ENNReal.rpow_le_rpow (hO.le_obsMaximal hp hV hvadm hvfin le_rfl) hip
    rw [ENNReal.mul_rpow_of_nonneg _ _ hip, obs_root hp] at h1
    exact h1.trans (mul_le_mul' hsize le_rfl)

/-- The case `|ξ| ≤ Csl` of the affine decomposition, with a bound `B` of the remainder. -/
theorem IsWindowObservable.root_le_affine_add_maximal (hO : IsWindowObservable n h p O) (hp : 0 < p)
    {V : Window d} (hV : n + 2 ≤ V.scale) (σbar : ℤ → ℝ) (Cδ : ℝ) {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) {u : H1Function V.carrier} {g : Vec d → Vec d}
    (hu : IsAdmissiblePair V a u g) {c : ℝ} {ξ : Vec d}
    (hmin : IsAffineMinimizer V.carrier u.toFun c ξ) {Csl : ℝ} (hξ : vecNorm ξ ≤ Csl) {B : ℝ≥0∞}
    (hB : B ≠ ⊤)
    (hsize : ENNReal.ofReal (affineExcess V.carrier u.toFun) +
      ENNReal.ofReal (vecNorm ξ) * defectObservable V a +
      ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier g ≤ B) :
    O V u.toFun ^ (1 / p) ≤ ENNReal.ofReal Csl * obsAffine O V a ^ (1 / p) +
      B * obsMaximal O σbar Cδ V a ^ (1 / p) := by
  have hfin : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ne_top_of_le_ne_top hB (le_add_self.trans hsize)⟩
  have h := hO.root_le_truncated_affine_add_maximal hp hV σbar Cδ ha hu hfin hmin
    ((vecNorm_nonneg ξ).trans hξ)
  rw [min_eq_left hξ, max_eq_right (sub_nonpos.2 hξ), ENNReal.ofReal_zero, zero_mul, zero_add] at h
  exact h.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hξ) le_rfl)
    (mul_le_mul' hsize le_rfl))

/-- The bounds on the children give the bound on the window, by the tiling and Minkowski's
inequality. -/
theorem IsWindowObservable.root_le_child_averages (hO : IsWindowObservable n h p O) (hp : 1 ≤ p)
    {w : Window d} (hw : n + 2 ≤ w.scale - h) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict w.carrier)) (C : ℝ≥0∞) (A B U : (Fin d → ℤ) → ℝ≥0∞)
    (hchild : ∀ j ∈ cellIndex d 0 h,
      O (childWindow h w j) u ^ (1 / p) ≤ C * A j ^ (1 / p) + U j * B j ^ (1 / p)) :
    let s := (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    O w u ^ (1 / p) ≤ C * ((∑ j ∈ s, A j) / (s.card : ℝ≥0∞)) ^ (1 / p) +
      ((∑ j ∈ s, U j ^ p * B j) / (s.card : ℝ≥0∞)) ^ (1 / p) := by
  intro s
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hip : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  have hfin := finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)
  have hcancel (x : ℝ≥0∞) : (x ^ (1 / p)) ^ p = x := by
    rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  have hcard : s.card = (cellIndex d 0 h).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  rw [hO.tiling hw hu, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hcard]
  let f : Fin 2 → (Fin d → ℤ) → ℝ≥0∞ := ![fun j ↦ C * A j ^ (1 / p), fun j ↦ U j * B j ^ (1 / p)]
  have H := tree_rpow_average_sum_le s Finset.univ hp f
  simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hcancel] at H
  rw [← Finset.mul_sum, mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ hip, obs_root hp0] at H
  refine le_trans (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
    (Finset.sum_le_sum fun j hj ↦ ?_) _) hip) H
  have h1 := ENNReal.rpow_le_rpow (hchild j (hfin.mem_toFinset.1 hj)) hp0.le
  rwa [hcancel] at h1

end AnomalousScaling.Weighted
