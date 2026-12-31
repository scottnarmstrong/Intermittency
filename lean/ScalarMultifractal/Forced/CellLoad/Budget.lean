module

public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.TwoLevel.Defs.Pythagoras
public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Basic.Homogeneity
import QuenchedIntermittency.Lower.Main.AffineGap
import QuenchedIntermittency.Lower.Main.CellComparison
import ScalarMultifractal.Forced.CellLoad.Forcing
import ScalarMultifractal.Increments.Cells

/-! # The comparison budget of a retained cell, with a load (Lemma 13.5(a))

Source: `sections/14-forced.tex:156`, the paragraph "The comparison on a cell". Let `u` solve
`-∇·a_m∇u = ∇·F` on the window `W = x_Q + □_{l+2}` of a good cell, let `ζ` be the slope of its
closest affine function and `v` the solution for `a_{l+2}` with the affine datum `ζ` and no load. On
each far window, `u - v` solves the equation of `a_{l+2}` with the forcing
`F + (u - (u)_V) ∇·(k_m - k_{l+2})`. If the excess is at most `e |ζ|` and the load at most `ε₂ |ζ|`,
its normalized size is at most `(3^{5(1+d/2)} (e + C'ε₂) + C_δ (C_f γ^{1/4} (1 + e) + C'ε₂)) |ζ|`,
and *Quenched intermittency*'s comparison `qilowC_cell_moment` gives the moment of the cells. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
  (isDivFormWeakSolutionOn_restrict normalizedL2On_sub_average_le_sub_const)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The oscillation around the closest affine function is at most the excess. -/
private theorem osc_sub_affine_le [NeZero d] {x : Vec d} {r : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x r))) {c : ℝ} {ζ : Vec d}
    (h : IsAffineMinimizer (cube x r) f c ζ) :
    MemLp (fun y ↦ f y - vecDot ζ y) 2 (volume.restrict (cube x r)) ∧
      cubeOscillation (cube x r) r (fun y ↦ f y - vecDot ζ y) ≤
        affineExcessScaled r (cube x r) f := by
  have hdom := cube_isDomain x r
  have hfin : volume (cube x r) ≠ ⊤ := hdom.2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (cube x r)) := isFiniteMeasure_restrict.2 hfin
  have hcont : Continuous fun y : Vec d ↦ vecDot ζ y := by unfold vecDot; fun_prop
  have hℓ : MemLp (fun y ↦ vecDot ζ y) 2 (volume.restrict (cube x r)) := by
    obtain ⟨K, hK⟩ := hdom.2.1.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable K
      (ae_restrict_of_forall_mem hdom.1.measurableSet fun y hy ↦ hK y (subset_closure hy))
  have hm := hf.sub hℓ
  refine ⟨hm, ?_⟩
  have h1 := normalizedL2On_sub_average_le_sub_const (hdom.1.measure_pos volume hdom.2.2) hfin
    (hm.integrable one_le_two) hm.integrable_sq c
  rw [affineExcessScaled, ← h, affineDistOn, cubeOscillation]
  refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (zpow_nonneg three_pos.le _)
  refine congrArg (normalizedL2On (cube x r)) (funext fun y ↦ ?_)
  simp only [affineEval, Pi.sub_apply]
  ring

/-- The oscillation of a function with slope `ζ` and excess at most `e |ζ|` is at most
`(1 + e) |ζ|`. -/
private theorem osc_le_of_excess {x : Vec d} {r : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x r))) {c e : ℝ} {ζ : Vec d}
    (h : IsAffineMinimizer (cube x r) f c ζ)
    (he : 0 ≤ e) (hex : affineExcessScaled r (cube x r) f ≤ e * vecNorm ζ) :
    cubeOscillation (cube x r) r f ≤ (1 + e) * vecNorm ζ := by
  have hζ := vecNorm_nonneg ζ
  have hE : 0 ≤ affineExcessScaled r (cube x r) f :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hp := (two_pyth (isBox_cube x r) hf h).2
  rw [← vecNorm_sq_eq_vecNormSq] at hp
  refine le_of_sq_le_sq (hp.trans ?_) (by positivity)
  have h1 := pow_le_pow_left₀ hE hex 2
  have h2 : 0 ≤ e * vecNorm ζ ^ 2 := by positivity
  linarith only [h1, h2, sq_nonneg (vecNorm ζ),
    show ((1 + e) * vecNorm ζ) ^ 2 = vecNorm ζ ^ 2 + 2 * (e * vecNorm ζ ^ 2) +
      (e * vecNorm ζ) ^ 2 by ring]

/-- **The affine reference solution.** If the error of the window at its own scale is at most `ε₂`
and the excess of `u` is at most `e |ζ|`, the solution `v` for `a_r` with the affine datum `ζ` and
no load satisfies `M(x + □_r; u - v) ≤ (e + C' ε₂) |ζ|`. -/
private theorem exists_reference (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (r : ℤ) {ε₂ e : ℝ},
      0 ≤ ε₂ → ε₂ ≤ 1 → pathError M.nu (sigmaBar M) ∅ 1 ω x r r ≤ ε₂ →
      ∀ {f : Vec d → ℝ}, MemLp f 2 (volume.restrict (cube x r)) →
      ∀ {c : ℝ} {ζ : Vec d}, IsAffineMinimizer (cube x r) f c ζ →
      affineExcessScaled r (cube x r) f ≤ e * vecNorm ζ →
      ∃ v : H1Function (cube x r),
        v.grad =ᵐ[volume.restrict (cube x r)] solutionGrad (cube x r) (cube_isDomain x r)
          (coeffField M.nu r ω)
          (coeffField_isUniformlyElliptic M.nu_pos r ω (cube_isDomain x r).2.1) ζ 0 ∧
        IsDivFormWeakSolutionOn (coeffField M.nu r ω) (cube x r) v 0 ∧
        cubeOscillation (cube x r) r (fun y ↦ f y - v.toFun y) ≤ (e + C' * ε₂) * vecNorm ζ := by
  obtain ⟨C, hC, Hgap⟩ := qilowC_affine_gap d hd
  refine ⟨C + 1, by linarith only [hC], fun M ω x r ε₂ e hε₂ hε₂1 herr f hf c ζ hmin hex ↦ ?_⟩
  obtain ⟨v, ⟨ψ, hψ⟩, -, hgrad, hv⟩ := exists_h1_of_isWeakSolution (compare_cube_domain x r).1
    ((eq_solution_iff (cube x r) (cube_isDomain x r) (coeffField M.nu r ω)
      (coeffField_isUniformlyElliptic M.nu_pos r ω (cube_isDomain x r).2.1) ζ 0 _).1 rfl)
  have hv0 : IsDivFormWeakSolutionOn (coeffField M.nu r ω) (cube x r) v 0 := fun φ ↦ by
    rw [hv φ]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x r))] with y hy
    rw [hy]
  obtain ⟨hvm, hvo⟩ := Hgap M ω x r hε₂1 herr ζ v hv0
    ⟨ψ, .of_forall fun y ↦ by simp only [hψ, add_sub_cancel_left]⟩
  obtain ⟨hfm, hfo⟩ := osc_sub_affine_le hf hmin
  refine ⟨v, hgrad, hv0, ?_⟩
  have h := FirstOrder.osa_cubeOscillation_sub_le x r hfm hvm
  simp only [sub_sub_sub_cancel_right] at h
  have h2 : 0 ≤ ε₂ * vecNorm ζ := mul_nonneg hε₂ (vecNorm_nonneg ζ)
  linarith only [h, hfo, hex, hvo, h2]

/-- **The equation of the difference.** On a convex subdomain, the difference of a solution for
`a_m` with the load `F` and one for `a_k` without load solves the equation of `a_k` with the load
`F + (u - c) ∇·(k_m - k_k)`. -/
private theorem difference_equation {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) {U V : Set (Vec d)}
    (hV : IsOpenBoundedConvexDomain V) (hVU : V ⊆ U) (m k : ℤ) {u v : H1Function U}
    {F : Vec d → Vec d}
    (hF : MemVectorL2 U F) (hu : IsDivFormWeakSolutionOn (coeffField ν m ω) U u F)
    (hv : IsDivFormWeakSolutionOn (coeffField ν k ω) U v 0) (c : ℝ) :
    let g := F + fun p ↦ (u.toFun p - c) • bandForcing ω m k p
    MemVectorL2 V g ∧ IsDivFormWeakSolutionOn (coeffField ν k ω) V
      (u.restrict hV.isOpen hVU - v.restrict hV.isOpen hVU) g := by
  intro g
  have hFV : MemVectorL2 V F := hF.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hg : MemVectorL2 V g :=
    hFV.add (band_forcing_memL2 hV ω m k (u.restrict hV.isOpen hVU).memL2 c)
  have h := weak_sub (coeffField_isUniformlyElliptic hν k ω hV.isBoundedDomain.isBounded)
    hg MemLp.zero
    (weak_change_cutoff hV hν ω m k hFV (isDivFormWeakSolutionOn_restrict hV.isOpen hVU hu) .rfl c)
    (isDivFormWeakSolutionOn_restrict hV.isOpen hVU hv)
  exact ⟨hg, by rwa [sub_zero] at h⟩

/-- **The moment of a retained cell with a load.** Let `Q` be a good cell, `u` a solution on its
window `x_Q + □_{l+2}` with a load of size at most `Φ`, and `ζ` its slope. If the excess is at most
`e |ζ|`, `Φ ≤ ε₂ |ζ|` and the budget holds, the average of `|(∇u)_{Q'}|^p` over the cells of `Q` is
at least `4/5 (c_win |ζ| / 2)^p 𝒮_p(l+2; n)`. -/
theorem loadedCell_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ Γ H Cf C' : ℝ, 0 < Γ ∧ 8 ≤ H ∧ 0 < Cf ∧ 0 < C' ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) (e' : Vec d) {p : ℝ}, 2 ≤ p →
    ∀ {m l n : ℤ} {b : ℕ} (zQ : Fin d → ℤ) {cw Cδ K2 ε₂ e : ℝ},
      ∀ (hn : n + 5 ≤ l), 0 < cw → 0 < K2 → 0 ≤ Cδ → 0 ≤ ε₂ → ε₂ ≤ 1 → 0 ≤ e →
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (e + C' * ε₂) +
        Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + e) + C' * ε₂) ≤ cw / (4 * Real.sqrt d * K2) →
      LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l (by omega) zQ →
      let W := cube (latticePt l zQ) (l + 2)
      ∀ (u : H1Function W) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 W F →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) W u F →
      (∀ r ∈ Finset.Icc (l - 3) (l - 1), ∀ y, cube y r ⊆ W →
        sizeDelta (sigmaBar M) r (cube y r) F ≤ ENNReal.ofReal Φ) →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer W u.toFun c ζ →
      affineExcessScaled (l + 2) W u.toFun ≤ e * vecNorm ζ → Φ ≤ ε₂ * vecNorm ζ →
      ENNReal.ofReal (4 / 5 * (cw * vecNorm ζ / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
          vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) := by
  obtain ⟨Γ, H, Cb, hΓ, hH, hCb, Hband⟩ := loadedCell_band_forcing d hc htriple hCX
  obtain ⟨C', hC', Href⟩ := exists_reference d hd
  refine ⟨Γ, H, 2 * Cb, C', hΓ, hH, by positivity, by positivity, ?_⟩
  intro γ M hM hγ h hh ω e' p hp m l n b zQ cw Cδ K2 ε₂ e hn hcw hK2 hCδ hε₂ hε₂1 he hbudget
    hgood W u F Φ
    hΦ hF hu hload c ζ hmin hex hΦζ
  obtain ⟨htop, hskew, uJ, -, hB1, hB2, hB3⟩ := hgood
  have hζ := vecNorm_nonneg ζ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨v, hvgrad, hv, hosc⟩ := Href M ω (latticePt l zQ) (l + 2) hε₂ hε₂1
    (htop _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) _ le_rfl) u.memL2 hmin hex
  have hMW := osc_le_of_excess u.memL2 hmin he hex
  refine qilowC_cell_moment hd M ω e' ζ hp hn zQ uJ hcw hK2 hB1 hB2 u v hvgrad fun j hj ↦ ?_
  set x := latticePt (l - 5) j with hx
  have hsub {r : ℤ} (hr : r ≤ l - 1) : cube x r ⊆ W := (chainA_cube_subset x (by omega)).trans
    (Increments.cube_subset_of_mem_cell le_rfl hj.1).2
  have hK : (lowWindow l j).carrier = cube x (l - 3) := compare_rotCube_one _ _
  have hKdom : IsOpenBoundedConvexDomain (lowWindow l j).carrier :=
    hK ▸ (compare_cube_domain x (l - 3)).1
  have hKW : (lowWindow l j).carrier ⊆ W := hK ▸ hsub (by omega)
  obtain ⟨hg, heq⟩ := difference_equation M.nu_pos ω hKdom hKW m (l + 2) hF hu hv
    (volumeAverage (cube x (l - 2)) u.toFun)
  refine ⟨_, _, ⟨hg, heq⟩, .of_forall fun y ↦ rfl, ?_⟩
  -- the size of the load of the difference
  have hsize := (sizeDelta_add_le (sigmaBar M) (l - 3) (cube x (l - 3)) F
    (fun p ↦ (u.toFun p - volumeAverage (cube x (l - 2)) u.toFun) •
      bandForcing ω m (l + 2) p)).trans
    (add_le_add (hload _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) x (hsub (by omega)))
      (Hband M hM hγ hh ω hj hskew hB3 u F Φ hΦ hF hu
        (hload _ (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) x (hsub le_rfl))))
  have hO : 0 ≤ cubeOscillation W (l + 2) u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  rw [← ENNReal.ofReal_add hΦ (by positivity)] at hsize
  -- the oscillation of the difference
  have hoscK := (LocalStability.collar_cubeOscillation_le (hsub (r := l - 3) (by omega))
    (u.memL2.sub v.memL2)).trans (mul_le_mul_of_nonneg_left hosc (by positivity))
  rw [show ((l + 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ) = 5 by push_cast; ring] at hoscK
  have hsum : Φ + Cb * γ ^ (1 / 4 : ℝ) * (cubeOscillation W (l + 2) u.toFun + Φ) ≤
      (2 * Cb * γ ^ (1 / 4 : ℝ) * (1 + e) + C' * ε₂) * vecNorm ζ := by
    have h1 : Φ ≤ (1 + e) * vecNorm ζ :=
      hΦζ.trans (mul_le_mul_of_nonneg_right (hε₂1.trans (le_add_of_nonneg_right he)) hζ)
    have h2 : Φ ≤ C' * ε₂ * vecNorm ζ :=
      hΦζ.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε₂ hC') hζ)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hMW h1)
      (show 0 ≤ Cb * γ ^ (1 / 4 : ℝ) by positivity)
    linarith only [h2, h3]
  rw [← hK] at hoscK hsize
  rw [normalizedSize, H1Function.sub_toFun]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hoscK) (mul_le_mul' le_rfl
    (hsize.trans (ENNReal.ofReal_le_ofReal hsum)))).trans ?_
  have hP : 0 ≤ Φ + Cb * γ ^ (1 / 4 : ℝ) * (cubeOscillation W (l + 2) u.toFun + Φ) := by positivity
  rw [← ENNReal.ofReal_mul hCδ,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hCδ (hP.trans hsum))]
  refine ENNReal.ofReal_le_ofReal
    (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hbudget hζ).trans_eq ?_)) <;>
    ring

end ScalarMultifractal.Forced
