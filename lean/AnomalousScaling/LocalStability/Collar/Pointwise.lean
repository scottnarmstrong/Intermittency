module

public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.LocalStability.Collar.Chain
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Collar.Whitney
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.OscillationNestedTransport
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The collar bounds on one realization

Steps 2 and 3 of the proof of AZ Lemma `l.loc.collar`
(`sections/12-local-stability.tex:431-452`): for one realization and one slope, the bounds of
Theorem `t.two.level`(a) and of the rare events give the oscillations of `w` and `u` on the cubes
`81Q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem collar_osc_congr {V : Set (Vec d)} (l : ℤ) {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict V] g) : cubeOscillation V l f = cubeOscillation V l g := by
  have ha : volumeAverage V f = volumeAverage V g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  have hi : (∫ x in V, (f x - volumeAverage V g) ^ 2) =
      ∫ x in V, (g x - volumeAverage V g) ^ 2 :=
    integral_congr_ae (h.mono fun x hx ↦ congrArg (fun w : ℝ ↦ (w - volumeAverage V g) ^ 2) hx)
  unfold cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On
  rw [ha]
  exact congrArg (fun r : ℝ ↦ (3 : ℝ) ^ (-l) * Real.sqrt ((volume V).toReal⁻¹ * r)) hi

private theorem collar_memLp_vecDot (x ξ : Vec d) (l : ℤ) :
    MemLp (fun y ↦ vecDot ξ y) 2 (volume.restrict (cube x l)) := by
  have hb := (compare_cube_domain x l).1.isBoundedDomain.isBounded
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x l).2.2.1
  have hc : Continuous fun y : Vec d ↦ vecDot ξ y := by
    unfold vecDot
    fun_prop
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_restrict_of_forall_mem
    (compare_cube_domain x l).1.isOpen.measurableSet fun y hy ↦ hC y (subset_closure hy))

/-- `M(x + □_l; ℓ_ξ) ≤ |ξ|`. -/
private theorem collar_osc_linear_le (x ξ : Vec d) (l : ℤ) :
    cubeOscillation (cube x l) l (fun y ↦ vecDot ξ y) ≤ vecNorm ξ := by
  have hzero : Algsuperdiff.Section4.Support.affineDistOn (cube x l)
      (fun y ↦ vecDot ξ y) 0 ξ = 0 := by
    simp [Algsuperdiff.Section4.Support.affineDistOn, Algsuperdiff.Section4.Support.affineEval,
      Algsuperdiff.Section4.Support.normalizedL2On, volumeAverage]
  have hraw : Algsuperdiff.Section4.Support.affineExcessRaw (cube x l)
      (fun y ↦ vecDot ξ y) = 0 :=
    le_antisymm ((Algsuperdiff.Section4.Support.affineExcessRaw_le_affineDistOn _ _ 0 ξ).trans
      hzero.le) (Algsuperdiff.Section4.Support.affineExcessRaw_nonneg _ _)
  have hmin : Algsuperdiff.Section4.Support.IsAffineMinimizer (cube x l)
      (fun y ↦ vecDot ξ y) 0 ξ := hzero.trans hraw.symm
  have h := (two_pyth (isBox_cube x l) (collar_memLp_vecDot x ξ l) hmin).2
  rw [Algsuperdiff.Section4.Support.affineExcessScaled, hraw, mul_zero] at h
  have hn : 0 ≤ vecNormSq ξ :=
    (sq_nonneg _).trans_eq (Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq ξ)
  refine (sq_le_sq₀ (mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _))
    (Homogenization.Book.Ch02.vecNorm_nonneg ξ)).1 (h.trans ?_)
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
  linarith only [hn]

private theorem collar_forcing_memL2 {x : Vec d} {l : ℤ} (ω : ℤ → ShellField d) (j k : ℤ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) (c : ℝ) :
    MemVectorL2 (cube x l) (fun y ↦ (f y - c) • bandForcing ω j k y) := by
  have hb := (compare_cube_domain x l).1.isBoundedDomain.isBounded
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x l).2.2.1
  have hc := continuous_bandForcing ω j k
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hband : MemLp (bandForcing ω j k) ⊤ (volume.restrict (cube x l)) :=
    MemLp.of_bound hc.aestronglyMeasurable C (ae_restrict_of_forall_mem
      (compare_cube_domain x l).1.isOpen.measurableSet fun y hy ↦ hC y (subset_closure hy))
  exact (hf.sub (memLp_const c)).smul (r := 2) hband

/-- Steps 2 and 3 of AZ Lemma `l.loc.collar`: `Y`, `Dv` and `H` are the values of `Y₁`, `𝔇` and
`h Y_osc`, and `Υ_l` that of the rare event of the error of scale `l`. -/
theorem exists_collar_pointwise_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) {ε₀ δcnt CXr : ℝ} (hCXr : 1 ≤ CXr)
    (hreg : Prelim.IsRegularityTriple d cstar ε₀ δcnt CXr) :
    ∃ γ₀ h₀ Kw ca Kc : ℝ, 0 < γ₀ ∧ 1 ≤ Kw ∧ 0 < ca ∧ 1 ≤ Kc ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ h : ℕ, h₀ ≤ h →
    ∀ T : Finset ℤ, IsMarkedScales h T → ∀ CX : ℝ, CXr ≤ CX → ∀ Cδ : ℝ, 1 ≤ Cδ →
    ∀ {n L' L m : ℤ} (hord : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      farOffset d + 3 ≤ L - L' →
    ∀ V : Window d, (V.rot : Mat d) = 1 → V.centre = latticePt n i.1.2 → V.scale = L' →
    ∀ (ω : ℤ → ShellField d) (ξ : Vec d) (Y Dv H : ℝ≥0∞) (Υ : ℤ → ℝ≥0∞) (t : ℝ),
      t * ((L - farScale d L' : ℤ) : ℝ) ≤ ca →
      normalizedSize (sigmaBar M) Cδ L (cube (latticePt n i.1.1) L) (twoW M hord i ω ξ)
          (twoG M n L m i.1.1 ω ξ) ≤ Y * ENNReal.ofReal (vecNorm ξ) →
      (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ cube (latticePt n i.1.1) L →
        sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
          Dv * ENNReal.ofReal (vecNorm ξ) *
            ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - l : ℤ) : ℝ))))) →
      ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) (farScale d L')) (farScale d L')
          fun x ↦ twoU M n m ω ξ x - vecDot ξ x) ≤ H * ENNReal.ofReal (vecNorm ξ) →
      (∀ l ∈ Finset.Icc (farScale d L') (L - 1),
        t < cubeError M (1 / 32) (latticePt n i.1.2) l L ω →
          ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((L - farScale d L' : ℤ) : ℝ))) * Y ≤
            Υ l) →
    ∀ Q ∈ whitneyCubes (cube (latticePt n i.1.2) L') L',
      let U := cube (cubeCenter Q) (Q.scale + 4)
      let growth := ENNReal.ofReal ((3 : ℝ) ^ (((L' - Q.scale : ℤ) : ℝ) / 16))
      let Xc := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L ω
      ENNReal.ofReal (cubeOscillation U (Q.scale + 4) (twoW M hord i ω ξ)) ≤
          ENNReal.ofReal (Kw * Real.exp CX * (Kc + Cδ)) *
              (Xc * (Y + Dv + ∑ l ∈ Finset.Icc (farScale d L') (L - 1), Υ l)) *
            ENNReal.ofReal (vecNorm ξ) * growth ∧
        ENNReal.ofReal (cubeOscillation U (Q.scale + 4) (twoU M n m ω ξ)) ≤
          ENNReal.ofReal (Kw * Real.exp CX * Cδ) * (Xc * (1 + H + Dv)) *
            ENNReal.ofReal (vecNorm ξ) * growth ∧
        sizeDelta (sigmaBar M) (Q.scale + 4) U (twoG M n L m i.1.1 ω ξ) ≤
          Dv * ENNReal.ofReal (vecNorm ξ) *
            ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - M.gamma) * ((L - (Q.scale + 4) : ℤ) : ℝ)))) := by
  obtain ⟨γw, hγw, h₀, Kw, hKw, HW⟩ := exists_collar_whitney_le d hd hCXr hreg
  obtain ⟨ca, Kc, γc, hca, -, hKc, hγc, HC⟩ := exists_collar_chain_le d hd hcstar
  refine ⟨min γw γc, h₀, Kw, ca, Kc, lt_min hγw.1 hγc, hKw, hca, hKc, ?_⟩
  intro γ M hM hγ h hh T hT CX hCX Cδ hCδ n L' L m hord i hLL V hrot hcentre hscale ω ξ Y Dv H Υ t
    htca hwsize hsize huosc hrare Q hQ U growth Xc
  have hγM : M.gamma = γ := hM.1
  have hγ256 : M.gamma ≤ 1 / 4 := hγM ▸ hγ.trans ((min_le_left _ _).trans hγw.2)
  have hoff0 : 0 ≤ farOffset d := by
    have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (one_le_two.trans hd))
    have : (0 : ℤ) ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ :=
      Int.ceil_nonneg (Real.logb_nonneg (by norm_num) hsd)
    unfold farOffset
    omega
  set l₀ := farScale d L' with hl₀
  have hl₀' : l₀ = L' + farOffset d := rfl
  set z := latticePt n i.1.1 with hzdef
  set z' := latticePt n i.1.2 with hz'def
  have hWm : cube z L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (AnomalousScaling.subcube_subset_cube (x := 0) le_rfl hord.2.2 (by simpa using i.2.1)).2.1
  have hz'z : z' ∈ cube z (L - 2) := by
    have hdiff : z' - z = latticePt n (i.1.2 - i.1.1) := by
      funext k
      simp [hzdef, hz'def, latticePt, mul_sub]
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, hdiff]
    exact i.2.2.2
  have hUW : cube z' l₀ ⊆ cube z L :=
    (compare_cube_mono z' (show l₀ ≤ L - 1 by omega)).trans (loc_far_top_subset_child hz'z)
  set I := Finset.Icc l₀ (L - 1) with hI
  set S := Y + Dv + ∑ l ∈ I, Υ l with hS
  set nξ := ENNReal.ofReal (vecNorm ξ) with hnξ
  set g := twoG M n L m i.1.1 ω ξ with hg
  obtain ⟨Fu, Fw, hFu, hFw, -, -, huEq, hwEq⟩ := pairings_exists_two_level_rep M hord i hWm ω ξ
    (compare_cube_domain z L).1 le_rfl
  have huL : MemLp (twoU M n m ω ξ) 2 (volume.restrict (cube z L)) := Fu.memL2.ae_eq hFu
  have hgL : MemVectorL2 (cube z L) g := collar_forcing_memL2 ω m L huL _
  have hwW : ENNReal.ofReal (cubeOscillation (cube z L) L Fw.toFun) ≤ Y * nξ := by
    rw [collar_osc_congr L hFw]
    exact le_trans le_self_add hwsize
  -- Step 2
  have hchain := HC γ M hM (hγ.trans (min_le_right _ _)) z z' L' L hLL hz'z ω g hgL Fw hwEq
    (Dv * nξ) (by rw [← hγM]; exact hsize) t htca
  have hterm : ∀ l ∈ I, (if t < cubeError M (1 / 32) z' l L ω then
      ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((L - l₀ : ℤ) : ℝ))) *
        ENNReal.ofReal (cubeOscillation (cube z L) L Fw.toFun) else 0) ≤ nξ * Υ l :=
    fun l hl ↦ by
      split
      · next hlt =>
        refine (mul_le_mul' le_rfl hwW).trans ?_
        rw [← mul_assoc, mul_comm _ nξ]
        exact mul_le_mul' le_rfl (hrare l hl hlt)
      · exact zero_le
  have hwU : ENNReal.ofReal (cubeOscillation (cube z' l₀) l₀ Fw.toFun) ≤
      ENNReal.ofReal Kc * (nξ * S) := by
    refine hchain.trans ?_
    have h1K : 1 ≤ ENNReal.ofReal Kc := ENNReal.one_le_ofReal.2 hKc
    have h3 : ENNReal.ofReal (cubeOscillation (cube z L) L Fw.toFun) + Dv * nξ ≤
        nξ * (Y + Dv) := by
      rw [mul_add, mul_comm nξ, mul_comm nξ]
      exact add_le_add hwW le_rfl
    have h4 : ∑ l ∈ I, (if t < cubeError M (1 / 32) z' l L ω then
        ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((L - l₀ : ℤ) : ℝ))) *
          ENNReal.ofReal (cubeOscillation (cube z L) L Fw.toFun) else 0) ≤
        ENNReal.ofReal Kc * (nξ * ∑ l ∈ I, Υ l) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact le_mul_of_one_le_left' h1K
    refine (add_le_add (mul_le_mul' le_rfl h3) h4).trans_eq ?_
    rw [← mul_add, ← mul_add]
  have huU : ENNReal.ofReal (cubeOscillation (cube z' l₀) l₀ Fu.toFun) ≤ nξ * (1 + H) := by
    rw [collar_osc_congr l₀ (ae_restrict_of_ae_restrict_of_subset hUW hFu)]
    have huS : MemLp (twoU M n m ω ξ) 2 (volume.restrict (cube z' l₀)) :=
      huL.mono_measure (Measure.restrict_mono hUW le_rfl)
    have h3 := FirstOrder.osa_cubeOscillation_sub_le z' l₀
      (f := fun x ↦ twoU M n m ω ξ x - vecDot ξ x) (g := fun x ↦ vecDot (-ξ) x)
      (huS.sub (collar_memLp_vecDot z' ξ l₀)) (collar_memLp_vecDot z' (-ξ) l₀)
    have hfun : (fun x ↦ twoU M n m ω ξ x - vecDot ξ x - vecDot (-ξ) x) = twoU M n m ω ξ := by
      funext x
      have h4 : vecDot (-ξ) x = -vecDot ξ x := by
        simp [vecDot, Finset.sum_neg_distrib]
      rw [h4]
      ring
    rw [hfun] at h3
    have hneg : vecNorm (-ξ) = vecNorm ξ := by
      unfold vecNorm
      rw [WithLp.toLp_neg, norm_neg]
    have h5 := h3.trans (add_le_add le_rfl ((collar_osc_linear_le z' (-ξ) l₀).trans_eq hneg))
    refine (ENNReal.ofReal_le_ofReal h5).trans (ENNReal.ofReal_add_le.trans ?_)
    refine (add_le_add huosc le_rfl).trans_eq ?_
    rw [mul_add, mul_one, add_comm, mul_comm nξ]
  -- Step 3
  have hopen : IsOpen (cube z' l₀) := (compare_cube_domain z' l₀).1.isOpen
  have hgU : MemVectorL2 (cube z' l₀) g :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.memVectorL2_mono hUW hgL
  have hΔ : ∀ x : Vec d, cube x (L' + 1) ⊆ cube z' l₀ →
      sizeDelta (sigmaBar M) (L' + 1) (cube x (L' + 1)) g ≤ Dv * nξ := fun x hx ↦ by
    refine (hsize x (L' + 1) (by omega) (hx.trans hUW)).trans (mul_le_of_le_one_right' ?_)
    refine ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
    have h3 : (0 : ℝ) ≤ ((L - (L' + 1) : ℤ) : ℝ) := by
      exact_mod_cast (show 0 ≤ L - (L' + 1) by omega)
    exact neg_nonpos.2 (mul_nonneg (by linarith only [hγ256]) h3)
  have hQs := whitney_scale_le hQ
  have hQU : cube (cubeCenter Q) (Q.scale + 4) ⊆ cube z' l₀ := collar_whitney_subset_far hd hQ
  have hstep3 : ∀ F : H1Function (cube z L), IsDivFormWeakSolutionOn (coeffField M.nu L ω)
      (cube z L) F g → ∀ f : Vec d → ℝ, F.toFun =ᵐ[volume.restrict (cube z L)] f →
      ∀ B : ℝ≥0∞, ENNReal.ofReal (cubeOscillation (cube z' l₀) l₀ F.toFun) +
        ENNReal.ofReal Cδ * (Dv * nξ) ≤ B →
      ENNReal.ofReal (cubeOscillation U (Q.scale + 4) f) ≤
        ENNReal.ofReal (Kw * Real.exp CX) * Xc * B * growth := fun F hF f hFf B hFB ↦ by
    have h3 := HW γ M hM (hγ.trans (min_le_left _ _)) h hh T hT CX hCX z' L' L hord.2.1 V hrot
      hcentre hscale ω g hgU (F.restrict hopen hUW)
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hopen hUW hF)
      Cδ hCδ (Dv * nξ) hΔ Q hQ
    rw [← collar_osc_congr (Q.scale + 4) (ae_restrict_of_ae_restrict_of_subset
      (hQU.trans hUW) hFf)]
    exact h3.trans (mul_le_mul' (mul_le_mul' le_rfl hFB) le_rfl)
  have hDS : Dv ≤ S := le_trans le_add_self le_self_add
  have hCδ1 : 1 ≤ ENNReal.ofReal Cδ := ENNReal.one_le_ofReal.2 hCδ
  have hKw0 : 0 ≤ Kw * Real.exp CX := mul_nonneg (zero_le_one.trans hKw) (Real.exp_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have hB : ENNReal.ofReal (cubeOscillation (cube z' l₀) l₀ Fw.toFun) +
        ENNReal.ofReal Cδ * (Dv * nξ) ≤ ENNReal.ofReal (Kc + Cδ) * (nξ * S) := by
      rw [ENNReal.ofReal_add (zero_le_one.trans hKc) (zero_le_one.trans hCδ), add_mul]
      refine add_le_add hwU (mul_le_mul' le_rfl ?_)
      rw [mul_comm nξ]
      exact mul_le_mul' hDS le_rfl
    refine (hstep3 Fw hwEq _ hFw _ hB).trans_eq ?_
    rw [ENNReal.ofReal_mul hKw0]
    ring
  · have hB : ENNReal.ofReal (cubeOscillation (cube z' l₀) l₀ Fu.toFun) +
        ENNReal.ofReal Cδ * (Dv * nξ) ≤ ENNReal.ofReal Cδ * (nξ * (1 + H + Dv)) := by
      have h3 : nξ * (1 + H) ≤ ENNReal.ofReal Cδ * (nξ * (1 + H)) := le_mul_of_one_le_left' hCδ1
      refine (add_le_add (huU.trans h3) le_rfl).trans_eq ?_
      ring
    refine (hstep3 Fu huEq _ hFu _ hB).trans_eq ?_
    rw [ENNReal.ofReal_mul hKw0]
    ring
  · exact hsize _ _ (by omega) (hQU.trans hUW)

end AnomalousScaling.LocalStability
