module

public import QuenchedIntermittency.Window.Lower.Main.SmallForcing
public import QuenchedIntermittency.Window.Lower.Main.Gradient
public import QuenchedIntermittency.Window.Lower.Net.Points
import QuenchedIntermittency.Window.Lower.Main.Oscillation
import QuenchedIntermittency.Window.Lower.Main.Average
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.RegAB.Triple
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Frozen.eq_cubeMatrix_iff

/-! # The cell average on one comparison window

The first Minkowski inequality of `sections/04-window.tex:79–81`, for the
concrete cell matrices on the full and local windows. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open AnomalousScaling.TwoLevel IntermittentField
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace QuenchedIntermittency.Window

variable {d : ℕ} [NeZero d]

theorem qiwinlowB_affine_readout (M : ABKModel d) (ω : ℤ → ShellField d)
    (x : Vec d) (s : ℤ) (e : Vec d) :
    ∃ u : H1Function (cube x s),
      IsDivFormWeakSolutionOn (coeffField M.nu s ω) (cube x s) u 0 ∧
      (∃ w : H10Function (cube x s), w.toH1Function.toFun =ᵐ[volume.restrict (cube x s)]
        fun y ↦ u.toFun y - vecDot e y) ∧
      ∀ Q : Set (Vec d), Q ⊆ cube x s → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix M.nu_pos s x Q ω) e = volumeAverageVec Q u.grad := by
  let hU := (isBox_cube x s).isDomain
  let ha := coeffField_isUniformlyElliptic M.nu_pos s ω (cube_isDomain x s).2.1
  obtain ⟨u, ⟨w, hw⟩, -, hg, hu⟩ :=
    exists_h1_of_isWeakSolution hU ((eq_solution_iff _ (cube_isDomain x s) _ ha e 0 _).1 rfl)
  refine ⟨u, ?_, ⟨w, .of_forall fun y ↦ ?_⟩, fun Q hQU hQ ↦ ?_⟩
  · intro φ
    refine (hu φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x s))] with y hy
    rw [hy, Pi.zero_apply]
  · rw [hw]
    exact (add_sub_cancel_left _ _).symm
  · rw [(eq_cubeMatrix_iff M.nu_pos s x Q hQ hQU ω _).1 rfl e, AnomalousScaling.cubeAverage]
    ext i
    unfold volumeAverageVec volumeAverage
    exact congrArg (_ * ·) (integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset hQU hg.symm).mono fun y hy ↦ congrFun hy i))

omit [NeZero d] in
theorem qiwinlowB_cell_minkowski {x y : Vec d} {s k : ℤ} {Q : Set (Vec d)}
    (hQV : Q ⊆ cube y k) (hVU : cube y k ⊆ cube x s)
    (u : H1Function (cube x s)) (v : H1Function (cube y k)) :
    vecNorm (volumeAverageVec Q v.grad) ≤ vecNorm (volumeAverageVec Q u.grad) +
      vecNorm (volumeAverageVec Q (u.restrict (cube_isDomain y k).1 hVU - v).grad) := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top
      (cube_isDomain y k).2.1.measure_lt_top.ne (measure_mono hQV))
  have havg : volumeAverageVec Q (u.restrict (cube_isDomain y k).1 hVU - v).grad =
      volumeAverageVec Q u.grad - volumeAverageVec Q v.grad := by
    ext i
    have hu := ((u.grad_memL2 i).mono_measure (Measure.restrict_mono (hQV.trans hVU) le_rfl)).integrable one_le_two
    have hv := ((v.grad_memL2 i).mono_measure (Measure.restrict_mono hQV le_rfl)).integrable one_le_two
    rw [H1Function.sub_grad]
    simp only [volumeAverageVec, Pi.sub_apply]
    change volumeAverage Q (fun z ↦ u.grad z i - v.grad z i) =
      volumeAverage Q (fun z ↦ u.grad z i) - volumeAverage Q (fun z ↦ v.grad z i)
    simp only [volumeAverage, integral_sub hu hv, mul_sub]
  rw [havg]
  have h := rootVecNorm_sub_le (volumeAverageVec Q v.grad) (volumeAverageVec Q u.grad) 0
  simp only [sub_zero] at h
  rw [show vecNorm (volumeAverageVec Q u.grad - volumeAverageVec Q v.grad) =
    vecNorm (volumeAverageVec Q v.grad - volumeAverageVec Q u.grad) by
      simp only [vecNorm, WithLp.toLp_sub, norm_sub_rev]]
  exact h.trans_eq (add_comm _ _)

private theorem qiwinlowB_local_cells {n l lp : ℤ} (hn : n ≤ lp)
    {zQ z : Fin d → ℤ} (hVU : cube (latticePt lp z) (lp + 2) ⊆ cube (latticePt l zQ) (l + 2))
    (M : ABKModel d) (ω : ℤ → ShellField d) (e : Vec d) {p : ℝ} (hp : 1 ≤ p)
    (u : H1Function (cube (latticePt l zQ) (l + 2)))
    (v : H1Function (cube (latticePt lp z) (lp + 2)))
    (hu : ∀ Q : Set (Vec d), Q ⊆ cube (latticePt l zQ) (l + 2) →
      (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l zQ) Q ω) e = volumeAverageVec Q u.grad)
    (hv : ∀ Q : Set (Vec d), Q ⊆ cube (latticePt lp z) (lp + 2) →
      (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix M.nu_pos (lp + 2) (latticePt lp z) Q ω) e = volumeAverageVec Q v.grad) :
    let I := cube (latticePt lp z) lp
    let ψ := u.restrict (cube_isDomain (latticePt lp z) (lp + 2)).1 hVU - v
    (lowCellMoment M.nu_pos (lp + 2) (latticePt lp z) n p I ω e) ^ (1 / p) ≤
      (lowCellMoment M.nu_pos (l + 2) (latticePt l zQ) n p I ω e) ^ (1 / p) +
      (cellAvg (lowCellsOf n lp z) fun j ↦
        vecNorm (volumeAverageVec (cube (latticePt n j) n) ψ.grad) ^ p) ^ (1 / p) := by
  intro I ψ
  let J := lowCellsOf n lp z
  let : Fintype J := (lowCellsOf_finite hn z).fintype
  let Q (j : J) := cube (latticePt n j.1) n
  let A (j : J) := vecNorm (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l zQ) (Q j) ω) e)
  let Z (j : J) := vecNorm (matVecMul (cubeMatrix M.nu_pos (lp + 2) (latticePt lp z) (Q j) ω) e)
  let E (j : J) := vecNorm (volumeAverageVec (Q j) ψ.grad)
  have hn0 : 0 < p := by linarith
  have h {a : ℝ} (ha : 0 ≤ a) : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel hn0.ne', Real.rpow_one]
  have hpoint (j : J) : Z j ≤ A j + E j := by
    have hQ : Q j ⊆ cube (latticePt lp z) (lp + 2) := by
      change cube (latticePt n j.1) n ⊆ _
      have hb (a : Vec d) (i : ℤ) : cube a i = Metric.ball a ((3 : ℝ) ^ i / 2) :=
        azDipole_cube_eq_ball a i
      rw [hb, hb]
      have hj := j.2
      change latticePt n j.1 ∈ cube (latticePt lp z) lp at hj
      rw [hb, Metric.mem_ball] at hj
      have hs := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn
      rw [zpow_add₀ three_ne_zero]
      norm_num
      exact Metric.ball_subset_ball' (by linarith only [hj, hs, zpow_pos (show (0 : ℝ) < 3 by norm_num) lp])
    have hd := cube_isDomain (latticePt n j.1) n
    dsimp only [Z, A, E]
    rw [hu (Q j) (hQ.trans hVU) hd, hv (Q j) hQ hd]
    exact qiwinlowB_cell_minkowski hQ hVU u v
  change (cellAvg J (fun j ↦ Z j ^ p)) ^ (1 / p) ≤
    (cellAvg J (fun j ↦ A j ^ p)) ^ (1 / p) + (cellAvg J (fun j ↦ E j ^ p)) ^ (1 / p)
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact qiwinlowB_average_rpow_le hp _ _ _
    (fun j ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (fun j ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (fun j ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (fun j ↦ by
      rw [h (vecNorm_nonneg _), h (vecNorm_nonneg _), h (vecNorm_nonneg _)]
      exact hpoint j)

/-- Localization changes the root of the local cell moment by at most the tolerance times the root of the
coordinate maximal sum, if the shell sum and the count of the comparison window are small, the full
and the local solution differ by `Cr ε` in oscillation, and the oscillation of the full one is at most `2`
on the cube two scales above. -/
theorem qiwinlowB_local_comparison_of_oscillation (hd : 2 ≤ d) {cstar Cδ Cr ε : ℝ} (hcstar : 0 < cstar)
    (hCδ : 0 < Cδ) (hCr : 0 < Cr) (hε : 0 < ε) :
    ∃ ε₀ δcnt CX γ₀ H : ℝ, 0 < ε₀ ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 0 < γ₀ ∧ 8 ≤ H ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
    ∀ {h : ℕ}, H ≤ (h : ℝ) → ∀ {n l lp : ℤ}, n ≤ lp → lp ≤ l →
    ∀ {zQ z : Fin d → ℤ}, cube (latticePt lp z) (lp + 4) ⊆ cube (latticePt l zQ) (l + 2) →
    ∀ (ω : ℤ → ShellField d) {p : ℝ}, 1 ≤ p → ∀ e : Vec d,
    let V := lowWindow (lp + 5) z
    let x := latticePt lp z
    let xQ := latticePt l zQ
    let I := cube x lp
    let F := ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2) V ω
    (∀ (u : H1Function (cube xQ (l + 2))) (v : H1Function (cube x (lp + 2))),
      IsDivFormWeakSolutionOn (coeffField M.nu (l + 2) ω) (cube xQ (l + 2)) u 0 →
      IsDivFormWeakSolutionOn (coeffField M.nu (lp + 2) ω) (cube x (lp + 2)) v 0 →
      (∃ w : H10Function (cube xQ (l + 2)), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube xQ (l + 2))] fun y ↦ u.toFun y - vecDot e y) →
      (∃ w : H10Function (cube x (lp + 2)), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube x (lp + 2))] fun y ↦ v.toFun y - vecDot e y) →
      cubeOscillation (cube x (lp + 2)) (lp + 2) (fun y ↦ u.toFun y - v.toFun y) ≤ Cr * ε ∧
      cubeOscillation (cube x (lp + 4)) (lp + 4) u.toFun ≤ 2) →
    windowShellSum γ (l + 2) V ω ≤ γ ^ (-3 / 8 : ℝ) →
    windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ V (l + 2) ω ≤
      ENNReal.ofReal (|Real.log γ| / (16 * CX)) → F ≠ ⊤ →
    (lowCellMoment M.nu_pos (lp + 2) x n p I ω e) ^ (1 / p) ≤
      (lowCellMoment M.nu_pos (l + 2) xQ n p I ω e) ^ (1 / p) +
        Real.sqrt d * (Cr + 1) * ε * F.toReal ^ (1 / p) := by
  obtain ⟨ε₀, δcnt, CX, hε₀, hδcnt, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar
  let A : ℝ := 3 ^ (((d : ℝ) + 2) / 2) * 2
  have hA : 0 < A := by positivity
  obtain ⟨γ₀, H, hγ₀, hH, hforcing⟩ :=
    qiwinlowB_small_forcing_of_count hcstar hCX hTriple hε hCδ hA
  refine ⟨ε₀, δcnt, CX, γ₀, H, hε₀.1, hδcnt, hCX, hγ₀, hH, ?_⟩
  intro γ M hM hγ hγmax h hh n l lp hn hl zQ z hlarge ω p hp e V x xQ I F hosc hshell hcount hF
  have hVrot : V.rot = 1 := rfl
  have hVs : V.scale = lp + 2 := by change lp + 5 - 3 = lp + 2; omega
  have hVc : V.centre = x := by change latticePt (lp + 5 - 5) z = _; congr 1; omega
  have hV : V.carrier = cube x (lp + 2) := by
    simp only [Window.carrier, hVrot, hVs, hVc]
    exact compare_rotCube_one _ _
  have hparent : rotCube (V.rot : Mat d) V.centre (V.scale + 1) = cube x (lp + 3) := by
    simp only [hVrot, hVs, hVc, show lp + 2 + 1 = lp + 3 by omega]
    exact compare_rotCube_one _ _
  have hVU := (chainA_cube_subset x (show lp + 2 ≤ lp + 4 by omega)).trans hlarge
  obtain ⟨u, hu, hub, huc⟩ := qiwinlowB_affine_readout M ω xQ (l + 2) e
  obtain ⟨v, hv, hvb, hvc⟩ := qiwinlowB_affine_readout M ω x (lp + 2) e
  obtain ⟨hdiff, hbig⟩ := hosc u v hu hv hub hvb
  let hUP := chainA_cube_subset x (show lp + 3 ≤ lp + 4 by omega)
  let uP := u.restrict (cube_isDomain x (lp + 3)).1 (hUP.trans hlarge)
  have huP := isDivFormWeakSolutionOn_restrict (cube_isDomain x (lp + 3)).1 (hUP.trans hlarge) hu
  have huosc : cubeOscillation (cube x (lp + 3)) (lp + 3) uP.toFun ≤ A := by
    have hr : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have hm := cubeOscillation_le_of_subset hr hr (x := x) (y := x)
      (l' := lp + 3) (l := lp + 4) (u := u.toFun)
      (by simpa only [compare_rotCube_one] using hUP)
      (by simpa only [compare_rotCube_one] using u.memL2.mono_measure (Measure.restrict_mono hlarge le_rfl))
    rw [compare_rotCube_one, compare_rotCube_one] at hm
    have hpow : (((lp + 4 : ℤ) : ℝ) - ((lp + 3 : ℤ) : ℝ)) * (d + 2) / 2 = (d + 2) / 2 := by
      push_cast
      ring
    rw [hpow] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hbig (by positivity))
  have hforce := hforcing M hM hγ hγmax hh V (l + 2) (hVs ▸ (show lp + 2 ≤ l + 2 by omega)) ω hshell hcount
  rw [hparent, hVs, hV, show lp + 2 + 1 = lp + 3 by omega] at hforce
  have hforce := hforce uP huP huosc
  let ψ := u.restrict (cube_isDomain x (lp + 2)).1 hVU - v
  let g := fun y ↦ (u y - volumeAverage (cube x (lp + 2)) u.toFun) • bandForcing ω (l + 2) (lp + 2) y
  have hψ := qiwinlowB_comparison_equation M.nu_pos ω (isBox_cube x (lp + 2)).isDomain hVU
    (l + 2) (lp + 2) u v hu hv
  change MemVectorL2 (cube x (lp + 2)) g ∧
    IsDivFormWeakSolutionOn (coeffField M.nu (lp + 2) ω) (cube x (lp + 2)) ψ g at hψ
  have hN : normalizedSize (sigmaBar M) Cδ (lp + 2) (cube x (lp + 2)) ψ.toFun g ≤
      ENNReal.ofReal ((Cr + 1) * ε) := by
    rw [normalizedSize, add_mul, one_mul, ENNReal.ofReal_add (by positivity) hε.le]
    have hdiff' : cubeOscillation (cube x (lp + 2)) (lp + 2) ψ.toFun ≤ Cr * ε := by
      rw [show ψ.toFun = (fun y ↦ u.toFun y - v.toFun y) from H1Function.sub_toFun _ _]
      exact hdiff
    refine add_le_add (ENNReal.ofReal_le_ofReal hdiff') ?_
    have hforce' : sizeDelta (sigmaBar M) (lp + 2) (cube x (lp + 2)) g ≤
        ENNReal.ofReal (ε / Cδ) := hforce
    exact (mul_le_mul_right hforce' (ENNReal.ofReal Cδ)).trans_eq (by
      rw [← ENNReal.ofReal_mul hCδ.le]
      congr 1
      field_simp)
  have hnV : n + 2 ≤ V.scale := by omega
  obtain ⟨j, hj⟩ := Moments.qiwinB2_centre_lattice V hnV
  have hvle : V.scale ≤ l + 2 := by omega
  have hgrad (U : Set (Vec d)) (hU : V.carrier = U) (ψU : H1Function U)
      (ha : IsUniformlyElliptic U (coeffField M.nu (lp + 2) ω))
      (hpair : MemVectorL2 U g ∧ IsDivFormWeakSolutionOn (coeffField M.nu (lp + 2) ω) U ψU g)
      (hsize : normalizedSize (sigmaBar M) Cδ (lp + 2) U ψU.toFun g ≤
        ENNReal.ofReal ((Cr + 1) * ε)) :
      ENNReal.ofReal (cellAvg (lowCellsOf n lp z) fun j ↦
        vecNorm (volumeAverageVec (cube (latticePt n j) n) ψU.grad) ^ p) ≤
        ENNReal.ofReal ((Real.sqrt d * ((Cr + 1) * ε)) ^ p) * F := by
    subst U
    have ha' : IsUniformlyElliptic V.carrier (coeffField M.nu V.scale ω) := by rwa [hVs]
    have hpair' : IsAdmissiblePair V (coeffField M.nu V.scale ω) ψU g := by
      rwa [IsAdmissiblePair, hVs]
    have hsize' : normalizedSize (sigmaBar M) Cδ V.scale V.carrier ψU.toFun g ≤
        ENNReal.ofReal ((Cr + 1) * ε) := by rwa [hVs]
    have H := qiwinlowB_window_gradient_error_of_pos hVrot hnV hvle hj (zero_lt_one.trans_le hp)
      (show 0 ≤ (Cr + 1) * ε by positivity) M Cδ ω ha' hpair' hsize'
    have hI : {y | latticePt n y ∈ cube V.centre (V.scale - 2)} = lowCellsOf n lp z := by
      rw [hVs, hVc, add_sub_cancel_right]
      rfl
    have havg {s t : Set (Fin d → ℤ)} (heq : s = t) (f : (Fin d → ℤ) → ℝ) :
        cellAvg s (fun j ↦ f j) = cellAvg t (fun j ↦ f j) := by
      subst t
      rfl
    rw [havg hI (fun j ↦ vecNorm (volumeAverageVec (cube (latticePt n j) n) ψU.grad) ^ p)] at H
    exact H
  let E := cellAvg (lowCellsOf n lp z) fun j ↦
    vecNorm (volumeAverageVec (cube (latticePt n j) n) ψ.grad) ^ p
  have hE : ENNReal.ofReal E ≤ ENNReal.ofReal ((Real.sqrt d * ((Cr + 1) * ε)) ^ p) * F :=
    hgrad _ hV ψ (coeffField_isUniformlyElliptic M.nu_pos _ ω (cube_isDomain x _).2.1) hψ hN
  have hE0 : 0 ≤ E := div_nonneg
    (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hEr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) hE
  rw [ENNReal.toReal_ofReal hE0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hEr
  have hp0 : 0 < p := by linarith only [hp]
  have hroot := Real.rpow_le_rpow hE0 hEr (show 0 ≤ 1 / p by positivity)
  rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp0.ne', Real.rpow_one, ← mul_assoc] at hroot
  exact (qiwinlowB_local_cells hn hVU M ω e hp u v huc hvc).trans (add_le_add le_rfl hroot)

/-- On the two good events, localization changes the root of the local cell moment
by at most the tolerance times the root of the coordinate maximal sum. -/
theorem qiwinlowB_local_comparison_of_one_le (hd : 2 ≤ d) {cstar Cδ : ℝ} (hcstar : 0 < cstar)
    (hCδ : 0 < Cδ) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ t →
    ∃ ε₀ δcnt CX γ₀ H : ℝ, 0 < ε₀ ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 0 < γ₀ ∧ 8 ≤ H ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
    ∀ {h : ℕ}, H ≤ (h : ℝ) →
    ∀ {n l lp : ℤ}, n ≤ lp → lp ≤ l - 5 →
    ∀ {zQ uJ z : Fin d → ℤ}, z ∈ qiwinlowA_points l lp zQ uJ →
    ∀ (ω : ℤ → ShellField d) {p : ℝ}, 1 ≤ p → ∀ e : Vec d, vecNorm e = 1 →
    let V := lowWindow (lp + 5) z
    let x := latticePt lp z
    let xQ := latticePt l zQ
    let I := cube x lp
    let F := ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2) V ω
    homogErrorS (1 / 16) 1 xQ (l + 2) (coeffField M.nu (l + 2) ω) (sigmaBar M (l + 2)) ≤ ε →
    ω ∈ qiwinlowB_localGood M γ ε ε₀ δcnt CX h (l + 2) V → F ≠ ⊤ →
    (lowCellMoment M.nu_pos (lp + 2) x n p I ω e) ^ (1 / p) ≤
      (lowCellMoment M.nu_pos (l + 2) xQ n p I ω e) ^ (1 / p) + C * ε * F.toReal ^ (1 / p) := by
  obtain ⟨t, D, Cr, ht, -, hD, hCr, hosc⟩ := qiwinlowB_comparison_oscillation d hd
  refine ⟨min t (1 / (2 * D)), Real.sqrt d * (Cr + 1), lt_min ht (by positivity),
    by positivity, fun ε hε hεt ↦ ?_⟩
  have hDε : D * ε ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * D by positivity)).1 (hεt.trans (min_le_right _ _))
    linarith only [this]
  obtain ⟨ε₀, δcnt, CX, γ₀, H, hε₀, hδcnt, hCX, hγ₀, hH, hmain⟩ :=
    qiwinlowB_local_comparison_of_oscillation hd hcstar hCδ hCr hε
  refine ⟨ε₀, δcnt, CX, γ₀, H, hε₀, hδcnt, hCX, hγ₀, hH, ?_⟩
  intro γ M hM hγ hγmax h hh n l lp hn hl zQ uJ z hz ω p hp e he V x xQ I F htop hGood hF
  have hVs : V.scale = lp + 2 := by change lp + 5 - 3 = lp + 2; omega
  have hVc : V.centre = x := by change latticePt (lp + 5 - 5) z = _; congr 1; omega
  obtain ⟨_, _, _, hx, hlarge⟩ := qiwinlowA_points_spec hl hz
  have hVU := (chainA_cube_subset x (show lp + 2 ≤ lp + 4 by omega)).trans hlarge
  have hpath := hGood.1
  have hbottom := hGood.2.1
  rw [hVs, hVc] at hpath hbottom
  refine hmain M hM hγ hγmax hh hn (by omega) hlarge ω hp e (fun u v hu hv hub hvb ↦ ?_)
    hGood.2.2.1 hGood.2.2.2 hF
  obtain ⟨hdiff, hbig⟩ := hosc ε hε (hεt.trans (min_le_left _ _)) hDε M ω xQ x (l + 2) (lp + 2)
    (by simpa only [add_sub_cancel_right] using hx) (by omega) hVU htop hpath hbottom e he u v hu hv hub hvb
  rw [show lp + 2 + 2 = lp + 4 by omega] at hbig
  exact ⟨hdiff, hbig.trans one_le_two⟩

/-- On the two good events, localization changes the root of the local cell moment
by at most the tolerance times the root of the coordinate maximal sum. -/
theorem qiwinlowB_local_comparison (hd : 2 ≤ d) {cstar Cδ : ℝ} (hcstar : 0 < cstar)
    (hCδ : 0 < Cδ) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ t →
    ∃ ε₀ δcnt CX γ₀ H : ℝ, 0 < ε₀ ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 0 < γ₀ ∧ 8 ≤ H ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
    ∀ {h : ℕ}, H ≤ (h : ℝ) →
    ∀ {n l lp : ℤ}, n ≤ lp → lp ≤ l - 5 →
    ∀ {zQ uJ z : Fin d → ℤ}, z ∈ qiwinlowA_points l lp zQ uJ →
    ∀ (ω : ℤ → ShellField d) {p : ℝ}, 2 ≤ p → ∀ e : Vec d, vecNorm e = 1 →
    let V := lowWindow (lp + 5) z
    let x := latticePt lp z
    let xQ := latticePt l zQ
    let I := cube x lp
    let F := ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2) V ω
    homogErrorS (1 / 16) 1 xQ (l + 2) (coeffField M.nu (l + 2) ω) (sigmaBar M (l + 2)) ≤ ε →
    ω ∈ qiwinlowB_localGood M γ ε ε₀ δcnt CX h (l + 2) V → F ≠ ⊤ →
    (lowCellMoment M.nu_pos (lp + 2) x n p I ω e) ^ (1 / p) ≤
      (lowCellMoment M.nu_pos (l + 2) xQ n p I ω e) ^ (1 / p) + C * ε * F.toReal ^ (1 / p) := by
  obtain ⟨t, C, ht, hC, H⟩ := qiwinlowB_local_comparison_of_one_le hd hcstar hCδ
  refine ⟨t, C, ht, hC, fun ε hε hεt ↦ ?_⟩
  obtain ⟨ε₀, δcnt, CX, γ₀, H₀, hε₀, hδcnt, hCX, hγ₀, hH₀, H⟩ := H ε hε hεt
  refine ⟨ε₀, δcnt, CX, γ₀, H₀, hε₀, hδcnt, hCX, hγ₀, hH₀, ?_⟩
  intro γ M hM hγ hγmax h hh n l lp hn hl zQ uJ z hz ω p hp
  exact H M hM hγ hγmax hh hn hl hz ω (one_le_two.trans hp)

end QuenchedIntermittency.Window
