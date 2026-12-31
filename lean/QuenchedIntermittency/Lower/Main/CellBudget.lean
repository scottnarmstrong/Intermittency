module

public import QuenchedIntermittency.Lower.Main.CellComparison
public import QuenchedIntermittency.Lower.Main.Forcing
import QuenchedIntermittency.Lower.Main.AffineGap
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.LocalStability.Collar.Geometry
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Weighted.Basic.Homogeneity

/-! # The normalized error budget on a retained cell

`05-lower.tex:40`: for a good cell whose affine fit has small excess, the difference of the
actual solution and the affine-data solution `F_Q` solves the equation of `a_{l+2}` on each far
window with the forcing `(u - (u)_V) ∇·(k_m - k_{l+2})`; its normalized size is at most
`c_win |ζ| / (4 √d K₂)`, and the moment lower bound of `qilowC_cell_moment` follows.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict normalizedL2On_sub_average_le_sub_const)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open AnomalousScaling.FirstOrder (osa_cubeOscillation_sub_le)
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- A far window of a retained cell lies in the enlarged cell. -/
private theorem qilowC_far_window_subset {d : ℕ} {l : ℤ} {zQ uJ j : Fin d → ℤ}
    (hj : j ∈ lowFarIndex l zQ uJ) :
    cube (latticePt (l - 5) j) (l - 3) ⊆ cube (latticePt l zQ) (l + 2) := by
  intro w hw
  have h1 := mem_cube_iff_norm_sub_lt.1 hw
  have h2 := mem_cube_iff_norm_sub_lt.1 hj.1
  refine mem_cube_iff_norm_sub_lt.2 ((norm_sub_le_norm_sub_add_norm_sub w (latticePt (l - 5) j)
    (latticePt l zQ)).trans_lt ?_)
  have e1 : (3 : ℝ) ^ (l - 3) = (3 : ℝ) ^ l / 27 := by
    rw [zpow_sub₀ three_ne_zero]; norm_num
  have e2 : (3 : ℝ) ^ (l + 2) = (3 : ℝ) ^ l * 9 := by
    rw [zpow_add₀ three_ne_zero]; norm_num
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  rw [e1] at h1
  rw [e2]
  linarith only [h1, h2, h3]

variable {d : ℕ} [NeZero d]

/-- On a retained good cell the comparison budget gives the moment lower bound: if the affine fit
of the actual solution `u` on `W = x_Q + □_{l+2}` has excess at most `e |ζ|` and the constants
satisfy `3^{5(1+d/2)}(e + C ε₂) + C_δ C γ^{1/4}(1 + e) ≤ c_win/(4 √d K₂)`, the average of
`|(∇u)_{Q'}|^p` over the cells of `Q` is at least `4/5 (c_win|ζ|/2)^p 𝒮_p(l+2; n)`. -/
theorem qilowC_cell_budget_of_one_le (hd : 2 ≤ d) {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ Γ H Cf C' : ℝ, 0 < Γ ∧ 8 ≤ H ∧ 0 < Cf ∧ 0 < C' ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) (e' : Vec d) {p : ℝ}, 1 ≤ p →
    ∀ {m l n : ℤ} {b : ℕ} (zQ uJ : Fin d → ℤ) {cw Cδ K2 ε₂ e : ℝ},
      ∀ (hn : n + 5 ≤ l), 0 < cw → 0 < K2 → 0 ≤ Cδ → 0 ≤ ε₂ → ε₂ ≤ 1 → 0 ≤ e →
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (e + C' * ε₂) +
        Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + e)) ≤ cw / (4 * Real.sqrt d * K2) →
      LowTopErrors M ω ε₂ b l zQ → LowTopSkew M ω m l zQ →
      LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ →
      LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ →
      LowBottomThree M ω ε₀ δcnt h CX l zQ uJ →
      ∀ (x : Vec d), x = latticePt l zQ → ∀ u : H1Function (cube x (l + 2)),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x (l + 2)) u 0 →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) u.toFun c ζ →
      affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤ e * vecNorm ζ →
      ENNReal.ofReal (4 / 5 * (cw * vecNorm ζ / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
          vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) := by
  obtain ⟨Γ, H, Cf, hΓ, hH, hCf, Hf⟩ := qilowC_actual_forcing d hc htriple hCX
  obtain ⟨C', hC', Hgap⟩ := qilowC_affine_gap d hd
  refine ⟨Γ, H, Cf, C', hΓ, hH, hCf, hC', fun {γ} M hM hγ h hh ω e' p hp m l n b zQ uJ cw Cδ K2 ε₂ e
    hn hcw hK2 hCδ hε₂0 hε₂ he hbud htop hskew hB1 hB2 hB3 x hx u hu c ζ hmin hex ↦ ?_⟩
  have hdom := cube_isDomain x (l + 2)
  have : IsFiniteMeasure (volume.restrict (cube x (l + 2))) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  have hconv := LocalStability.isOpenBoundedConvexDomain_cube x (l + 2)
  have hell := coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω hdom.2.1
  have hζ := vecNorm_nonneg ζ
  -- the solution with affine datum `ζ`
  obtain ⟨v, ⟨ψ, hψ⟩, -, hvgrad, hv⟩ := exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff (cube x (l + 2)) hdom (coeffField M.nu (l + 2) ω) hell ζ 0 _).1 rfl)
  have hv0 : IsDivFormWeakSolutionOn (coeffField M.nu (l + 2) ω) (cube x (l + 2)) v 0 :=
    fun φ ↦ (hv φ).trans (congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x (l + 2)))] with y hy
      rw [hy])))
  -- the affine gap of `v`
  have hpath : pathError M.nu (sigmaBar M) ∅ 1 ω x (l + 2) (l + 2) ≤ ε₂ :=
    hx ▸ htop (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) (l + 2) le_rfl
  obtain ⟨hvmem, hvosc⟩ := Hgap M ω x (l + 2) hε₂ hpath ζ v hv0
    ⟨ψ, Filter.Eventually.of_forall fun y ↦ by rw [hψ]; simp⟩
  -- the oscillation of `u - v` on `(cube x (l + 2))`
  have hum := u.memL2
  have hmemd : MemLp (fun y ↦ u.toFun y - v.toFun y) 2 (volume.restrict (cube x (l + 2))) := hum.sub v.memL2
  have hmemu : MemLp (fun y ↦ u.toFun y - vecDot ζ y) 2 (volume.restrict (cube x (l + 2))) := by
    convert hmemd.add hvmem using 1
    funext y
    simp
  have hexc : cubeOscillation (cube x (l + 2)) (l + 2) (fun y ↦ u.toFun y - vecDot ζ y) ≤ e * vecNorm ζ := by
    refine le_trans ?_ hex
    have hpos : 0 < volume (cube x (l + 2)) := hdom.1.measure_pos volume hdom.2.2
    have htop' : volume (cube x (l + 2)) ≠ ⊤ := hdom.2.1.measure_lt_top.ne
    have h := normalizedL2On_sub_average_le_sub_const hpos htop' (hmemu.integrable one_le_two)
      hmemu.integrable_sq c
    rw [affineExcessScaled, ← hmin, affineDistOn]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le rfl (h.trans_eq ?_)) (zpow_nonneg zero_le_three _)
    unfold normalizedL2On
    congr 2
    funext y
    simp only [affineEval]
    ring_nf
  have hMW : cubeOscillation (cube x (l + 2)) (l + 2) u.toFun ≤ (1 + e) * vecNorm ζ := by
    obtain ⟨-, hp2⟩ := two_pyth (isBox_cube x (l + 2)) hum hmin
    have hE : 0 ≤ affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun :=
      mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
    have hMn : 0 ≤ cubeOscillation (cube x (l + 2)) (l + 2) u.toFun :=
      mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
    rw [← vecNorm_sq_eq_vecNormSq] at hp2
    nlinarith only [hp2, hE, hMn, hex, hζ]
  -- the oscillation of `u - v` on the enlarged cell
  have hosc : cubeOscillation (cube x (l + 2)) (l + 2) (fun y ↦ u.toFun y - v.toFun y) ≤
      (e + C' * ε₂) * vecNorm ζ := by
    have h := osa_cubeOscillation_sub_le x (l + 2) hmemu hvmem
    have e1 : (fun y ↦ (u.toFun y - vecDot ζ y) - (v.toFun y - vecDot ζ y)) =
        fun y ↦ u.toFun y - v.toFun y := by
      funext y
      ring
    rw [e1] at h
    nlinarith only [h, hexc, hvosc]
  subst hx
  refine qilowC_cell_moment_of_one_le hd M ω e' ζ hp hn zQ uJ hcw hK2 hB1 hB2 u v hvgrad fun j hj ↦ ?_
  have hKeq : (lowWindow l j).carrier = cube (latticePt (l - 5) j) (l - 3) :=
    compare_rotCube_one _ _
  have hKdom : IsOpenBoundedConvexDomain (lowWindow l j).carrier :=
    isOpenBoundedConvexDomain_rotCube (lowWindow l j).rot.2 _ _
  have hKsub : (lowWindow l j).carrier ⊆ cube (latticePt l zQ) (l + 2) :=
    hKeq ▸ qilowC_far_window_subset hj
  have hγp : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  set c₀ := volumeAverage (cube (latticePt (l - 5) j) (l - 2)) u.toFun with hc₀
  have hforce : sizeDelta (sigmaBar M) (l - 3) (cube (latticePt (l - 5) j) (l - 3))
      (fun p ↦ (u.toFun p - c₀) • bandForcing ω m (l + 2) p) ≤
      ENNReal.ofReal (Cf * γ ^ (1 / 4 : ℝ) * cubeOscillation (cube (latticePt l zQ) (l + 2)) (l + 2) u.toFun) :=
    Hf M hM hγ hh ω hj hskew hB3 u hu
  have hfm : MemVectorL2 (lowWindow l j).carrier
      (fun p ↦ (u.toFun p - c₀) • bandForcing ω m (l + 2) p) :=
    band_forcing_memL2 hKdom ω m (l + 2) (u.restrict hKdom.isOpen hKsub).memL2 c₀
  have hCh := weak_change_cutoff hKdom M.nu_pos ω m (l + 2)
    (F := u.restrict hKdom.isOpen hKsub) (f := 0) MemLp.zero
    (isDivFormWeakSolutionOn_restrict hKdom.isOpen hKsub hu) (u := u.toFun)
    Filter.EventuallyEq.rfl c₀
  have hweak := weak_sub (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω
    hKdom.isBoundedDomain.isBounded) (by simpa only [Pi.zero_apply, zero_add] using hfm)
    (MemLp.zero : MemVectorL2 (lowWindow l j).carrier 0) hCh
    (isDivFormWeakSolutionOn_restrict hKdom.isOpen hKsub hv0)
  refine ⟨u.restrict hKdom.isOpen hKsub - v.restrict hKdom.isOpen hKsub,
    fun p ↦ (u.toFun p - c₀) • bandForcing ω m (l + 2) p, ⟨hfm, ?_⟩, ?_, ?_⟩
  · convert hweak using 1
    funext p
    simp
  · exact Filter.Eventually.of_forall fun p ↦ by simp only [H1Function.sub_grad]; rfl
  · have hs : sizeDelta (sigmaBar M) (l - 3) (lowWindow l j).carrier
        (fun p ↦ (u.toFun p - c₀) • bandForcing ω m (l + 2) p) ≤
        ENNReal.ofReal (Cf * γ ^ (1 / 4 : ℝ) * ((1 + e) * vecNorm ζ)) := by
      rw [hKeq]
      exact hforce.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hMW (by positivity)))
    have hsub : cube (latticePt (l - 5) j) (l - 3) ⊆ cube (latticePt l zQ) (l + 2) := hKeq ▸ hKsub
    have hoK : cubeOscillation (lowWindow l j).carrier (l - 3) (fun p ↦ u.toFun p - v.toFun p) ≤
        (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * ((e + C' * ε₂) * vecNorm ζ) := by
      rw [hKeq]
      have h := LocalStability.collar_cubeOscillation_le hsub hmemd
      rw [show (((l + 2 : ℤ) : ℝ) - ((l - 3 : ℤ) : ℝ)) = 5 by push_cast; ring] at h
      exact h.trans (mul_le_mul_of_nonneg_left hosc (by positivity))
    unfold normalizedSize
    have htf : (u.restrict hKdom.isOpen hKsub - v.restrict hKdom.isOpen hKsub).toFun =
        fun p ↦ u.toFun p - v.toFun p := by
      funext p
      simp only [H1Function.sub_toFun]
      rfl
    rw [htf]
    calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * ((e + C' * ε₂) * vecNorm ζ)) +
          ENNReal.ofReal Cδ * ENNReal.ofReal (Cf * γ ^ (1 / 4 : ℝ) * ((1 + e) * vecNorm ζ)) :=
          add_le_add (ENNReal.ofReal_le_ofReal hoK) (mul_le_mul' le_rfl hs)
      _ = ENNReal.ofReal ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * ((e + C' * ε₂) * vecNorm ζ) +
          Cδ * (Cf * γ ^ (1 / 4 : ℝ) * ((1 + e) * vecNorm ζ))) := by
        rw [← ENNReal.ofReal_mul hCδ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right hbud hζ
        calc _ = ((3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (e + C' * ε₂) +
              Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + e))) * vecNorm ζ := by ring
          _ ≤ _ := this
          _ = _ := by ring

/-- On a retained good cell the comparison budget gives the moment lower bound: if the affine fit
of the actual solution `u` on `W = x_Q + □_{l+2}` has excess at most `e |ζ|` and the constants
satisfy `3^{5(1+d/2)}(e + C ε₂) + C_δ C γ^{1/4}(1 + e) ≤ c_win/(4 √d K₂)`, the average of
`|(∇u)_{Q'}|^p` over the cells of `Q` is at least `4/5 (c_win|ζ|/2)^p 𝒮_p(l+2; n)`. -/
theorem qilowC_cell_budget (hd : 2 ≤ d) {cstar ε₀ δcnt CX : ℝ} (hc : 0 < cstar)
    (htriple : IsRegularityTriple d cstar ε₀ δcnt CX) (hCX : 1 ≤ CX) :
    ∃ Γ H Cf C' : ℝ, 0 < Γ ∧ 8 ≤ H ∧ 0 < Cf ∧ 0 < C' ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {h : ℝ}, H ≤ h → ∀ (ω : ℤ → ShellField d) (e' : Vec d) {p : ℝ}, 2 ≤ p →
    ∀ {m l n : ℤ} {b : ℕ} (zQ uJ : Fin d → ℤ) {cw Cδ K2 ε₂ e : ℝ},
      ∀ (hn : n + 5 ≤ l), 0 < cw → 0 < K2 → 0 ≤ Cδ → 0 ≤ ε₂ → ε₂ ≤ 1 → 0 ≤ e →
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) * (e + C' * ε₂) +
        Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + e)) ≤ cw / (4 * Real.sqrt d * K2) →
      LowTopErrors M ω ε₂ b l zQ → LowTopSkew M ω m l zQ →
      LowBottomOne M ω e' p n (3 / 4 * cw) l (by omega) zQ uJ →
      LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ →
      LowBottomThree M ω ε₀ δcnt h CX l zQ uJ →
      ∀ (x : Vec d), x = latticePt l zQ → ∀ u : H1Function (cube x (l + 2)),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x (l + 2)) u 0 →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) u.toFun c ζ →
      affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤ e * vecNorm ζ →
      ENNReal.ofReal (4 / 5 * (cw * vecNorm ζ / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l zQ) fun z ↦
          vecNorm (volumeAverageVec (cube (latticePt n z) n) u.grad) ^ p) := by
  obtain ⟨Γ, H, Cf, C', hΓ, hH, hCf, hC', Hbud⟩ :=
    qilowC_cell_budget_of_one_le hd hc htriple hCX
  exact ⟨Γ, H, Cf, C', hΓ, hH, hCf, hC', fun {γ} M hM hγ {h} hh ω e' {p} hp ↦
    Hbud M hM hγ hh ω e' (by linarith only [hp])⟩

end QuenchedIntermittency
