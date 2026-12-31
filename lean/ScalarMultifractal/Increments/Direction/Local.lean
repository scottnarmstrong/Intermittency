module

public import AnomalousScaling.Weighted.Defs.Observables
public import QuenchedIntermittency.Window.Lower.Main.Events
public import QuenchedIntermittency.Window.Lower.Net.Points
public import ScalarMultifractal.Increments.Direction.Law
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Triple
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import IntermittentField.Genealogy.Descent.Tile
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import QuenchedIntermittency.Window.Lower.Main.Average
import QuenchedIntermittency.Window.Lower.Main.Gradient
import QuenchedIntermittency.Window.Lower.Main.Local
import QuenchedIntermittency.Window.Lower.Main.Oscillation
import QuenchedIntermittency.Window.Lower.Main.SmallForcing
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Family

/-! # Localization of the moment in one direction

`sections/11-increments.tex:49-52` (Step 2 of the proof of Proposition 11.2). On the good events of *Quenched
intermittency* the matrices `𝔹_{W,Q}` of the full window and `𝔹_{W_y,Q}` of a local window differ, applied to
a unit slope, by little in the average of order `p` over the cells `Q` of the local cube. *Quenched
intermittency* states this for the averages of the norms only; in one direction the difference of the matrices
is needed. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency QuenchedIntermittency.Window
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace ScalarMultifractal

variable {d : ℕ} [NeZero d]

/-- The gradient bound of *Quenched intermittency* for a remainder on a cube, for the window which is this
cube. -/
private theorem gradient_moment_le {V : Window d} (hrot : V.rot = 1) {n k top : ℤ} {x : Vec d}
    (hk : V.scale = k) (hx : V.centre = x) (hn : n + 2 ≤ k) (hl : k ≤ top) {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (M : ABKModel d) (Cδ : ℝ) (ω : ℤ → ShellField d) {ψ : H1Function (cube x k)} {g : Vec d → Vec d}
    (hg : MemVectorL2 (cube x k) g) (hψ : IsDivFormWeakSolutionOn (coeffField M.nu k ω) (cube x k) ψ g)
    (hsize : normalizedSize (sigmaBar M) Cδ k (cube x k) ψ.toFun g ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (cellAvg {y | latticePt n y ∈ cube x (k - 2)} fun y ↦
      vecNorm (volumeAverageVec (cube (latticePt n y) n) ψ.grad) ^ p) ≤
      ENNReal.ofReal ((Real.sqrt d * B) ^ p) *
        ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top V ω := by
  subst hk hx
  obtain ⟨z, hz⟩ := Moments.qiwinB2_centre_lattice V hn
  have hU : cube V.centre V.scale = V.carrier := by
    rw [Window.carrier, hrot]
    exact (compare_rotCube_one _ _).symm
  have h (U : Set (Vec d)) (hU : V.carrier = U) (ψ : H1Function U) (hg : MemVectorL2 U g)
      (hψ : IsDivFormWeakSolutionOn (coeffField M.nu V.scale ω) U ψ g)
      (hsize : normalizedSize (sigmaBar M) Cδ V.scale U ψ.toFun g ≤ ENNReal.ofReal B)
      (ha : IsUniformlyElliptic U (coeffField M.nu V.scale ω)) :
      ENNReal.ofReal (cellAvg {y | latticePt n y ∈ cube V.centre (V.scale - 2)} fun y ↦
        vecNorm (volumeAverageVec (cube (latticePt n y) n) ψ.grad) ^ p) ≤
        ENNReal.ofReal ((Real.sqrt d * B) ^ p) *
          ∑ i : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p top V ω := by
    subst hU
    exact qiwinlowB_window_gradient_error_of_pos hrot hn hl hz hp hB M Cδ ω ha ⟨hg, hψ⟩ hsize
  exact h _ hU.symm ψ hg hψ hsize (coeffField_isUniformlyElliptic M.nu_pos _ ω (cube_isDomain _ _).2.1)

omit [NeZero d] in
/-- The oscillation on a cube is controlled by the one on the concentric cube one scale larger. -/
private theorem oscillation_succ_le {x : Vec d} {k : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x (k + 1)))) :
    cubeOscillation (cube x k) k f ≤ (3 : ℝ) ^ (((d : ℝ) + 2) / 2) * cubeOscillation (cube x (k + 1)) (k + 1) f := by
  have h := cubeOscillation_le_of_subset (R := 1) (S := 1) (one_mem _) (one_mem _) (x := x) (y := x) (l' := k)
    (l := k + 1) (u := f) (by simpa only [compare_rotCube_one] using chainA_cube_subset x (by omega))
    (by simpa only [compare_rotCube_one] using hf)
  rw [compare_rotCube_one, compare_rotCube_one] at h
  convert h using 4
  push_cast
  ring

/-- **The matrices of the full and of the local window.** On the good events, the average of order `p` of
`|(𝔹_{W,Q} - 𝔹_{W_y,Q}) ζ|` over the cells `Q` of the local cube is at most `(C ε)^p` times the sum of the
coordinate maximal observables, for unit `ζ`. -/
theorem exists_local_matrix_difference (hd : 2 ≤ d) {cstar Cδ : ℝ} (hcstar : 0 < cstar) (hCδ : 0 < Cδ) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ t →
    ∃ ε₀ δcnt CX γ₀ H : ℝ, 0 < ε₀ ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ → ∀ {h : ℕ}, H ≤ (h : ℝ) →
    ∀ {n l k : ℤ}, n ≤ k → k ≤ l - 5 → ∀ {zQ uJ z : Fin d → ℤ}, z ∈ qiwinlowA_points l k zQ uJ →
    ∀ (ω : ℤ → ShellField d) {p : ℝ}, 0 < p → ∀ ζ : Vec d, vecNorm ζ = 1 →
    homogErrorS (1 / 16) 1 (latticePt l zQ) (l + 2) (coeffField M.nu (l + 2) ω) (sigmaBar M (l + 2)) ≤ ε →
    ω ∈ qiwinlowB_localGood M γ ε ε₀ δcnt CX h (l + 2) (lowWindow (k + 5) z) →
    ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦ vecNorm
      (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l zQ) (cube (latticePt n y) n) ω) ζ -
        matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) ζ) ^ p) ≤
      ENNReal.ofReal ((C * ε) ^ p) * ∑ i : Fin d,
        flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2) (lowWindow (k + 5) z) ω := by
  obtain ⟨t, D, Cr, ht, -, hD, hCr, hosc⟩ := qiwinlowB_comparison_oscillation d hd
  obtain ⟨ε₀, δcnt, CX, hε₀, hδcnt, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar
  refine ⟨min t (1 / (2 * D)), Real.sqrt d * (Cr + 1), lt_min ht (by positivity), by positivity,
    fun ε hε hεt ↦ ?_⟩
  obtain ⟨γ₀, H, hγ₀, -, hforcing⟩ := qiwinlowB_small_forcing hcstar hCX hTriple hε hCδ
    (A := (3 : ℝ) ^ (((d : ℝ) + 2) / 2)) (by positivity)
  refine ⟨ε₀, δcnt, CX, γ₀, H, hε₀.1, hδcnt, hCX, hγ₀, ?_⟩
  intro γ M hM hγ hγmax h hh n l k hn hl zQ uJ z hz ω p hp ζ hζ htop hGood
  have hDε : D * ε ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * D by positivity)).1 (hεt.trans (min_le_right _ _))
    linarith only [this]
  let V := lowWindow (k + 5) z
  have hVs : V.scale = k + 2 := by change k + 5 - 3 = k + 2; omega
  have hVc : V.centre = latticePt k z := by change latticePt (k + 5 - 5) z = _; congr 1; omega
  obtain ⟨_, _, _, hx, hlarge⟩ := qiwinlowA_points_spec hl hz
  have hsub {i : ℤ} (hi : i ≤ k + 4) : cube (latticePt k z) i ⊆ cube (latticePt l zQ) (l + 2) :=
    (chainA_cube_subset _ hi).trans hlarge
  -- the two solutions
  obtain ⟨u, hu, hub, huc⟩ := qiwinlowB_affine_readout M ω (latticePt l zQ) (l + 2) ζ
  obtain ⟨v, hv, hvb, hvc⟩ := qiwinlowB_affine_readout M ω (latticePt k z) (k + 2) ζ
  have hpath := hGood.1
  have hbottom := hGood.2.1
  change ∑ r ∈ Finset.Icc V.scale _, pathError _ _ _ _ _ V.centre _ _ ≤ _ at hpath
  change homogErrorS _ _ V.centre V.scale (coeffField _ V.scale _) (sigmaBar M V.scale) ≤ _ at hbottom
  rw [hVs, hVc] at hpath hbottom
  obtain ⟨hdiff, hbig⟩ := hosc ε hε (hεt.trans (min_le_left _ _)) hDε M ω (latticePt l zQ) (latticePt k z)
    (l + 2) (k + 2) (by simpa only [add_sub_cancel_right] using hx) (by omega) (hsub (by omega)) htop hpath
    hbottom ζ hζ u v hu hv hub hvb
  -- the forcing
  let uP := u.restrict (cube_isDomain (latticePt k z) (k + 3)).1 (hsub (by omega))
  have hparent : rotCube (V.rot : Mat d) V.centre (V.scale + 1) = cube (latticePt k z) (k + 3) := by
    rw [hVs, hVc, show k + 2 + 1 = k + 3 by ring]
    exact compare_rotCube_one _ _
  have hV : V.carrier = cube (latticePt k z) (k + 2) := by
    rw [Window.carrier, hVs, hVc]
    exact compare_rotCube_one _ _
  have hforce := hforcing M hM hγ hγmax hh V (l + 2) (by omega) ω hGood
  rw [hparent, hVs, hV, show k + 2 + 1 = k + 3 by ring] at hforce
  have hforce := hforce uP (isDivFormWeakSolutionOn_restrict (cube_isDomain (latticePt k z) (k + 3)).1
    (hsub (by omega)) hu) (by
      have h := oscillation_succ_le (x := latticePt k z) (k := k + 3) (f := u.toFun)
        (u.memL2.mono_measure (Measure.restrict_mono (hsub (by omega)) le_rfl))
      rw [show k + 3 + 1 = k + 2 + 2 by ring] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) hbig))
  -- the remainder
  have hVU := hsub (show k + 2 ≤ k + 4 by omega)
  let ψ := u.restrict (cube_isDomain (latticePt k z) (k + 2)).1 hVU - v
  obtain ⟨hgL, hψ⟩ := qiwinlowB_comparison_equation M.nu_pos ω (isBox_cube (latticePt k z) (k + 2)).isDomain hVU
    (l + 2) (k + 2) u v hu hv
  have hsize : normalizedSize (sigmaBar M) Cδ (k + 2) (cube (latticePt k z) (k + 2)) ψ.toFun
      (fun y ↦ (u.toFun y - volumeAverage (cube (latticePt k z) (k + 2)) u.toFun) •
        bandForcing ω (l + 2) (k + 2) y) ≤ ENNReal.ofReal ((Cr + 1) * ε) := by
    rw [normalizedSize, add_mul, one_mul, ENNReal.ofReal_add (by positivity) hε.le]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) ((mul_le_mul_right hforce _).trans_eq ?_)
    · rw [show ψ.toFun = (fun y ↦ u.toFun y - v.toFun y) from H1Function.sub_toFun _ _]
      exact hdiff
    · rw [← ENNReal.ofReal_mul hCδ.le, mul_div_cancel₀ _ hCδ.ne']
  have hmain := gradient_moment_le (V := V) rfl hVs hVc (by omega : n + 2 ≤ k + 2) (by omega : k + 2 ≤ l + 2) hp
    (show 0 ≤ (Cr + 1) * ε by positivity) M Cδ ω hgL hψ hsize
  rw [add_sub_cancel_right, ← mul_assoc] at hmain
  refine le_trans (le_of_eq ?_) hmain
  change ENNReal.ofReal (cellAvg (lowCellsOf n k z) _) = ENNReal.ofReal (cellAvg (lowCellsOf n k z) _)
  congr 2
  funext y
  have hy : cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube (latticePt k z) (k + 2) :=
    (Cells.cube_subset_of_mem hn y.2 (Cells.latticePt_mem_cube n y.1)).trans (chainA_cube_subset _ (by omega))
  have hdom := cube_isDomain (latticePt n (y : Fin d → ℤ)) n
  rw [huc _ (hy.trans hVU) hdom, hvc _ hy hdom]
  congr 2
  have : IsFiniteMeasure (volume.restrict (cube (latticePt n (y : Fin d → ℤ)) n)) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  funext i
  rw [H1Function.sub_grad]
  exact (volumeAverage_sub
    (((u.grad_memL2 i).mono_measure (Measure.restrict_mono (hy.trans hVU) le_rfl)).integrable one_le_two)
    (((v.grad_memL2 i).mono_measure (Measure.restrict_mono hy le_rfl)).integrable one_le_two)).symm

/-- **Localization of the moment in one direction.** On the good events, the root of the average of
`|e · 𝔹 ζ|^p` over the cells of the local cube changes by at most `C ε` times the root of the sum of the
coordinate maximal observables. -/
theorem exists_dir_local_comparison (hd : 2 ≤ d) {cstar Cδ : ℝ} (hcstar : 0 < cstar) (hCδ : 0 < Cδ) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ t →
    ∃ ε₀ δcnt CX γ₀ H : ℝ, 0 < ε₀ ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ → ∀ {h : ℕ}, H ≤ (h : ℝ) →
    ∀ {n l k : ℤ}, n ≤ k → k ≤ l - 5 → ∀ {zQ uJ z : Fin d → ℤ}, z ∈ qiwinlowA_points l k zQ uJ →
    ∀ (ω : ℤ → ShellField d) {p : ℝ}, 1 ≤ p → ∀ e ζ : Vec d, vecNorm e = 1 → vecNorm ζ = 1 →
    let F := ∑ i : Fin d,
      flatObservable (sigmaBar M) Cδ M.nu n (Pi.single i 1) p (l + 2) (lowWindow (k + 5) z) ω
    homogErrorS (1 / 16) 1 (latticePt l zQ) (l + 2) (coeffField M.nu (l + 2) ω) (sigmaBar M (l + 2)) ≤ ε →
    ω ∈ qiwinlowB_localGood M γ ε ε₀ δcnt CX h (l + 2) (lowWindow (k + 5) z) → F ≠ ⊤ →
    dirCellMoment M.nu_pos (k + 2) (latticePt k z) n p (lowCellsOf n k z) e ζ ω ^ (1 / p) ≤
      dirCellMoment M.nu_pos (l + 2) (latticePt l zQ) n p (lowCellsOf n k z) e ζ ω ^ (1 / p) +
        C * ε * F.toReal ^ (1 / p) := by
  obtain ⟨t, C, ht, hC, H⟩ := exists_local_matrix_difference hd hcstar hCδ
  refine ⟨t, C, ht, hC, fun ε hε hεt ↦ ?_⟩
  obtain ⟨ε₀, δcnt, CX, γ₀, H₀, hε₀, hδcnt, hCX, hγ₀, H⟩ := H ε hε hεt
  refine ⟨ε₀, δcnt, CX, γ₀, H₀, hε₀, hδcnt, hCX, hγ₀, ?_⟩
  intro γ M hM hγ hγmax h hh n l k hn hl zQ uJ z hz ω p hp e ζ he hζ F htop hGood hF
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdiff := H M hM hγ hγmax hh hn hl hz ω hp0 ζ hζ htop hGood
  let : Fintype (lowCellsOf n k z) := (lowCellsOf_finite hn z).fintype
  let P (y : lowCellsOf n k z) : Vec d :=
    matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l zQ) (cube (latticePt n y) n) ω) ζ
  let R (y : lowCellsOf n k z) : Vec d :=
    matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) ζ
  have hroot {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hmink := qiwinlowB_average_rpow_le hp (fun y ↦ |vecDot e (R y)| ^ p) (fun y ↦ |vecDot e (P y)| ^ p)
    (fun y ↦ vecNorm (P y - R y) ^ p) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) fun y ↦ by
      rw [hroot (abs_nonneg _), hroot (abs_nonneg _), hroot (vecNorm_nonneg _)]
      have h₁ : vecDot e (P y - R y) = vecDot e (P y) - vecDot e (R y) := by
        simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have h₂ := abs_vecDot_le_vecNorm_mul_vecNorm e (P y - R y)
      rw [he, one_mul, h₁] at h₂
      linarith only [h₂, abs_sub_abs_le_abs_sub (vecDot e (R y)) (vecDot e (P y)),
        abs_sub_comm (vecDot e (R y)) (vecDot e (P y))]
  simp only [← Nat.card_eq_fintype_card, ← finsum_eq_sum_of_fintype] at hmink
  refine hmink.trans (add_le_add le_rfl ?_)
  have h0 : 0 ≤ cellAvg (lowCellsOf n k z) fun y ↦ vecNorm (P y - R y) ^ p :=
    div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have h1 : (cellAvg (lowCellsOf n k z) fun y ↦ vecNorm (P y - R y) ^ p) ≤ (C * ε) ^ p * F.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) hdiff
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by positivity)] at h
  refine (Real.rpow_le_rpow h0 h1 (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, hroot (by positivity)]

end ScalarMultifractal
