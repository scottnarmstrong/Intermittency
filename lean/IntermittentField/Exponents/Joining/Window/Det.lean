module

public import IntermittentField.Exponents.Joining.Chain.Event
public import IntermittentField.Exponents.Joining.Chain.Chain
public import IntermittentField.Exponents.Joining.Window.Pair
public import AnomalousScaling.Weighted.Defs.Observables
import IntermittentField.Exponents.Maximal.Homogeneity
import IntermittentField.Exponents.Maximal.Geometry
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Weighted.Defs.Homogeneity

/-!
# Joining, Step 1: the pointwise window bound (08:211–218)

For `ω, ω'` whose coefficient fields agree off `Q_*`, and a bound `Z` for the three variables `Z` of the event `𝖤`, (M1) for
`u^ν_0[ξ](ω)` on `W_w` and (e.ex.chain) give
`𝒞_w(∇u) ≤ (C Z^5 3^{(d+γ)g/2} M(U_*;v))^p S^♭_w(ω)` (`exjwin_det`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A cube is contained in the cube of the same centre and a larger scale. -/
theorem exjwin_cube_mono (x : Vec d) {k l : ℤ} (h : k ≤ l) : cube x k ⊆ cube x l :=
  chainA_cube_subset x h

omit [NeZero d] in
/-- The normalized oscillation only sees the a.e. class of the function. -/
theorem exjwin_osc_congr {W : Set (Vec d)} (l : ℤ) {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict W] g) : cubeOscillation W l f = cubeOscillation W l g := by
  have hav : volumeAverage W f = volumeAverage W g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold cubeOscillation
  rw [hav]
  congr 1
  generalize volumeAverage W g = A
  have hint : ∫ y in W, (f y - A) ^ 2 ∂volume = ∫ y in W, (g y - A) ^ 2 ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [hy]
  simp only [normalizedL2On, volumeAverage, hint]

theorem exjwin_det (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (jd : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (Cδ : ℝ) {n : ℤ} {e' : Vec d}, e' ≠ 0 → ∀ {p : ℝ}, 0 < p → ∀ (w : Window d), w.rot = 1 →
      ∀ (x₀ : Vec d) (g : ℤ), 0 ≤ g → n + 2 ≤ w.scale → w.scale ≤ 0 →
      w.carrier ⊆ cube x₀ (w.scale + g + jd) → cube x₀ (w.scale + g + jd + 4) ⊆ cube 0 0 →
      ∀ ω ω' : ℤ → ShellField d,
      (∀ x, x ∉ cube x₀ (w.scale + g + jd) → coeffField M.nu 0 ω x = coeffField M.nu 0 ω' x) →
      ∀ (ξ : Vec d) (Zb : ℝ),
      exjZ M (N := 0) (fun _ ↦ w.centre) w.scale ω ≤ Zb →
      exjZ M (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ (w.scale + g + jd) (exjIdx j))
        (w.scale + g + jd - 2) ω ≤ Zb →
      exjZ M (N := 0) (fun _ ↦ x₀) (w.scale + g + jd + 4) ω' ≤ Zb →
      ENNReal.ofReal (windowCellMoment n e' p w (solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ≤
        ENNReal.ofReal (C * Zb ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2)) ^ p *
          ENNReal.ofReal (cubeOscillation (cube x₀ (w.scale + g + jd + 4)) (w.scale + g + jd + 4)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω')
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω' (cube_isDomain 0 0).2.1) ξ 0)) ^ p *
          flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w ω := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exjchain_chain d hd cstar hcstar jd
  refine ⟨C, γ₀, hC, hγ₀, fun γ hγ hle M hM hrot Cδ n e' he' p hp w hw x₀ g hg hn hs hWQ hUD ω ω' hag ξ Zb
    hZ₁ hZ₂ hZ₃ ↦ ?_⟩
  set L := w.scale with hL
  have hD : IsOpenBoundedConvexDomain (cube (0 : Vec d) 0) := by
    have := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (0 : Vec d) 0
    rwa [compare_rotCube_one] at this
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain (d := d) 0 0).2.1
  have ha' := coeffField_isUniformlyElliptic M.nu_pos 0 ω' (cube_isDomain (d := d) 0 0).2.1
  obtain ⟨u, v, hu, hv, hw', hufun, hugrad, hvfun⟩ :=
    exjwin_pair (coeffField M.nu 0 ω) (coeffField M.nu 0 ω') ha ha' ξ
  have hcar : w.carrier = cube w.centre L := exmax_carrier_of_rot_one hw
  have hWQ' : rotCube (1 : Mat d) w.centre L ⊆ cube x₀ (L + g + jd) := by
    rw [compare_rotCube_one, ← hcar]
    exact hWQ
  have hsub : w.carrier ⊆ cube 0 0 := hWQ.trans ((exjwin_cube_mono x₀ (by omega)).trans hUD)
  have hch := H γ hγ hle M hM hrot (cube 0 0) hD w.centre x₀ L g hg hWQ' hUD M.nu M.nu_pos
    (coeffField M.nu 0 ω) (coeffField M.nu 0 ω') ha ha'
    (Filter.Eventually.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω p)
    (Filter.Eventually.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu 0 ω' p)
    (Filter.Eventually.of_forall fun p hp ↦ hag p hp) u v hu hv hw'
    (exjH ω w.centre L) (exjH ω (exreplCentre x₀ (L + g + jd) (exjIdx 0)) (L + g + jd - 2))
    (exjH ω' x₀ (L + g + jd + 4)) (exjH_skew _ _ _) (exjH_skew _ _ _) (exjH_skew _ _ _) Zb
    ((exjZ_ge M (N := 0) (fun _ ↦ w.centre) L ω 0).trans hZ₁)
    (fun k hk ↦ by
      obtain ⟨j, rfl⟩ := exjIdx_surj hk
      exact (exjZ_ge M (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ (L + g + jd) (exjIdx j))
        (L + g + jd - 2) ω j).trans hZ₂)
    ((exjZ_ge M (N := 0) (fun _ ↦ x₀) (L + g + jd + 4) ω' 0).trans hZ₃)
  have hdom := isDomain_window w
  have hres := isDivFormWeakSolutionOn_restrict hdom.1 hsub hu
  have hM1 := exmax_M1 M Cδ (l' := 0) (top := 0) (w := w) hn hs le_rfl he' hp ω (u.restrict hdom.1 hsub) hres
  rw [← windowCellMoment_congr_ae hn e' p
    (show u.grad =ᵐ[volume.restrict w.carrier] solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField M.nu 0 ω) _ ξ 0 from ae_restrict_of_ae_restrict_of_subset hsub hugrad)]
  refine hM1.trans (mul_le_mul' ?_ le_rfl)
  have hosc : cubeOscillation w.carrier L u.toFun ≤ C * Zb ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2) *
      cubeOscillation (cube x₀ (L + g + jd + 4)) (L + g + jd + 4) (TwoLevel.solutionFun (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω') ha' ξ 0) := by
    rw [hcar, ← compare_rotCube_one]
    refine hch.trans (le_of_eq ?_)
    rw [compare_rotCube_one, exjwin_osc_congr _ (ae_restrict_of_ae_restrict_of_subset hUD hvfun)]
  have hZ1 : 1 ≤ Zb :=
    le_trans (le_add_of_nonneg_right (homogErrorS_nonneg (d := d) (s := 1 / 32) (R := 1) (x := w.centre)
      (l := L) (a := fun y ↦ coeffField M.nu 0 ω y - exjH ω w.centre L) (σ := sigmaBar M L)
      (by norm_num) ..)) ((exjZ_ge M (N := 0) (fun _ ↦ w.centre) L ω 0).trans hZ₁)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hosc) hp.le

end IntermittentField
