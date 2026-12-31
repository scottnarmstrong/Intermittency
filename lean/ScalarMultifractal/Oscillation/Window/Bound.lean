module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cubeAverage
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Exponents.Joining.WindowB.Pw
public import ScalarMultifractal.Oscillation.Window.Cell
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.Weighted.Defs.Homogeneity
import IntermittentField.Exponents.Conventions.FaceLe.Entry
import IntermittentField.Exponents.Joining.Window.Pair
import IntermittentField.Exponents.Maximal.Homogeneity

/-!
# The pointwise bounds of the largest cell gradient at positive viscosity

`sections/06-pressure.tex:119` (proof of Proposition 6.5(a), Step 2), at a fixed `ν > 0`. For a cell `I` of scale `-m`
in `D = □_0` with window `w`, `W = 9 I`, and `L_j(I) = max |𝔹^{(0,ν)}_Q ξ|` over `Q ∈ 𝒞_{-m-j}(I)`:

* `L_j(I) ≤ C 3^{m+j}` (`cellMax_le_face`, *The intermittent field* (11.4));
* `L_j(I)^p ≤ C^p 3^{djp/t} M(W; u^ν)^p (∑_a S^♭_{w,a}(t; n))^{p/t}` for `0 < p` and `1 ≤ t`
  (`cellMax_rpow_le_flat`, *The intermittent field* (M1) at the order `t`);
* off the event of the three variables `Z`, for two shell sequences whose fields agree off `Q_*`,
  `L_j(I)^p ≤ (C Z^5 3^{(d+γ)g/2})^p 3^{djp/t} (∑_a S^♭_{w,a}(t; n))^{p/t} M(U_*; v)^p` (`exists_cellMax_rpow_le_chain`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Window

variable {d : ℕ}

/-- `L_j(I)^p ≤ (d 3^{dj/t})^p (∑_a X_a)^{p/t}` if the cell moments of order `t` of the window are at most `X_a`. -/
private theorem cellMax_rpow_le_of_moment_le [NeZero d] (m j : ℕ) (y : Fin d → ℤ) (G : Vec d → Vec d) {p t : ℝ}
    (hp : 0 < p) (ht : 1 ≤ t) {A : ℝ≥0∞} {X : Fin d → ℝ≥0∞}
    (h : ∀ a, ENNReal.ofReal (windowCellMoment (-((m : ℤ) + j)) (Pi.single a 1) t (cellWindow m y) G) ≤ A ^ t * X a) :
    cellMax y (-(m : ℤ)) (-((m : ℤ) + j)) (fun c ↦ volumeAverageVec (cube c (-((m : ℤ) + j))) G) ^ p ≤
      ENNReal.ofReal ((d : ℝ) ^ p * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) * A ^ p * (∑ a, X a) ^ (p / t) := by
  have ht0 : 0 < t := by linarith
  have hq : 0 ≤ p / t := by positivity
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have h1 := (cellMax_rpow_le_sum_windowCellMoment m j y G ht).trans
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ h a))
  rw [← Finset.mul_sum] at h1
  have h2 := ENNReal.rpow_le_rpow h1 hq
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ ht0.ne', ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul, mul_div_cancel₀ _ ht0.ne', ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq] at h2
  refine h2.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hd ?_) (le_of_eq ?_) (by positivity) (by positivity)
  · rw [mul_div_assoc', div_le_iff₀ ht0]
    linarith only [hp]
  · congr 1
    push_cast
    ring

/-- **The crude bound (11.4).** `L_j(I) ≤ d (1 + 2d) 3^{m+j}` for a cell `I` in `D` and `|ξ| = 1`. -/
theorem cellMax_le_face [NeZero d] {ν : ℝ} (hν : 0 < ν) (m j : ℕ) {y : Fin d → ℤ}
    (hy : cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ cube 0 0) {ξ : Vec d} (hξ : vecNorm ξ = 1)
    (ω : ℤ → ShellField d) :
    cellMax y (-(m : ℤ)) (-((m : ℤ) + j)) (fun c ↦ cubeAverage hν 0 0 ω (cube c (-((m : ℤ) + j))) ξ) ≤
      ENNReal.ofReal ((d : ℝ) * (1 + 2 * d) * 3 ^ (m + j)) := by
  refine iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  set c := latticePt (-(m : ℤ)) y + latticePt (-((m : ℤ) + j)) z with hc
  have hcD : cube c (-((m : ℤ) + j)) ⊆ openCubeSet (originCube d 0) := by
    rw [← cube_zero_eq]
    exact ((cube_cellPartition (by omega) _).2.1 z hz).trans hy
  have hcoord : ∀ i, |ξ i| ≤ 1 := fun i ↦
    (PiLp.norm_apply_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) i).trans (le_of_eq hξ)
  have hsum : ∑ i, |ξ i| ≤ d := (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
  have h3 : (1 : ℝ) ≤ 3 ^ (m + j) := one_le_pow₀ (by norm_num)
  have e : (3 : ℝ) ^ (-((m : ℤ) + j)) = (3 ^ (m + j))⁻¹ := by
    rw [zpow_neg]; exact_mod_cast rfl
  refine (TwoLevel.chain_vecNorm_le_sum _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (1 + 2 * (d : ℝ)) * 3 ^ (m + j)) fun i _ ↦ ?_).trans_eq (by simp; ring))
  have h := exconv_cubeAverage_sub_le hν (by omega : -((m : ℤ) + j) ≤ 0) ω hcD ξ i
  rw [e, zpow_zero, mul_one, div_inv_eq_mul] at h
  have h4 := abs_sub_abs_le_abs_sub (cubeAverage hν 0 0 ω (cube c (-((m : ℤ) + j))) ξ i) (ξ i)
  have h5 := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans h3)
  linarith only [h, h4, h5, h3, hcoord i]

/-- **(M1) at the order `t`.** `L_j(I)^p ≤ d^p 3^{djp/t} M(W; u^ν)^p (∑_a S^♭_{w,a}(t; n))^{p/t}`, `n = -m-j`,
`W = 9 I ⊆ D`, with `S^♭_{w,a}` the flat observable (top `0`) of order `t` for the coordinate vector `e_a`. -/
theorem cellMax_rpow_le_flat [NeZero d] (M : ABKModel d) (Cδ : ℝ) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) {y : Fin d → ℤ}
    (hy : (cellWindow m y).carrier ⊆ cube 0 0) {p t : ℝ} (hp : 0 < p) (ht : 1 ≤ t) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    cellMax y (-(m : ℤ)) (-((m : ℤ) + j)) (fun c ↦ cubeAverage M.nu_pos 0 0 ω (cube c (-((m : ℤ) + j))) ξ) ^ p ≤
      ENNReal.ofReal ((d : ℝ) ^ p * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) *
        ENNReal.ofReal (cubeOscillation (cellWindow m y).carrier (2 - m)
          (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
            (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p *
        (∑ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0
          (cellWindow m y) ω) ^ (p / t) := by
  have ha := coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain (d := d) 0 0).2.1
  obtain ⟨u, -, hu, -, -, hfun, hgrad, -⟩ := exjwin_pair _ _ ha ha ξ
  have hdom := isDomain_window (cellWindow m y)
  have hn : -((m : ℤ) + j) + 2 ≤ (cellWindow m y).scale := by simp only [cellWindow]; omega
  have hs : (cellWindow m y).scale ≤ 0 := by simp only [cellWindow]; omega
  refine cellMax_rpow_le_of_moment_le m j y _ hp ht fun a ↦ ?_
  have hM1 := exmax_M1 M Cδ (l' := 0) (top := 0) hn hs le_rfl (e' := Pi.single a 1) (by simp) (by linarith) ω
    (u.restrict hdom.1 hy) (isDivFormWeakSolutionOn_restrict hdom.1 hy hu)
  rw [← windowCellMoment_congr_ae hn _ t (ae_restrict_of_ae_restrict_of_subset hy hgrad)]
  refine hM1.trans_eq ?_
  rw [← exjwin_osc_congr _ (ae_restrict_of_ae_restrict_of_subset hy hfun)]
  rfl

/-- **The pointwise bound of Step 2**: `cellMax_rpow_le_flat` with the chain
`M(W; u^ν) ≤ C Z^5 3^{(d+γ)g/2} M(U_*; v)` of *The intermittent field* (`exjwin_pw`), `v` the solution for the shells
`ω'`, whose coefficient field agrees with that of `ω` off `Q_* = x₀ + □_{l+g+j_d}`, `l = 2 - m`, and `Z_b` a bound of
the three variables `Z` of *The intermittent field* (11.9). The constant depends on `d`, `c_*` and `j_d`. -/
theorem exists_cellMax_rpow_le_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (Cδ Zb : ℝ) {m : ℕ}, 2 ≤ m → ∀ (j : ℕ) {p t : ℝ}, 0 < p → 1 ≤ t → ∀ (y : Fin d → ℤ) (x₀ : Vec d) (g : ℤ),
      0 ≤ g → (cellWindow m y).carrier ⊆ cube x₀ (2 - (m : ℤ) + g + jd) →
      cube x₀ (2 - (m : ℤ) + g + jd + 4) ⊆ cube 0 0 → ∀ ω ω' : ℤ → ShellField d,
      (∀ x, x ∉ cube x₀ (2 - (m : ℤ) + g + jd) → coeffField M.nu 0 ω x = coeffField M.nu 0 ω' x) → ∀ ξ : Vec d,
      exjZ M (N := 0) (fun _ ↦ latticePt (-(m : ℤ)) y) (2 - m) ω ≤ Zb →
      exjZ M (fun i : Fin (exjN d + 1) ↦ exreplCentre x₀ (2 - (m : ℤ) + g + jd) (exjIdx i))
        (2 - (m : ℤ) + g + jd - 2) ω ≤ Zb →
      exjZ M (N := 0) (fun _ ↦ x₀) (2 - (m : ℤ) + g + jd + 4) ω' ≤ Zb →
      cellMax y (-(m : ℤ)) (-((m : ℤ) + j)) (fun c ↦ cubeAverage M.nu_pos 0 0 ω (cube c (-((m : ℤ) + j))) ξ) ^ p ≤
        ENNReal.ofReal ((d : ℝ) ^ p * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) *
          ENNReal.ofReal (C * Zb ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2)) ^ p *
          ((∑ a : Fin d, flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0
            (cellWindow m y) ω) ^ (p / t) *
          ENNReal.ofReal (cubeOscillation (cube x₀ (2 - (m : ℤ) + g + jd + 4)) (2 - (m : ℤ) + g + jd + 4)
            (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω')
              (coeffField_isUniformlyElliptic M.nu_pos 0 ω' (cube_isDomain 0 0).2.1) ξ 0)) ^ p) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exjwin_pw d hd cstar hcstar jd
  refine ⟨C, γ₀, hC, hγ₀, fun γ hγ hle M hM hrot Cδ Zb m hm j p t hp ht y x₀ g hg hW hU ω ω' hag ξ h1 h2 h3 ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  set O := ENNReal.ofReal (cubeOscillation (cube x₀ (2 - (m : ℤ) + g + jd + 4)) (2 - (m : ℤ) + g + jd + 4)
    (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω')
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω' (cube_isDomain 0 0).2.1) ξ 0)) with hO
  have hn : -((m : ℤ) + j) + 2 ≤ 2 - (m : ℤ) := by omega
  have hs : 2 - (m : ℤ) ≤ 0 := by omega
  have key := cellMax_rpow_le_of_moment_le m j y (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) hp ht
    (A := ENNReal.ofReal (C * Zb ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2)) * O)
    (X := fun a ↦ flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0 (cellWindow m y) ω)
    fun a ↦ by
      refine (H γ hγ hle M hM hrot Cδ Zb (L := 2 - (m : ℤ)) (e' := Pi.single a 1) (by simp) ht0 (cellWindow m y) rfl rfl
        x₀ g hg hn hs hW hU ω ω' hag ξ h1 h2 h3).trans_eq ?_
      rw [← hO, ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
      ring
  refine key.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  ring

end ScalarMultifractal.Oscillation.Window
