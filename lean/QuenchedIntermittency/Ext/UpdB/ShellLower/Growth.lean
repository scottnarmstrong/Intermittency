module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QuenchedIntermittency.Ext.UpdB.ShellLower.Event
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Growth
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.Errors
import QuenchedIntermittency.Ext.UpdB.ShellLower.Moment
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Cells
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Tilt
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Means

/-! # The probability of growth

Steps D4-D7 of Section 12 of *Quenched intermittency* (`sections/13-bshells.tex:221-284`): a sample of the
event `G_tot` of Step D5 has the properties used in Step D6, so the growth event contains `G_tot`. The change
of measure then bounds its probability under the law of the model. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open QuenchedIntermittency.OrderTiltEvent (scaledField scaledField_apply)
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.ShellTiltLaw
open QuenchedIntermittency.ShellQuadrupole QuenchedIntermittency.QuadrupoleGrowth

namespace QuenchedIntermittency.ShellLower

variable {d : ℕ} [NeZero d]

private theorem rpow_three_halves (L : ℕ) : (L : ℝ) ^ (3 / 2 : ℝ) = L * √L := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' L.cast_nonneg (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- The samples of `G_tot` with the errors (e.bsD.errors) satisfy the hypotheses of Step D6. -/
private theorem goodSample_of_totalGood {M : ABKModel d} {γ : ℝ} (hγM : M.gamma = γ) {F : ℤ → ShellField d}
    {f : ShellField d} {n m : ℤ} (hnm : n ≤ m) {J L : ℕ} {Cs Cf Ce Hu : ℝ}
    (hF : ∀ k ∈ Finset.Icc (n - 3 * L - 10) m, F k = scaledField M.gamma k 0 f)
    {ω : ℤ → ShellField d}
    (hω : ω ∈ totalGood M F J L Hu (Cs * √L) (Cf * √(J * L * γ)) n m)
    (herr : ∀ r, n - 3 * L - 10 ≤ r → r ≤ m →
      homogErrorS (1 / 64) 1 0 r (coeffField M.nu r ω) (sigmaBar M r) ≤
        Ce * (L : ℝ) ^ (3 / 2 : ℝ) * √γ ∧
      homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω)
        (sigmaBar M (r - 3 * L - 3)) ≤ Ce * √(L * γ))
    (htilde : ∀ r, n ≤ r → r ≤ m →
      homogErrorS (1 / 64) 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤
        Ce * (L : ℝ) ^ (3 / 2 : ℝ) * √γ) :
    GoodSample M ω (fun x ↦ f x) γ n m L J Cs Cf Ce := by
  simp only [rpow_three_halves, mul_assoc Ce] at herr htilde
  obtain ⟨h1, -, -, h4, h5⟩ := hω
  refine ⟨h1, fun k hk hkm ↦ hγM ▸ h4 k (by omega) hkm, fun r hr hrm a ψ hψ l hl ↦ ?_,
    fun r hr hrm ↦ (herr r (by omega) hrm).2, htilde, (herr m (by omega) le_rfl).1⟩
  refine h5 r hr hrm a l hl ψ ?_
  have he (x : Vec d) : ∑ k ∈ Finset.Ioc (r - 3 * (L : ℤ) - 3) r, (ω k x - F k x) =
      fluctuation ω (fun x ↦ f x) γ (r - 3 * L - 3) r x := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioc] at hk
    rw [hF k (Finset.mem_Icc.2 ⟨by omega, by omega⟩), scaledField_apply, sub_zero, hγM]
  unfold IsFluctuation
  simp only [he]
  exact hψ

/-- The smallness required in Step D5 follows from that of `L² 3^{6L} √γ`. -/
private theorem smallness_le {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    (3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * √γ ≤
      (L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (3 : ℝ) ^ (2 * (1 / 64) * L : ℝ) ≤ (3 : ℝ) ^ (6 * L) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith only [hL1]
  have h2 : (L : ℝ) ^ (3 / 2 : ℝ) ≤ (L : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  rw [mul_comm ((L : ℝ) ^ 2)]
  gcongr

/-- **Growth with a probability bound.** The constants `c_g`, `K`, `L_min`, `c_w` and `N_L` depend only
on `d`, `c_*` and `σ_*`; the threshold `γ₁` depends also on `κ` and the molecular constant. For every
law with `σ₀² ≥ σ_*²` and every `N ≥ N_L`, the growth event (e.bsD.growth) has probability at least
`exp (-K 3^{dL} (N + 3L + 11) - 2 (N + 10 L))`. -/
theorem exists_prob_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (σs : ℝ) (hσs : 0 < σs) :
    ∃ cg K : ℝ, 0 < cg ∧ 0 < K ∧ ∃ Lmin : ℕ, ∃ cw : ℝ, 0 < cw ∧ ∃ NL : ℕ → ℕ, (∀ L, 4 ≤ NL L) ∧
    ∀ κ : ℝ, 2 / 3 < κ → ∀ Cmol : ℝ, 1 ≤ Cmol → ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      σs ^ 2 ≤ integratedCovariance ρ hρ →
      ∀ L : ℕ, Lmin ≤ L → (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ →
      ∀ (n : ℤ) (N : ℕ), NL L ≤ N →
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ENNReal.ofReal (Real.exp (-growthCost d K L N)) ≤
        M.P.toMeasure (growthEvent M n N (growthThreshold cg γ L (NL L) N)) := by
  obtain ⟨Cu, Cs, Cf, C₅, C₆, γ₀, L₁, -, hCs, hCf, hC₅, hC₆, hγ₀, -, -, hD5⟩ :=
    ShellGoodErrors.exists_goodEvent_errors d hd hcstar.1
  obtain ⟨β, hβ, hβ4, r₀, -, J, hJ, Lmin, hLmin, cg, hcg, cw, hcw, -, NL, hNL, hD6⟩ :=
    exists_growth d hd cstar hcstar σs hσs Cs Cf C₅ C₆ (by linarith) (by linarith) (by linarith)
  obtain ⟨_, -, hmean⟩ := exists_stackMean
  have hD : (0 : ℝ) < spacing d := spacing_pos d
  have hK := momentConst_pos
  refine ⟨cg, 8 * momentConst * β ^ 2 * ((spacing d : ℝ) ^ d)⁻¹, hcg, by positivity, max Lmin L₁, cw,
    hcw, NL, hNL, fun κ hκ Cmol hCmol ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hγ₁', hD6⟩ := hD6 κ hκ Cmol
  refine ⟨min γ₁ γ₀, lt_min hγ₁ hγ₀, (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hγle M hM hRot ρ hρ hσ L hL hLγ n N hN hmol
  obtain ⟨⟨hs1, hs2⟩, hgrow⟩ := hD6 γ hγ (hγle.trans (min_le_left _ _)) M hM hRot hσ L
    ((le_max_left _ _).trans hL) hLγ
  obtain ⟨Z, hZ, hcard⟩ := exists_shellSites d r₀ L
  have hA (z : Fin d → ℤ) (_ : z ∈ Z) :=
    isTiltMatrix_angularMatrix (vecNorm_normalize_le (site z))
  have hβ2 : β ≤ 1 / 2 := by linarith
  have hs : PointRangeDependence M := hM.2.2
  obtain ⟨f, F, hf, -, -, hF, -, -, -, hFm⟩ :=
    hmean d M hs Z _ hA β hβ.le hβ2 (Finset.Icc (n - 3 * L - 10) (n + N))
  have hL1 : 1 ≤ L := by have := (le_max_left _ _).trans hL; omega
  obtain ⟨-, hprob, herr⟩ := hD5 M γ hM hRot (hγle.trans (min_le_right _ _)) Z _ hA β hβ.le hβ2 J L
    (by omega) ((le_max_right _ _).trans hL) (fun z hz ↦ ((hZ z).1 hz).trans Set.sdiff_subset)
    (hs2.trans (by norm_num))
    ((mul_le_mul_of_nonneg_left (smallness_le hL1 γ) (by linarith)).trans hs1)
    n (n + N) N rfl F fun k x a b ↦ (hFm k x a b).2
  have := isProbabilityMeasure_stackTilt hs hA hβ.le hβ2 (Finset.Icc (n - 3 * (L : ℤ) - 10) (n + N))
  refine prob_growthEvent_ge (stackTilt_absolutelyContinuous M β Z _ _)
    (hprob.trans (measureReal_mono fun ω hω ↦ ?_)) ?_
  · exact hgrow Z hZ (fun x ↦ f x) hf n N hN (by rwa [max_eq_right hCmol]) ω
      (goodSample_of_totalGood hM.1 (by omega) hF hω (herr ω hω).1 (herr ω hω).2.1)
  · refine (lintegral_rnDeriv_stackTilt_sq_le_of_card hs hA hβ.le hβ2 hcard (by omega)).trans_eq ?_
    congr 2
    push_cast
    ring

end QuenchedIntermittency.ShellLower
