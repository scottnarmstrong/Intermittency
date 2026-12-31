module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Levels.OneParent.LowerCell
public import ScalarMultifractal.Levels.OneParent.Truncate
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.RegAB.Skew
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.TransferB.BadPrelim
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.BandSize
import ScalarMultifractal.Levels.Surfaces.PathError
import ScalarMultifractal.Thin.Block.Shells

/-!
# From the cutoff `l̄` to the cutoff `0`

Source: `sections/07-levels.tex:118` (Step 4 of the proof of Proposition 7.5). On the event `S_I` the top conditions
of the cells of scale at most `v` near the surfaces pass from the cutoffs up to `l̄` to all cutoffs up to `0`, with a
doubled tolerance in (T1) and a doubled threshold in (T2).
-/

public section

open LagrangianIntermittency (truncateShells)
open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open QuenchedIntermittency ScalarMultifractal.Levels.Surfaces ScalarMultifractal.Viscous
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

variable [NeZero d]

/-- (T2) at the tops `l̄` and `0` differ by at most `1/2`. -/
theorem eventually_lowSkewTop_le (d : ℕ) (hd : 2 ≤ d) : ∀ᶠ m : ℕ in atTop, ∀ (M : ABKModel d),
    M.gamma ≤ 1 / 2 → ∀ (c : Vec d) (ω : ℤ → ShellField d), ω ∈ shellEvent M.gamma c m → Cutoff.LowerTailGood ω →
    ∀ (l : ℤ) (zQ : Fin d → ℤ), l + 2 ≤ boxScale d m → cube (latticePt l zQ) (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) →
      lowSkewTop M ω 0 l zQ ≤ lowSkewTop M ω (testCutoff d m) l zQ + ENNReal.ofReal (1 / 2) ∧
      lowSkewTop M ω (testCutoff d m) l zQ ≤ lowSkewTop M ω 0 l zQ + ENNReal.ofReal (1 / 2) := by
  have hd1 : 1 ≤ d := by omega
  filter_upwards [eventually_mul_rpow_le d ((d : ℝ) ^ (3 / 2 : ℝ) * 30) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with m hsmall M hγ c ω hω hgood l zQ hl hx
  set lb := testCutoff d m
  set U := cube (latticePt l zQ) (l + 2)
  have hlb : l + 2 ≤ lb := hl.trans (boxScale_le d m)
  have hU := cube_isDomain (latticePt l zQ) (l + 2)
  have hσ : (0 : ℝ) < (3 : ℝ) ^ (M.gamma * ((l + 2 : ℤ) : ℝ)) := by positivity
  have hsize := toReal_skewSize_le_of_mem_shellEvent hγ hd1 hω hgood (y := latticePt l zQ) (i := l + 2)
    hlb hx M.nu hσ (B := 1) (by rw [Real.rpow_neg (by norm_num), one_mul])
  have hband : (fun x ↦ coeffField M.nu 0 ω x - coeffField M.nu lb ω x) = shellBand ω lb 0 := funext fun x ↦ by
    rw [coeffField_eq_add_shellBand M.nu ω lb 0 x, add_sub_cancel_left]
  rw [hband] at hsize
  have hfin : skewSize ((3 : ℝ) ^ (M.gamma * ((l + 2 : ℤ) : ℝ))) (l + 2) U (shellBand ω lb 0) ≠ ⊤ := by
    have h := skewSize_shellBand_le (σ := 1) one_pos M.shellPrefix.gamma_pos.le (i := lb) (l := 0)
      (by have := testCutoff_add_two_le hd1 m; omega) hU.1 hU.2.1 ω
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h))
      (AnomalousScaling.Prelim.regSkewSize_le_of_subset hσ one_pos subset_rfl hlb)
  have hb : ENNReal.ofReal ((d : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (-M.gamma * ((l + 2 : ℤ) : ℝ))) *
      skewSize 1 (l + 2) U (shellBand ω lb 0) ≤ ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_mul (by positivity), neg_mul, Real.rpow_neg (by norm_num), mul_assoc, ← skewSize_eq_inv_mul,
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsize (by positivity)).trans ?_)
    have h1 := hsmall (l + 2) hl
    have h2 : (3 : ℝ) ^ (-((lb - (l + 2) : ℤ) : ℝ) / 8) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : (0 : ℝ) ≤ ((lb - (l + 2) : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hlb
      linarith)
    calc _ = (d : ℝ) ^ (3 / 2 : ℝ) * 30 * m * (3 : ℝ) ^ (-(((lb : ℝ) - (l + 2 : ℤ)) / 2)) := by ring
      _ ≤ _ := h1
      _ ≤ _ := by linarith
  have key {K₁ K₂ K₃ : Vec d → Mat d} (h1 : ContDiff ℝ 2 K₂) (h2 : ContDiff ℝ 2 K₃) (h : ∀ x, K₁ x = K₂ x + K₃ x)
      (hs : skewSize 1 (l + 2) U K₃ = skewSize 1 (l + 2) U (shellBand ω lb 0)) :
      ENNReal.ofReal ((d : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (-M.gamma * ((l + 2 : ℤ) : ℝ))) * skewSize 1 (l + 2) U K₁ ≤
        ENNReal.ofReal ((d : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (-M.gamma * ((l + 2 : ℤ) : ℝ))) * skewSize 1 (l + 2) U K₂ +
          ENNReal.ofReal (1 / 2) := by
    rw [funext h]
    refine (mul_le_mul_right (Thin.Block.skewSize_add_le h1 h2) _).trans ?_
    rw [mul_add, hs]
    exact add_le_add le_rfl hb
  constructor
  · refine key (Thin.Block.contDiff_band ω (l + 2) lb) (Thin.Block.contDiff_band ω lb 0) (fun x ↦ ?_) rfl
    simp only [shellBand]
    abel
  · refine key (Thin.Block.contDiff_band ω (l + 2) 0) (Thin.Block.contDiff_band ω lb 0).neg (fun x ↦ ?_)
      (QuenchedIntermittency.ShellGoodErrors.skewSize_neg 1 (l + 2) U (shellBand ω lb 0))
    simp only [shellBand]
    abel

/-- **The top conditions at the cutoff `0`.** On `S_I` the top conditions with the top `l̄`, the tolerance `ε₂/2` and the
threshold `γ^{-1/8}/2` imply (T1) and (T2) with the top `0`, for the environment without the shells of positive index. -/
theorem exists_top_of_localTop (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ 1 / 4 → ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ (c : Vec d) (ω : ℤ → ShellField d), ω ∈ shellEvent γ c m → Cutoff.LowerTailGood ω →
      ∀ (b : ℕ) (l : ℤ) (zQ : Fin d → ℤ), l + 2 + b ≤ boxScale d m →
        cube (latticePt l zQ) (testCutoff d m + 2) ⊆ cube c (4 - (m : ℤ)) →
        LocalTop M ω (ε₂ / 2) (γ ^ (-(1 / 8 : ℝ)) / 2) b (testCutoff d m) l zQ →
          LowTopErrors M (truncateShells 0 ω) ε₂ b l zQ ∧ LowTopSkew M (truncateShells 0 ω) 0 l zQ := by
  obtain ⟨γ₁, hγ₁, H⟩ := exists_pathError_zero_le d hd hc
  have hd1 : 1 ≤ d := by omega
  refine ⟨min γ₁ (1 / 2), by positivity, fun ε₂ hε hε' ↦ ?_⟩
  filter_upwards [H ε₂ hε hε', eventually_lowSkewTop_le d hd] with m H1 H2 γ M hM hγ c ω hω hgood b l zQ hl hx ht
  obtain rfl : M.gamma = γ := hM.1
  have hv := boxScale_le d m
  have hlb0 : testCutoff d m ≤ 0 := by have := testCutoff_add_two_le hd1 m; omega
  have hcut (i j : ℤ) : (fun x ↦ coeffField M.nu i (truncateShells j ω) x) = fun x ↦ coeffField M.nu (min i j) ω x :=
    funext (coeffField_truncateShells M hgood i j)
  have hpath (x : Vec d) (r m' j : ℤ) (hr : r ≤ j) : pathError M.nu (sigmaBar M) ∅ 1 (truncateShells j ω) x r m' =
      pathError M.nu (sigmaBar M) ∅ 1 ω x r (min m' j) := by
    simp only [pathError, coeffField_truncateShells M hgood, min_eq_left hr]
  refine ⟨fun r hr m' hrm ↦ ?_, ?_⟩
  · have hr' := Finset.mem_Icc.1 hr
    rw [hpath _ _ _ _ (by omega)]
    rcases le_total (min m' 0) (testCutoff d m) with h | h
    · linarith [ht.1 r hr (min m' 0) (by omega) h]
    · have h1 := H1 M hM.2.1 (hγ.trans (min_le_left _ _)) c (truncateShells (min m' 0) ω) (truncateShells_mem_shellEvent hω _)
        (lowerTailGood_truncateShells hgood _) (latticePt l zQ) hx r (by omega) (by
          rw [hpath _ _ _ _ (by omega), min_eq_left h]
          exact ht.1 r hr _ (by omega) le_rfl)
      rwa [hpath _ _ _ _ (by omega), min_eq_right (min_le_right _ _)] at h1
  · have h1 := (H2 M (hγ.trans (min_le_right _ _)) c ω hω hgood l zQ (by omega) hx).1
    have e : lowSkewTop M (truncateShells 0 ω) 0 l zQ = lowSkewTop M ω 0 l zQ := by
      have h (i j : ℤ) (x : Vec d) (hi : i ≤ 0) (hj : j ≤ 0) : cutoffSum i (truncateShells 0 ω) x - cutoffSum j (truncateShells 0 ω) x =
          cutoffSum i ω x - cutoffSum j ω x := by
        have h1 := coeffField_eq_add_shellBand M.nu (truncateShells 0 ω) j i x
        rw [coeffField_truncateShells M hgood, coeffField_truncateShells M hgood, min_eq_left hi, min_eq_left hj,
          coeffField_eq_add_shellBand M.nu ω j i x] at h1
        exact (add_left_cancel h1).symm
      simp only [lowSkewTop, h 0 (l + 2) _ le_rfl (by omega)]
    rw [LowTopSkew, e]
    refine h1.trans ((add_le_add ht.2 le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (half_pos (Real.rpow_pos_of_pos M.shellPrefix.gamma_pos _)).le (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 1 ≤ M.gamma ^ (-(1 / 8 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos M.shellPrefix.gamma_pos
      ((hγ.trans (min_le_right _ _)).trans (by norm_num)) (by norm_num)
    linarith

end ScalarMultifractal.Levels.OneParent
