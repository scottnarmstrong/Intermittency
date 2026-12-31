module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Exports.ShellSets
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.Near.Cutoff
import IntermittentField.Exponents.Joining.Chain.Event
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Projections.ShellWeights
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.AddSkew
import QuenchedIntermittency.Window.Lower.Main.Tails

/-! # The error of the recentred field

`sections/12-order.tex:511` (Step 8.4, "The resampled test"): with `H = (𝐤_L - 𝐤_m)_{x + □_m}`, the error of
index `1/128` of the field `𝐚_L - H` on `x + □_m`, with the comparator `σ̄_m`, exceeds a fixed `δ > 0` with
probability at most `3 exp (-c γ ^ (-3/4))`, uniformly in the scales `m ≤ L` and in the centre `x`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The field `𝐚_L - (𝐤_L - 𝐤_m)_{x + □_m}`. -/
@[expose] noncomputable def recentredField (M : ABKModel d) (x : Vec d) (m L : ℤ)
    (ω : ℤ → ShellField d) : CoeffField d :=
  fun y ↦ coeffField M.nu L ω y - volumeAverageMat (cube x m) (shellBand ω m L)

/-- The Gaussian tail of the discounted sum of the sizes of the shells above `i` on a cube of scale `i`. -/
private theorem exists_shellPsi_tail (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ABKModel d, M.gamma ≤ 1 / 4 → ∀ (i m : ℤ) (x : Vec d), ∀ t : ℝ, 0 ≤ t →
      M.P.toMeasure {ω | t < exprojShellPsi M.gamma (cube x i) i m ω} ≤
        ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2))) := by
  obtain ⟨c, hc, -, H⟩ := Exports.shellSeries_gaussian_of_diam_le d (Real.sqrt_nonneg (d : ℝ))
  refine ⟨c, hc, fun M hγ i m x t ht ↦ ?_⟩
  obtain ⟨hs, hs1⟩ := exproj_shell_weights i hγ
  obtain ⟨hfin, -, htail⟩ := H M i (cube x i) (fun y hy z hz ↦ vecNorm_sub_le_of_mem_cube x i hy hz) _
    (fun _ ↦ Real.rpow_nonneg three_pos.le _) hs hs1
  refine le_trans (measure_mono_ae ?_) (htail t ht)
  filter_upwards [hfin] with ω hω
  refine fun (h : t < _) ↦ lt_of_lt_of_le h ?_
  have hsub : (Finset.Ioc i m).filter (fun k ↦ i < k) = Finset.Ioc i m :=
    Finset.filter_eq_self.2 fun k hk ↦ (Finset.mem_Ioc.1 hk).1
  rw [exprojShellPsi, ← hsub, ← Finset.subtype_map, Finset.sum_map]
  exact hω.sum_le_tsum _ fun k _ ↦
    mul_nonneg (Real.rpow_nonneg three_pos.le _) (exproj_shellSize_nonneg _ _ _ ω)

/-- **The recentred error is small** outside an event of probability `3 exp (-c γ ^ (-3/4))`. -/
theorem exists_recentred_error_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar δ : ℝ} (hcstar : 0 < cstar)
    (hδ : 0 < δ) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ (x : Vec d) (m L : ℤ), m ≤ L →
      M.P.toMeasure {ω | δ < homogErrorS (1 / 128) 1 x m (recentredField M x m L ω) (sigmaBar M m)} ≤
        ENNReal.ofReal (3 * Real.exp (-(c * γ ^ (-3 / 4 : ℝ)))) := by
  obtain ⟨A, hA, Hadd⟩ := ShellGoodErrors.exists_error_add_centred_le d hd
    (show (0 : ℝ) < 1 / 128 by norm_num) (by norm_num)
  obtain ⟨_, g, -, hg, Hσ⟩ := Root.sigmaBar_root_bounds d hcstar
  obtain ⟨c, hc, Hψ⟩ := exists_shellPsi_tail d
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (δ / (2 * A)) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min one_pos (by positivity)
  obtain ⟨g₁, hg₁, Herr⟩ := Window.qiwinlowB_error_tail_of_index d hcstar hη0
    (show (0 : ℝ) < 1 / 128 by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * (Real.sqrt cstar)⁻¹ := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨min (Real.log 2) c, min g (min g₁ (min (1 / 4) ((η / B) ^ (8 : ℕ)))),
    lt_min (Real.log_pos one_lt_two) hc, by positivity, ?_⟩
  intro γ hγ hle M hM hR x m L hmL
  obtain ⟨rfl, hcs, -⟩ := id hM
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃, hle₄⟩ := hle
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hb := (compare_cube_domain x m).1
  obtain ⟨q, hq⟩ : ∃ q, q = M.gamma ^ (-3 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = M.gamma ^ (-3 / 8 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ Real.rpow_nonneg hγ.le _
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg hγ.le _
  have htq : t ^ 2 = q := by
    rw [ht, hq, ← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; norm_num
  have hsmall : B * (Real.sqrt M.gamma * t) ≤ η := by
    have h1 : Real.sqrt M.gamma * t = M.gamma ^ (1 / 8 : ℝ) := by
      rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_add hγ]; norm_num
    have h2 : M.gamma ^ (1 / 8 : ℝ) ≤ η / B := by
      refine (Real.rpow_le_rpow hγ.le hle₄ (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1]
    exact (le_div_iff₀' hB0).1 h2
  have hsub : {ω | δ < homogErrorS (1 / 128) 1 x m (recentredField M x m L ω) (sigmaBar M m)} ⊆
      {ω | η < homogErrorS (1 / 128) 1 x m (coeffField M.nu m ω) (sigmaBar M m)} ∪
        {ω | t < exprojShellPsi M.gamma (cube x m) m L ω} := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    obtain ⟨hE, hψ⟩ := hn
    refine absurd (show δ < _ from hω) (not_lt.2 ?_)
    have hψ0 := exproj_shellPsi_nonneg M.gamma (cube x m) m L ω
    have hell (l : ℤ) := coeffField_isUniformlyElliptic M.nu_pos l ω hb.isBoundedDomain.isBounded
    have hskew : (skewSize (sigmaBar M m) m (cube x m) (shellBand ω m L)).toReal ≤ η := by
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (exproj_skewSize_discount_le hσ M.gamma hmL hb.isOpen.measurableSet
          hb.isBoundedDomain.isBounded hb.convex ω)).trans ?_
      have h1 : (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (M.gamma * m) ≤ B * Real.sqrt M.gamma :=
        hB ▸ (Hσ M hcs hle₁ m m le_rfl).1
      exact (mul_le_mul h1 hψ hψ0 (by positivity)).trans ((mul_assoc _ _ _).trans_le hsmall)
    have hfield : (fun y ↦ coeffField M.nu m ω y + shellBand ω m L y) = coeffField M.nu L ω :=
      funext fun y ↦ (coeffField_eq_add_shellBand M.nu ω m L y).symm
    have hsk := rootNear_isSkewW2Infty M.nu L m ω hb.convex hb.isBoundedDomain.isBounded
    have hbd : (fun y ↦ coeffField M.nu L ω y - coeffField M.nu m ω y) = shellBand ω m L :=
      funext fun y ↦ by rw [coeffField_eq_add_shellBand M.nu ω m L y, add_sub_cancel_left]
    rw [hbd] at hsk
    have h := (Hadd x m _ hσ (coeffField M.nu m ω) (shellBand ω m L) (hell m)
      (by rw [hfield]; exact hell L) hsk (hE.trans (hη ▸ min_le_left _ _))
      (hskew.trans (hη ▸ min_le_left _ _))).2
    have hf : (fun y ↦ coeffField M.nu m ω y +
        (shellBand ω m L y - volumeAverageMat (cube x m) (shellBand ω m L))) =
        recentredField M x m L ω := funext fun y ↦ by
      rw [recentredField, coeffField_eq_add_shellBand M.nu ω m L y, add_sub_assoc]
    rw [hf] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hE hskew) hA0.le).trans ?_)
    have h3 : η ≤ δ / (2 * A) := hη ▸ min_le_right _ _
    calc A * (η + η) ≤ A * (δ / (2 * A) + δ / (2 * A)) := by gcongr
      _ = δ := by field_simp; ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    (Herr _ hγ hle₂ M hM hR x m) (Hψ M hle₃ m L x t ht0)).trans ?_))
  rw [← hq, htq, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (-(Real.log 2 * q)) ≤ Real.exp (-(min (Real.log 2) c * q)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0))
  have h2 : Real.exp (-(c * q)) ≤ Real.exp (-(min (Real.log 2) c * q)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hq0))
  linarith only [h1, h2]

end QuenchedIntermittency.OrderLocalWindow
