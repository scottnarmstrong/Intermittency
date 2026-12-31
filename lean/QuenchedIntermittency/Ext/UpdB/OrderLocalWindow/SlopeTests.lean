module

public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Lower.Cells.Far
public import QuenchedIntermittency.Window.Lower.Net.Points
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Averages
import QuenchedIntermittency.Ext.UpdB.OrderLocalWindow.Geometry
import QuenchedIntermittency.Window.Lower.Main.Empirical
import QuenchedIntermittency.Window.Lower.Main.Exceptions

/-! # The tests for one slope: local variables, discarded points and readout

`sections/12-order.tex:513` (Step 8.4, "The conclusion"). For a family of nonnegative local variables with a common
mean `a ≥ D ^ (-p/2) τ / 2` and second moments at most `2 C₅ ^ p τ ^ 2`: Chebyshev's inequality for the average over
the localization points, Markov's inequality for the average over the discarded points, and the readout of the far
cells on the complement of the three exceptional events. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.Window
open scoped ENNReal

namespace QuenchedIntermittency.OrderLocalWindow

variable {d : ℕ}

/-- The bound of Chebyshev's inequality for `B₂`. -/
private theorem chebyshev_budget {D C₅ p τ a N X η : ℝ} (hD : 0 < D) (hC₅ : 0 < C₅) (hτ : 0 < τ)
    (hX : 0 < X) (hη : 0 < η) (ha : D ^ (-p / 2) / 2 * τ ≤ a) (hN : X * (D * C₅) ^ p ≤ N) (hXη : 32 ≤ η * X) :
    4 * (2 * C₅ ^ p * τ ^ 2) / (N * a ^ 2) ≤ η := by
  have hDp : 0 < D ^ (-p / 2) := Real.rpow_pos_of_pos hD _
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  rw [div_le_iff₀ (by positivity)]
  have h₁ : (D ^ (-p / 2)) ^ 2 * D ^ p = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le, ← Real.rpow_add hD]
    norm_num
  have h₂ : (D ^ (-p / 2)) ^ 2 * τ ^ 2 ≤ 4 * a ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) ha 2
    linarith only [h]
  rw [Real.mul_rpow hD.le hC₅.le] at hN
  have hC : 0 < C₅ ^ p := Real.rpow_pos_of_pos hC₅ _
  have hDD : 0 < D ^ p := Real.rpow_pos_of_pos hD _
  calc 4 * (2 * C₅ ^ p * τ ^ 2) = 8 * C₅ ^ p * D ^ p * ((D ^ (-p / 2)) ^ 2 * τ ^ 2) := by
        linear_combination (-(8 * C₅ ^ p * τ ^ 2)) * h₁
    _ ≤ 8 * C₅ ^ p * D ^ p * (4 * a ^ 2) := by gcongr
    _ = 32 * (D ^ p * C₅ ^ p * a ^ 2) := by ring
    _ ≤ η * X * (D ^ p * C₅ ^ p * a ^ 2) := by gcongr
    _ = η * (X * (D ^ p * C₅ ^ p) * a ^ 2) := by ring
    _ ≤ η * (N * a ^ 2) := by gcongr

/-- The bound of Markov's inequality for `B₃`. -/
private theorem discard_budget {D C₅ p τ a s r η : ℝ} (hD : 1 ≤ D) (hC₅ : 1 ≤ C₅) (hp : 0 ≤ p) (hτ : 0 < τ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (ha : D ^ (-p / 2) / 2 * τ ≤ a) (hsη : s ≤ η / 8)
    (hrη : (D * C₅) ^ p * r ≤ η / 32) :
    (ENNReal.ofReal s * ENNReal.ofReal a + ENNReal.ofReal (Real.sqrt (2 * C₅ ^ p) * τ * r)) /
      ENNReal.ofReal (a / 4) ≤ ENNReal.ofReal η := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hDp : 0 < D ^ (-p / 2) := Real.rpow_pos_of_pos hD0 _
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hC : 1 ≤ C₅ ^ p := Real.one_le_rpow hC₅ hp
  rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  have h₁ : τ ≤ 2 * D ^ p * a := by
    have h : D ^ (-p / 2) * D ^ (p / 2) = 1 := by
      rw [← Real.rpow_add hD0, show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
    have h' : D ^ (p / 2) ≤ D ^ p := Real.rpow_le_rpow_of_exponent_le hD (by linarith only [hp])
    have h'' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * D ^ (p / 2) by positivity)
    calc τ = 2 * D ^ (p / 2) * (D ^ (-p / 2) / 2 * τ) := by linear_combination (-τ) * h
      _ ≤ 2 * D ^ (p / 2) * a := h''
      _ ≤ _ := by gcongr
  have h₂ : Real.sqrt (2 * C₅ ^ p) ≤ 2 * C₅ ^ p :=
    Real.sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ (by linarith only [hC]) two_ne_zero⟩
  have h₃ : Real.sqrt (2 * C₅ ^ p) * τ * r ≤ η / 8 * a := by
    calc _ ≤ 2 * C₅ ^ p * (2 * D ^ p * a) * r := by gcongr
      _ = 4 * ((D * C₅) ^ p * r) * a := by rw [Real.mul_rpow hD0.le (by linarith only [hC₅])]; ring
      _ ≤ 4 * (η / 32) * a := by gcongr
      _ = _ := by ring
  have h₄ := mul_le_mul_of_nonneg_right hsη ha0.le
  linarith only [h₃, h₄]

/-- Variables of distinct local windows are independent. -/
private theorem pairwise_indepFun_local (M : ABKModel d) (hrange : PointRangeDependence M) {lp m l : ℤ}
    (hm : lp ≤ m) (uJ : Fin d → ℤ) {Z : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ}
    (hZ : ∀ z, Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] (Z z)) :
    Pairwise fun i j : qiwinlowA_points l m 0 uJ ↦
      IndepFun (Z (dcScale lp m i.1)) (Z (dcScale lp m j.1)) M.P.toMeasure := by
  have := neZero_of_model M
  intro i j hij
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
    (indep_sigmaLE M hrange (lp + 2) (cube_isDomain _ _).1.measurableSet
      (cube_isDomain _ _).1.measurableSet fun x hx x' hx' ↦ ?_) (hZ _).comap_le) (hZ _).comap_le)
  rw [latticePt_dcScale hm] at hx hx'
  exact (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (Real.sqrt_nonneg _)).trans
    (qiwinlowA_points_separated i.2 j.2 (fun h ↦ hij (Subtype.ext h)) x
      (TwoLevel.chainA_cube_subset _ (by omega) hx) x' (TwoLevel.chainA_cube_subset _ (by omega) hx'))

/-- The readout constants: `lam = D ^ (-p/2) / 2` and `b = (8 √D)⁻¹`. -/
private theorem two_mul_readout_le {D p : ℝ} (hD : 0 < D) (hp : 2 ≤ p) :
    2 * (8 * Real.sqrt D)⁻¹ ≤ (D ^ (-p / 2) / 2 / 4) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have h₁ : (D ^ (-p / 2)) ^ (1 / p) = (Real.sqrt D)⁻¹ := by
    rw [← Real.rpow_mul hD.le, show -p / 2 * (1 / p) = -(1 / 2) by field_simp, Real.rpow_neg hD.le,
      ← Real.sqrt_eq_rpow]
  have h₂ : (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / p) := by
    have h : (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    exact h.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (one_div_le_one_div_of_le two_pos hp))
  rw [show D ^ (-p / 2) / 2 / 4 = D ^ (-p / 2) * (1 / 8) by ring,
    Real.mul_rpow (by positivity) (by norm_num), h₁, mul_inv]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.2 (Real.sqrt_nonneg D))
  linarith only [h₃]

/-- The error of the comparison is absorbed by the readout constant. -/
private theorem comparison_small {k C₄ E b p : ℝ} (hk : 1 ≤ k) (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E) (hp : 1 ≤ p)
    (h : E * (k * C₄) ≤ b) : E * (k * C₄ ^ p) ^ (1 / p) ≤ b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hC0 : 0 < C₄ := zero_lt_one.trans_le hC₄
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hE) h
  rw [Real.mul_rpow hk0.le (by positivity), ← Real.rpow_mul hC0.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have h₁ := Real.rpow_le_rpow_of_exponent_le hk ((div_le_one hp0).2 hp)
  rw [Real.rpow_one] at h₁
  gcongr

/-- A variable of the shells of a window is almost everywhere measurable. -/
theorem aemeasurable_of_sigmaLE (M : ABKModel d) {k : ℤ} {U : Set (Vec d)} {Z : (ℤ → ShellField d) → ℝ}
    (hZ : Measurable[sigmaLE M k U] Z) : AEMeasurable Z M.P.toMeasure :=
  NullMeasurable.aemeasurable (hZ.mono (sigmaLE_le_completedSigma M _ _) le_rfl)

/-- **The event `B₂`**: Chebyshev's inequality for the average of the local variables. -/
theorem prob_local_average_lt_half_le (hd : 1 ≤ d) (M : ABKModel d) (hrange : PointRangeDependence M) {lp m l : ℤ}
    (hm : lp ≤ m) (uJ : Fin d → ℤ) [Fintype (qiwinlowA_points l m 0 uJ)] [Nonempty (qiwinlowA_points l m 0 uJ)]
    {Z : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ} {a C₅ p τ η X : ℝ}
    (hZ : ∀ z, Measurable[sigmaLE M (lp + 2) (cube (latticePt lp z) (lp + 2))] (Z z)) (hZ0 : ∀ z ω, 0 ≤ Z z ω)
    (hmean : ∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ∂M.P.toMeasure = ENNReal.ofReal a) (hC₅ : 0 < C₅) (hτ : 0 < τ)
    (ha : (d : ℝ) ^ (-p / 2) / 2 * τ ≤ a)
    (hsecond : ∀ z, ∫⁻ ω, ENNReal.ofReal (Z z ω) ^ 2 ∂M.P.toMeasure ≤ ENNReal.ofReal (2 * C₅ ^ p * τ ^ 2))
    (hη : 0 < η) (hX : 0 < X) (hXη : 32 ≤ η * X)
    (hcard : X * (d * C₅) ^ p ≤ Fintype.card (qiwinlowA_points l m 0 uJ)) :
    M.P.toMeasure {ω | (∑ j : qiwinlowA_points l m 0 uJ, Z (dcScale lp m j.1) ω) /
      Fintype.card (qiwinlowA_points l m 0 uJ) < a / 2} ≤ ENNReal.ofReal η := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos (by positivity) hτ) ha
  have h (z) := memLp_two_of_lintegral_sq_le (aemeasurable_of_sigmaLE M (hZ z)) (hZ0 z) (by positivity) (hsecond z)
  refine (qiwinlowB_prob_average_lt_half ha0 (fun j ↦ (h _).1) (fun j ↦ ?_) (fun j ↦ (h _).2)
    (pairwise_indepFun_local M hrange hm uJ hZ)).trans
      (ENNReal.ofReal_le_ofReal (chebyshev_budget hd0 hC₅ hτ hX hη ha hcard hXη))
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hZ0 _)) (aemeasurable_of_sigmaLE M (hZ _)).aestronglyMeasurable,
    hmean, ENNReal.toReal_ofReal ha0.le]

/-- **The event `B₃`**: Markov's inequality for the average over the discarded points. -/
theorem prob_discarded_average_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [Nonempty ι] {Z : ι → Ω → ℝ} {D a C₅ p τ η s g : ℝ} {N : ι → Set Ω} {E : ι → ℝ≥0∞}
    (hZ : ∀ j, AEMeasurable (Z j) P) (hZ0 : ∀ j ω, 0 ≤ Z j ω) (hN : ∀ j, MeasurableSet (N j)) (hD : 1 ≤ D)
    (hC₅ : 1 ≤ C₅) (hp : 0 ≤ p) (hτ : 0 < τ) (ha : D ^ (-p / 2) / 2 * τ ≤ a)
    (hmean : ∀ j, ∫⁻ ω, ENNReal.ofReal (Z j ω) ∂P = ENNReal.ofReal a)
    (hsecond : ∀ j, ∫⁻ ω, ENNReal.ofReal (Z j ω) ^ 2 ∂P ≤ ENNReal.ofReal (2 * C₅ ^ p * τ ^ 2))
    (hE : (∑ j, E j) / (Fintype.card ι : ℝ≥0∞) ≤ ENNReal.ofReal s) (hs : 0 ≤ s) (hsη : s ≤ η / 8) (hg : 0 ≤ g)
    (hgη : (D * C₅) ^ p * Real.sqrt g ≤ η / 32)
    (h : ∀ j, ∫⁻ ω, (N j).indicator (fun ω ↦ ENNReal.ofReal (Z j ω)) ω ∂P ≤
      E j * ∫⁻ ω, ENNReal.ofReal (Z j ω) ∂P +
        (∫⁻ ω, ENNReal.ofReal (Z j ω) ^ 2 ∂P) ^ (1 / 2 : ℝ) * ENNReal.ofReal g ^ (1 / 2 : ℝ)) :
    P {ω | a / 4 < (∑ j, (N j).indicator (Z j) ω) / Fintype.card ι} ≤ ENNReal.ofReal η := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine (prob_discarded_gt_quarter_le hZ hZ0 hN ha0 hE
    (b := ENNReal.ofReal (Real.sqrt (2 * C₅ ^ p) * τ * Real.sqrt g)) fun j ↦ ?_).trans
      (discard_budget hD hC₅ hp hτ hs (Real.sqrt_nonneg _) ha hsη hgη)
  refine (h j).trans (add_le_add (mul_le_mul' le_rfl (hmean _).le) ?_)
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' ((ENNReal.rpow_le_rpow (hsecond _) (by norm_num)).trans_eq ?_) (le_of_eq ?_)
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
  · rw [ENNReal.ofReal_rpow_of_nonneg hg (by norm_num), ← Real.sqrt_eq_rpow]

/-- **The readout** on the complement of the exceptional events, for one sample. The comparison with the
full window holds at the points `j` outside the discarded set `Nc`. -/
theorem far_readout_of_tests [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) {n lp m l : ℤ} (hn : n ≤ lp) (hlm : lp ≤ m)
    (hml : m ≤ l - 5) (hbig : 40 * qiwinlowA_radius d ≤ 3 ^ (l - 5 - m).toNat) (uJ : Fin d → ℤ)
    [Fintype (qiwinlowA_points l m 0 uJ)] [Nonempty (qiwinlowA_points l m 0 uJ)] {ρ J C₄ E η a p : ℝ}
    {S T : ℝ≥0∞} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ₀ : ρ ≤ qiwinlowA_density d * (((3 : ℝ) ^ (m - lp)) ^ d)⁻¹)
    (hp : 2 ≤ p) (hJ : 0 < J) (hC₄ : 1 ≤ C₄) (hE : 0 ≤ E) (hη : 0 < η) (hη1 : η ≤ 1) (hT : T ≠ ⊤)
    (hsmall : E * (d / η * C₄) ≤ (8 * Real.sqrt d)⁻¹) (hjump : S ≤ ENNReal.ofReal (J ^ p) * T)
    (Nc : Set (qiwinlowA_points l m 0 uJ)) (Z : qiwinlowA_points l m 0 uJ → ℝ)
    (F : qiwinlowA_points l m 0 uJ → ℝ≥0∞) (hZ0 : ∀ j, 0 ≤ Z j) (ha : (d : ℝ) ^ (-p / 2) / 2 * T.toReal ≤ a)
    (h₂ : a / 2 ≤ (∑ j, Z j) / Fintype.card (qiwinlowA_points l m 0 uJ))
    (h₃ : (∑ j, Nc.indicator Z j) / Fintype.card (qiwinlowA_points l m 0 uJ) ≤ a / 4)
    (h₄ : (∑ j, F j) / (Fintype.card (qiwinlowA_points l m 0 uJ) : ℝ≥0∞) ≤
      (d : ℝ≥0∞) * (ENNReal.ofReal (C₄ ^ p) * T) / ENNReal.ofReal η) (ω : ℤ → ShellField d) (ζ : Vec d)
    (hlocal : ∀ j ∉ Nc, F j ≠ ⊤ → Z j ^ (1 / p) ≤
      (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (cube (latticePt lp (dcScale lp m j.1)) lp) ω ζ) ^ (1 / p) +
        E * (F j).toReal ^ (1 / p)) :
    ENNReal.ofReal ((ρ * (8 * Real.sqrt d)⁻¹ * J⁻¹) ^ p) * S ≤
      ENNReal.ofReal (lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  have hp1 : 1 ≤ p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  let U (j : qiwinlowA_points l m 0 uJ) := lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p
    (cube (latticePt lp (dcScale lp m j.1)) lp) ω ζ
  have hU (j) : 0 ≤ U j :=
    div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have hgeom : ρ * ((∑ j, U j) / Fintype.card (qiwinlowA_points l m 0 uJ)) ≤
      lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ := by
    refine (mul_le_mul_of_nonneg_right hρ₀ (div_nonneg (Finset.sum_nonneg fun j _ ↦ hU j)
      (Nat.cast_nonneg _))).trans ?_
    exact average_small_cubes_le hd hn hlm hml hbig uJ
      (fun y ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l 0) (cube (latticePt n y) n) ω) ζ) ^ p)
      (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
  refine qiwinlowB_empirical_readout_of_jump hd1 hp1 hρ hρ.le (by positivity) hJ
    (lam := (d : ℝ) ^ (-p / 2) / 2) (by positivity) hC₄ hE hη hT
    ((Real.rpow_one ρ).ge.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 ((div_le_one hp0).2 hp1)))
    (two_mul_readout_le hd0 hp)
    (comparison_small ((le_div_iff₀ hη).2 (by linarith only [hη1, hd1])) hC₄ hE hp1 hsmall) hjump
    Ncᶜ Z U F hZ0 hU ha h₂ (by rwa [compl_compl]) ?_ hgeom (fun j hj hF ↦ hlocal j hj hF)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast, mul_assoc]
  exact h₄

end QuenchedIntermittency.OrderLocalWindow
