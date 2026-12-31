module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.RangeDensity
import SpontaneousStochasticity.Current.Recovery
import SpontaneousStochasticity.Current.SquareRoot
import SpontaneousStochasticity.Current.Variational

/-! # The equal-load identity and the equality case of the relaxation -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Homogenization Interfaces Interfaces.Current Interfaces.Occupation
open Interfaces.Oplimit Interfaces.Twoform MeasureTheory Resolvent
open scoped ENNReal

/-- The two-load operator applied to equal loads. -/
theorem current_twoLoadOperator_equal_load {d : ℕ} {Q : Set (Vec d)} (lam : ℝ)
    (R T : ScalarL2 Q →L[ℝ] ScalarL2 Q) (f : ScalarL2 Q) :
    twoLoadOperator lam R T (WithLp.toLp 2 (f, f)) =
      WithLp.toLp 2 (R f, lam⁻¹ • f - R f) := by
  change WithLp.toLp 2 ((1 / 2 : ℝ) • (R (f + f) + T (f - f)),
    lam⁻¹ • f - (1 / 2 : ℝ) • (R (f + f) - T (f - f))) = _
  rw [← two_smul ℝ f, map_smul, sub_self, map_zero, add_zero, sub_zero, smul_smul]
  norm_num

private theorem current_equal_load_inner {d : ℕ} {Q : Set (Vec d)} (lam : ℝ)
    (R T : ScalarL2 Q →L[ℝ] ScalarL2 Q) (f : ScalarL2 Q) :
    let F : LoadPair Q := WithLp.toLp 2 (f, f)
    inner ℝ F (twoLoadOperator lam R T F) = lam⁻¹ * ‖f‖ ^ 2 := by
  intro F
  rw [show twoLoadOperator lam R T F = _ from current_twoLoadOperator_equal_load lam R T f]
  simp only [WithLp.prod_inner_apply]
  change inner ℝ f (R f) + inner ℝ f (lam⁻¹ • f - R f) = _
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private theorem current_scaled_energy_pair {d : ℕ} {Q : Set (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) (u w : ScalarL2 Q) :
    let X : LoadPair Q := WithLp.toLp 2 (u, lam⁻¹ • w)
    lam * ‖X‖ ^ 2 + 2 * inner ℝ u w = lam⁻¹ * ‖lam • u + w‖ ^ 2 := by
  intro X
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real]
  change lam * (‖u‖ ^ 2 + ‖lam⁻¹ • w‖ ^ 2) + 2 * inner ℝ u w =
    lam⁻¹ * (‖lam • u‖ ^ 2 + 2 * inner ℝ (lam • u) w + ‖w‖ ^ 2)
  rw [real_inner_smul_left, norm_smul, norm_smul, Real.norm_of_nonneg hlam.le,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  field_simp
  ring

private theorem current_equalLoad_pairing_scaled {d : ℕ} {Q : Set (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) (u w f : ScalarL2 Q) :
    inner ℝ (WithLp.toLp 2 (f, f) : LoadPair Q) (WithLp.toLp 2 (u, lam⁻¹ • w)) =
      lam⁻¹ * inner ℝ f (lam • u + w) := by
  simp only [WithLp.prod_inner_apply]
  change inner ℝ f u + inner ℝ f (lam⁻¹ • w) = _
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
  field_simp

/-- Completing the square for equal loads in the two-load conjugate.
Conditional on `e.legendre`. -/
theorem currents_equal_load_square_cond (h_legendre : legendreStmt.{0})
    {d : ℕ} {Q : Set (Vec d)} {lam : ℝ} (hlam : 0 < lam)
    (R T : ScalarL2 Q →L[ℝ] ScalarL2 Q) (u w f : ScalarL2 Q)
    : let B := twoLoadOperator lam R T
      let F : LoadPair Q := WithLp.toLp 2 (f, f)
      let X : LoadPair Q := WithLp.toLp 2 (u, lam⁻¹ • w)
      ∀ root, B.IsPositive → isPositiveSquareRoot B root →
      ∀ Y ∈ B.kerᗮ, root Y = X →
        ‖Y - root F‖ ^ 2 =
          (twoLoadConjugate B X).toReal - lam * ‖X‖ ^ 2 - 2 * inner ℝ u w +
            lam⁻¹ * ‖lam • u + w - f‖ ^ 2 := by
  intro B F X root hB hroot Y hY hX
  have hq := current_conjugate_eq_norm_sq_cond h_legendre hB hroot hY
  rw [hX] at hq
  have hpair := hroot.1.isSymmetric.apply_clm Y F
  have hnorm := hroot.1.isSymmetric.apply_clm (root F) F
  have hsq : root ∘L root = B := hroot.2
  change inner ℝ (root (root F)) F = inner ℝ (root F) (root F) at hnorm
  rw [← comp_apply, hsq, real_inner_self_eq_norm_sq, real_inner_comm F (B F)] at hnorm
  have hBF := current_equal_load_inner lam R T f
  change inner ℝ F (B F) = _ at hBF
  rw [hBF] at hnorm
  rw [hX] at hpair
  rw [norm_sub_sq_real, ← hnorm, ← hpair, real_inner_comm F X, hq, EReal.toReal_coe]
  have hpair' := current_equalLoad_pairing_scaled hlam u w f
  change inner ℝ F X = _ at hpair'
  rw [hpair']
  have hm := current_scaled_energy_pair hlam u w
  change lam * ‖X‖ ^ 2 + 2 * inner ℝ u w = _ at hm
  rw [norm_sub_sq_real, real_inner_comm f (lam • u + w)]
  linarith only [hm, show lam⁻¹ * (‖lam • u + w‖ ^ 2 +
    ‖f‖ ^ 2 - 2 * inner ℝ f (lam • u + w)) =
      lam⁻¹ * ‖lam • u + w‖ ^ 2 + lam⁻¹ * ‖f‖ ^ 2 -
      2 * (lam⁻¹ * inner ℝ f (lam • u + w)) by ring]

/-- The equality case on the common event for a forward and reverse
resolvent pair at the chosen discount.
Conditional on `e.loads.form`, `e.legendre`, `e.loads.rate` and `l.two.loads`. -/
theorem currents_equal_load_graph_cond
    (h_loadsForm : loadsFormStmt) (h_legendre : legendreStmt.{0})
    (h_loadsRate : loadsRateStmt) (h_twoLoads : twoLoadsStmt)
    {d : ℕ} [NeZero d] {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (cells : ℕ+ → Set (ShellSequence d)) (Aop Astar Adiss : Set (ShellSequence d))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    : let sample := if reverse then killedNegateSample j else j
      let Q := triadicCube d M
      let H := ScalarL2 (Q : Set (Vec d))
      ∀ (Rpos : {r : ℝ // 0 < r} → H →L[ℝ] H) (R S : H →L[ℝ] H),
      (∀ nu, isViscousKilledOperator hg sample M lam hlam.le nu (Rpos nu)) →
      Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ R →
      Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0
        ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
      ∀ u w : H, IsEqualityCasePotential hg sample u w ↔ u = R (lam • u + w) := by
  intro sample Q H Rpos R S hpos hR hS u w
  let B := twoLoadOperator lam R S
  let X : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (u, lam⁻¹ • w)
  let f := lam • u + w
  let F : LoadPair (Q : Set (Vec d)) := WithLp.toLp 2 (f, f)
  let q := twoLoadConjugate B X
  let p := inner ℝ u w
  let mass := lam * ‖X‖ ^ 2
  let phi := currentRelaxation hg sample u w
  have hp : p = ∫ x in (Q : Set (Vec d)), u x * w x := by
    exact (L2.inner_def u w).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => Real.inner_apply (u x) (w x)))
  have hmass : 0 ≤ mass := mul_nonneg hlam.le (sq_nonneg _)
  have hB := (h_loadsRate d gamma hg cells Aop Astar Adiss j hj
    reverse M lam hlam Rpos R S hpos hR hS).1
  have hform := currents_limit_form_cond h_loadsForm h_legendre h_loadsRate h_twoLoads hg
    cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS X
  change q.toENNReal = ENNReal.ofReal mass + 2 * currentRelaxation hg sample u
    (lam • (lam⁻¹ • w)) at hform
  rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] at hform
  change q.toENNReal = ENNReal.ofReal mass + 2 * phi at hform
  have hBF : X = B F ↔ u = R f := by
    change X = twoLoadOperator lam R S F ↔ _
    rw [current_twoLoadOperator_equal_load]
    constructor
    · exact fun h => congrArg (fun Z : LoadPair (Q : Set (Vec d)) => (WithLp.ofLp Z).1) h
    · intro hu
      change WithLp.toLp 2 (u, lam⁻¹ • w) = WithLp.toLp 2 (R f, lam⁻¹ • f - R f)
      have hz : lam⁻¹ • f - R f = lam⁻¹ • w := by
        rw [← hu]
        change lam⁻¹ • (lam • u + w) - u = _
        rw [smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
          add_comm u (lam⁻¹ • w), add_sub_cancel_right]
      rw [hz, ← hu]
  have hreal (hq : q ≠ ⊤) : q.toReal = mass + 2 * phi.toReal := by
    have hfin : q.toENNReal ≠ ⊤ := EReal.toENNReal_ne_top_iff.mpr hq
    have hphi : phi ≠ ⊤ := by
      intro he
      apply hfin
      rw [hform, he, ENNReal.mul_top (by norm_num), add_top]
    have hq0 : 0 ≤ q := by
      change 0 ≤ twoLoadConjugate B X
      unfold twoLoadConjugate
      have h := le_iSup (fun G : LoadPair (Q : Set (Vec d)) =>
        ((2 * inner ℝ G X - inner ℝ G (B G) : ℝ) : EReal)) 0
      simpa only [inner_zero_left, mul_zero, sub_zero, EReal.coe_zero] using h
    rw [← EReal.toReal_toENNReal hq0, hform,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hphi),
      ENNReal.toReal_ofReal hmass, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  change (0 ≤ _ ∧ currentRelaxation hg sample u w = ENNReal.ofReal _) ↔ u = R f
  rw [← hp]
  change (0 ≤ p ∧ phi = ENNReal.ofReal p) ↔ _
  constructor
  · rintro ⟨hp0, hphi⟩
    have hq : q < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      refine EReal.toENNReal_ne_top_iff.mp ?_
      rw [hform, hphi]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
    have hqreal := hreal hq.ne
    rw [hphi, ENNReal.toReal_ofReal hp0] at hqreal
    obtain ⟨root, hroot, _⟩ := current_exists_unique_positiveSquareRoot B hB
    obtain ⟨Y, hY, hYorth, _⟩ := current_exists_minimal_lift_cond h_legendre hB hroot hq
    have hsquare := currents_equal_load_square_cond h_legendre hlam R S u w f root hB hroot
      Y hYorth hY
    change ‖Y - root F‖ ^ 2 = q.toReal - mass - 2 * p + lam⁻¹ * ‖f - f‖ ^ 2 at hsquare
    rw [sub_self f, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, hqreal] at hsquare
    have hy : Y = root F := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (hsquare.trans (by ring))))
    apply hBF.mp
    rw [← hY, hy]
    exact congrArg (fun A : LoadPair (Q : Set (Vec d)) →L[ℝ] LoadPair (Q : Set (Vec d)) => A F) hroot.2
  · intro hu
    have hx := hBF.mpr hu
    have hq : q = ((inner ℝ F (B F) : ℝ) : EReal) := by
      change twoLoadConjugate B X = _
      rw [hx, current_conjugate_apply_range hB]
    have hm := current_scaled_energy_pair hlam u w
    change mass + 2 * p = lam⁻¹ * ‖f‖ ^ 2 at hm
    have hinner := current_equal_load_inner lam R S f
    change inner ℝ F (B F) = lam⁻¹ * ‖f‖ ^ 2 at hinner
    have hqreal := hreal (hq.trans_ne (EReal.coe_ne_top _))
    rw [hq, EReal.toReal_coe, hinner, ← hm] at hqreal
    have hp' : p = phi.toReal := by linarith only [hqreal]
    refine ⟨hp' ▸ ?_, ?_⟩
    · exact ENNReal.toReal_nonneg
    · rw [hp', ENNReal.ofReal_toReal]
      intro htop
      rw [htop, ENNReal.mul_top (by norm_num), add_top] at hform
      exact (EReal.toENNReal_ne_top_iff.mpr (hq.trans_ne (EReal.coe_ne_top _))) hform

end SpontaneousStochasticity.Current
