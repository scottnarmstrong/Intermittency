module

public import SpontaneousStochasticity.Interfaces.Twoform
public import SpontaneousStochasticity.Frozen.Defs.CurrentRelaxation
import SpontaneousStochasticity.Current.Mosco
import SpontaneousStochasticity.Current.TrialForm
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Optimizing the viscosity in the relaxed product -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces Interfaces.Occupation Interfaces.Oplimit
open Interfaces.Twoform MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

private theorem current_optimized_scalar_energy {a b k : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hk : 0 < k) :
    let nu := max (b / (1 + a)) (k / (1 + a ^ 2))
    nu * a ^ 2 + nu⁻¹ * b ^ 2 ≤ 2 * a * b + b + k := by
  intro nu
  have hnu : 0 < nu := (div_pos hk (by positivity)).trans_le (le_max_right ..)
  have hlo : b / (1 + a) ≤ nu := le_max_left ..
  have hpa : nu * a ^ 2 ≤ a * b + k := by
    change max _ _ * a ^ 2 ≤ _
    rw [max_mul_of_nonneg _ _ (sq_nonneg _), max_le_iff]
    constructor
    · rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 1 + a)).mpr
      have h := mul_nonneg hk.le (show 0 ≤ 1 + a by positivity)
      nlinarith only [mul_nonneg ha hb, h]
    · rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 1 + a ^ 2)).mpr
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg a)
      nlinarith only [h, mul_nonneg ha hb, hk]
  have hpb : nu⁻¹ * b ^ 2 ≤ (1 + a) * b := by
    apply (inv_mul_le_iff₀ hnu).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < 1 + a)).mp hlo
    have h := mul_le_mul_of_nonneg_right hh hb
    convert h using 1 <;> ring
  linarith only [hpa, hpb, show (1 + a) * b = b + a * b by ring]

private theorem current_optimized_energy {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) {k : ℝ} (hk : 0 < k) :
    let nu := max (b.toReal / (1 + a.toReal)) (k / (1 + a.toReal ^ 2))
    ENNReal.ofReal nu * a ^ 2 + (ENNReal.ofReal nu)⁻¹ * b ^ 2 ≤
      2 * (a * b) + b + ENNReal.ofReal k := by
  intro nu
  have hnu : 0 < nu := (div_pos hk (by positivity)).trans_le (le_max_right ..)
  have hnu0 : ENNReal.ofReal nu ≠ 0 := (ENNReal.ofReal_pos.mpr hnu).ne'
  have h1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := nu)) (ENNReal.pow_ne_top (n := 2) ha)
  have h2 := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hnu0) (ENNReal.pow_ne_top (n := 2) hb)
  have h3 := ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.mul_ne_top ha hb)
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h3, hb⟩, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h3, hb⟩)
    ENNReal.ofReal_ne_top, ENNReal.toReal_add h3 hb]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hnu.le, ENNReal.toReal_ofReal hk.le, ENNReal.toReal_ofNat]
  simpa only [mul_assoc] using
    current_optimized_scalar_energy (a := a.toReal) (b := b.toReal)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hk

/-- View the lower limit of nonnegative extended reals in the extended real line. -/
theorem current_coe_ennreal_liminf {f : ℕ → ℝ≥0∞} :
    ((liminf f atTop : ℝ≥0∞) : EReal) = liminf (fun n => (f n : EReal)) atTop := by
  have hc : Monotone ((↑) : ℝ≥0∞ → EReal) :=
    fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  exact hc.map_liminf_of_continuousAt f continuous_coe_ennreal_ereal.continuousAt

private theorem current_liminf_add_le_of_tendsto {a b : ℕ → ℝ≥0∞} {A : ℝ≥0∞}
    (hA : A ≠ ⊤) (ha : Tendsto a atTop (𝓝 A)) :
    liminf (fun n => a n + b n) atTop ≤ A + liminf b atTop := by
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
  rw [current_coe_ennreal_liminf, EReal.coe_ennreal_add, current_coe_ennreal_liminf]
  simp_rw [EReal.coe_ennreal_add]
  have hlim : limsup (fun n => (a n : EReal)) atTop = (A : EReal) :=
    (continuous_coe_ennreal_ereal.continuousAt.tendsto.comp ha).limsup_eq
  have h := EReal.liminf_add_le (u := fun n => (a n : EReal)) (v := fun n => (b n : EReal))
    (f := atTop) (Or.inl (hlim ▸ EReal.coe_ennreal_ne_bot A))
    (Or.inl (hlim ▸ fun he => hA (EReal.coe_ennreal_eq_top_iff.mp he)))
  exact h.trans_eq (by rw [hlim])

/-- The limit form is at most the relaxed product plus the squared mass.
Conditional on `e.loads.rate` and `l.two.loads`. -/
theorem currents_relaxation_upper_cond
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
      ∀ X : LoadPair (Q : Set (Vec d)),
        (twoLoadConjugate (twoLoadOperator lam R S) X).toENNReal ≤
          ENNReal.ofReal (lam * ‖X‖ ^ 2) +
            2 * currentRelaxation hg sample (WithLp.ofLp X).1 (lam • (WithLp.ofLp X).2) := by
  intro sample Q H Rpos R S hpos hR hS X
  unfold currentRelaxation
  rw [sInf_eq_iInf, ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num),
    ENNReal.add_iInf]
  apply le_iInf
  intro value
  rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num), ENNReal.add_iInf]
  apply le_iInf
  rintro ⟨trial, hv, hw, hb, rfl⟩
  let mu := volume.restrict (Q : Set (Vec d))
  let a (n : ℕ) := eLpNorm (fun x => WithLp.toLp 2 ((trial n).1.toH1Function.grad x)) 2 mu
  let b (n : ℕ) := eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2) 2 mu
  let k (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hk n : 0 < k n := by positivity
  have hk0 : Tendsto k atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let nu (n : ℕ) : {r : ℝ // 0 < r} :=
    ⟨max ((b n).toReal / (1 + (a n).toReal)) (k n / (1 + (a n).toReal ^ 2)),
      (div_pos (hk n) (by positivity)).trans_le (le_max_right ..)⟩
  have hν : Tendsto (fun n => (nu n).1) atTop (𝓝 0) := by
    have hbReal : Tendsto (fun n => (b n).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
    have hupper : Tendsto (fun n => max (b n).toReal (k n)) atTop (𝓝 0) := by
      simpa only [max_self] using hbReal.max hk0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => (nu n).2.le) (fun n => ?_)
    apply max_le_max
    · exact div_le_self ENNReal.toReal_nonneg (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    · exact div_le_self (hk n).le (le_add_of_nonneg_right (sq_nonneg _))
  have ha n : a n ≠ ⊤ :=
    (memHilbertVectorL2_hilbertifyVecField (trial n).1.toH1Function.grad_memVectorL2).eLpNorm_ne_top
  let Xseq (n : ℕ) : LoadPair (Q : Set (Vec d)) :=
    WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2, lam⁻¹ • (trial n).2.1.2)
  have hload n : lam • (WithLp.ofLp (Xseq n)).2 = (trial n).2.1.2 := by
    change lam • (lam⁻¹ • (trial n).2.1.2) = _
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  have hXseq : Tendsto Xseq atTop (𝓝 X) := by
    have hv' : Tendsto (fun n => (trial n).1.toH1Function.toScalarL2)
        atTop (𝓝 (WithLp.ofLp X).1) := by
      apply tendsto_iff_edist_tendsto_0.mpr
      exact hv.congr fun n => (current_potential_edist _ _).symm
    have hw' := hw.const_smul lam⁻¹
    rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hw'
    exact (WithLp.prod_continuous_toLp 2 H H).continuousAt.tendsto.comp (hv'.prodMk_nhds hw')
  have hweak (F : LoadPair (Q : Set (Vec d))) :
      Tendsto (fun n => inner ℝ F (Xseq n)) atTop (𝓝 (inner ℝ F X)) :=
    tendsto_const_nhds.inner hXseq
  have hmosco := currents_mosco_liminf_cond h_loadsRate h_twoLoads hg
    cells Aop Astar Adiss j hj reverse M lam hlam Rpos R S hpos hR hS nu hν Xseq X hweak
  have hle : (twoLoadConjugate (twoLoadOperator lam R S) X).toENNReal ≤
      liminf (fun n => loadsForm hg sample (nu n) lam (Xseq n)) atTop := by
    rw [← current_coe_ennreal_liminf] at hmosco
    simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hmosco
  let mass n := ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2)
  let err n := b n + ENNReal.ofReal (k n)
  have hmass : Tendsto mass atTop (𝓝 (ENNReal.ofReal (lam * ‖X‖ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hXseq.norm.pow 2).const_mul lam)
  have herr : Tendsto err atTop (𝓝 0) := by
    have hk' : Tendsto (fun n => ENNReal.ofReal (k n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hk0
    simpa only [add_zero] using hb.add hk'
  have hbound : ∀ᶠ n in atTop, loadsForm hg sample (nu n) lam (Xseq n) ≤
      (mass n + err n) + 2 * (a n * b n) := by
    filter_upwards [hb.eventually (gt_mem_nhds (ENNReal.zero_lt_top))] with n hn
    refine (current_loadsForm_le_trial hg sample (nu n) lam (Xseq n) (trial n)
      rfl (hload n).symm).trans ?_
    have he := current_optimized_energy (ha n) hn.ne (hk n)
    have hE : currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2 ≤
        2 * (a n * b n) + b n + ENNReal.ofReal (k n) := he
    calc
      mass n + currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2 ≤
          mass n + (2 * (a n * b n) + b n + ENNReal.ofReal (k n)) := add_le_add_right hE _
      _ = _ := by dsimp only [err]; ac_rfl
  have hme : Tendsto (fun n => mass n + err n) atTop (𝓝 (ENNReal.ofReal (lam * ‖X‖ ^ 2))) := by
    simpa only [add_zero] using hmass.add herr
  refine (hle.trans (liminf_le_liminf hbound)).trans ?_
  have hsum := current_liminf_add_le_of_tendsto ENNReal.ofReal_ne_top hme
    (b := fun n => 2 * (a n * b n))
  rwa [ENNReal.liminf_const_mul_of_ne_top (by norm_num)] at hsum

end SpontaneousStochasticity.Current
