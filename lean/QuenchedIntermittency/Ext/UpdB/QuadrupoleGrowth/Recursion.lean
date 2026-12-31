module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Angular
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Separation.Growth.Induction.Cone

/-!
# The two-phase recursion

The induction of Step D6.3 of *Quenched intermittency* (`sections/13-bshells.tex:277`), as a statement on
sequences. Here `ξ q` is a slope with first coordinate `a_q = ξ q 0`, `E q` is an excess, and
`d_q = E q / a_q`. One step costs `exc (d_q)`, `slope (d_q)` and `gain (d_q)` times `a_q`, as in (e.bsD.exc),
(e.bsD.slope) and (e.bsD.gain). In the first `q₀` steps the relative excess contracts to `X` while the slope
barely moves; in the next `S` steps the first coordinate grows by the factor `1 + 15 μ / 16`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ} [NeZero d]

private theorem exp_half_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) :
    Real.exp (x / 2) ≤ 1 + 15 / 16 * x := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := x / 2) (by linarith) (by linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- One step in the growing phase. -/
private theorem growth_step (hd : 2 ≤ d) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 4) {ξ ξ' : Vec d}
    (ha : 0 < ξ 0) (hcone : vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4)
    (h : vecNorm (ξ' - (ξ + μ • matVecMul (quadStrain d) ξ)) ≤ μ / 16 * ξ 0) :
    Real.exp (μ / 2) * ξ 0 ≤ ξ' 0 ∧ vecNorm (ξ' - ξ' 0 • basisVec 0) ≤ ξ' 0 / 4 := by
  set l := Separation.qidirB_lambdaG d 1 with hldef
  have hl : 0 < l := Real.sqrt_pos.2 (by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    positivity)
  have hz : l * (μ / l) = μ := mul_div_cancel₀ _ hl.ne'
  have hstrain : (μ / l) • matVecMul (Separation.qidirB_strain d 1) ξ =
      μ • matVecMul (quadStrain d) ξ := by
    funext i
    have h1 : matVecMul (Separation.qidirB_strain d 1) ξ i = _ := Matrix.mulVec_diagonal _ _ _
    have h2 : matVecMul (quadStrain d) ξ i = _ := Matrix.mulVec_diagonal _ _ _
    rw [Pi.smul_apply, Pi.smul_apply, h1, h2, smul_eq_mul, smul_eq_mul, ← hldef]
    linear_combination ((if i = 0 then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) * ξ i) * hz
  obtain ⟨h1, h2⟩ := Separation.qigrowB_cone_step hd (cG := 1) (η := μ / l) (ξ' := ξ') ha hcone
    (hz.symm ▸ hμ0) (by rw [← hldef, hz]; linarith only [hμ1])
    (by rw [hstrain, ← hldef, hz]; linarith only [h])
  rw [← hldef, hz] at h1
  exact ⟨(mul_le_mul_of_nonneg_right (exp_half_le hμ0 hμ1) ha.le).trans h1, h2⟩

/-- **The recursion of Step D6.3.** -/
theorem slope_recursion (hd : 2 ≤ d) {μ X D : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 4) (hX : 0 ≤ X)
    (hXD : X ≤ D) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (S : ℕ) (exc slope gain : ℝ → ℝ)
    (hexc : ∀ t, 0 ≤ t → t ≤ D → exc t ≤ t / 8 + 3 / 8 * X)
    (hslope : ∀ t, 0 ≤ t → t ≤ D → slope t ≤ 1 / (100 * q₀))
    (hgain : ∀ t, 0 ≤ t → t ≤ X → gain t ≤ μ / 16)
    (hcontr : ((4 : ℝ) ^ q₀)⁻¹ * D ≤ X / 3)
    (ξ : ℕ → Vec d) (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (htop : 9 / 10 ≤ ξ 0 0) (htopcone : vecNorm (ξ 0 - ξ 0 0 • basisVec 0) ≤ ξ 0 0 / 10)
    (htopexc : E 0 / ξ 0 0 ≤ D)
    (hstep : ∀ q < q₀ + S, 0 < ξ q 0 → vecNorm (ξ q - ξ q 0 • basisVec 0) ≤ ξ q 0 / 4 →
      E q / ξ q 0 ≤ D →
      E (q + 1) ≤ exc (E q / ξ q 0) * ξ q 0 ∧
      vecNorm (ξ (q + 1) - ξ q) ≤ slope (E q / ξ q 0) * ξ q 0 ∧
      vecNorm (ξ (q + 1) - (ξ q + μ • matVecMul (quadStrain d) (ξ q))) ≤
        gain (E q / ξ q 0) * ξ q 0) :
    4 / 5 * Real.exp (μ * S / 2) ≤ ξ (q₀ + S) 0 ∧
      vecNorm (ξ (q₀ + S) - ξ (q₀ + S) 0 • basisVec 0) ≤ ξ (q₀ + S) 0 / 4 ∧
      E (q₀ + S) / ξ (q₀ + S) 0 ≤ X := by
  have hq : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hD : 0 ≤ D := hX.trans hXD
  set A : ℝ := ξ 0 0 with hA
  have hA0 : 0 < A := by linarith only [htop]
  set t : ℝ := 102 / 10000 / q₀ with ht
  have ht0 : 0 < t := by positivity
  have htq : t * q₀ = 102 / 10000 := div_mul_cancel₀ _ hq.ne'
  have hcoord (v : Vec d) : |v 0| ≤ vecNorm v := compare_abs_le_vecNorm v 0
  have hb : vecNorm (basisVec (0 : Fin d)) = 1 := IntermittentField.extwo_vecNorm_single 0
  -- geometry from the distance to the top slope
  have hgeom (q : ℕ) (hqq : q ≤ q₀) (h : vecNorm (ξ q - ξ 0) ≤ q * t * A) :
      9898 / 10000 * A ≤ ξ q 0 ∧ ξ q 0 ≤ 102 / 100 * A ∧
        vecNorm (ξ q - ξ q 0 • basisVec 0) ≤ ξ q 0 / 4 := by
    have h1 : (q : ℝ) * t ≤ 102 / 10000 := by
      rw [← htq, mul_comm t]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqq) ht0.le
    have h2 : vecNorm (ξ q - ξ 0) ≤ 102 / 10000 * A :=
      h.trans (mul_le_mul_of_nonneg_right h1 hA0.le)
    have h3 := abs_le.1 ((hcoord (ξ q - ξ 0)).trans h2)
    rw [Pi.sub_apply, ← hA] at h3
    have h4 : ξ q - ξ q 0 • basisVec 0 =
        (ξ 0 - A • basisVec 0) + ((ξ q - ξ 0) + (-(ξ q 0 - A)) • basisVec 0) := by
      module
    have h5 := chain_vecNorm_add_le (ξ 0 - A • basisVec 0)
      ((ξ q - ξ 0) + (-(ξ q 0 - A)) • basisVec 0)
    have h6 := chain_vecNorm_add_le (ξ q - ξ 0) ((-(ξ q 0 - A)) • basisVec 0)
    have h7 : vecNorm ((-(ξ q 0 - A)) • basisVec (0 : Fin d)) ≤ 102 / 10000 * A := by
      rw [chain_vecNorm_smul, abs_neg, hb, mul_one]
      exact abs_le.2 h3
    rw [← h4] at h5
    exact ⟨by linarith only [h3.1], by linarith only [h3.2, hA0],
      by linarith only [h5, h6, h7, h2, htopcone, h3.1, hA0]⟩
  -- the first phase
  have phase1 (q : ℕ) (hqq : q ≤ q₀) : vecNorm (ξ q - ξ 0) ≤ q * t * A ∧
      E q / ξ q 0 ≤ ((4 : ℝ) ^ q)⁻¹ * D + 2 / 3 * X ∧ E q / ξ q 0 ≤ D := by
    induction q with
    | zero =>
      refine ⟨?_, ?_, htopexc⟩
      · rw [sub_self, ← zero_smul ℝ (0 : Vec d), chain_vecNorm_smul, abs_zero, zero_mul,
          Nat.cast_zero, zero_mul, zero_mul]
      rw [pow_zero, inv_one, one_mul]
      exact htopexc.trans (by linarith only [hX])
    | succ q ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨g1, g2, g3⟩ := hgeom q (by omega) h1
      have ha : 0 < ξ q 0 := by linarith only [g1, hA0]
      have hδ0 : 0 ≤ E q / ξ q 0 := div_nonneg (hE q) ha.le
      obtain ⟨s1, s2, -⟩ := hstep q (by omega) ha g3 h3
      have s3 := s2.trans (mul_le_mul_of_nonneg_right (hslope _ hδ0 h3) ha.le)
      have hs : 1 / (100 * (q₀ : ℝ)) * ξ q 0 ≤ t * A := by
        have : t * A = 1 / (100 * (q₀ : ℝ)) * (102 / 100 * A) := by rw [ht]; field_simp; norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_left g2 (by positivity)
      have h1' : vecNorm (ξ (q + 1) - ξ 0) ≤ (q + 1 : ℕ) * t * A := by
        have h := chain_vecNorm_add_le (ξ (q + 1) - ξ q) (ξ q - ξ 0)
        rw [sub_add_sub_cancel] at h
        push_cast
        linarith only [h, h1, s3, hs]
      obtain ⟨g1', -, -⟩ := hgeom (q + 1) hqq h1'
      have ha' : 0 < ξ (q + 1) 0 := by linarith only [g1', hA0]
      have h100 : (1 : ℝ) / (100 * q₀) ≤ 1 / 100 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
        linarith only [this]
      have hlow : 99 / 100 * ξ q 0 ≤ ξ (q + 1) 0 := by
        have h := (abs_le.1 ((hcoord (ξ (q + 1) - ξ q)).trans
          (s3.trans (mul_le_mul_of_nonneg_right h100 ha.le)))).1
        rw [Pi.sub_apply] at h
        linarith only [h]
      have hnew : E (q + 1) / ξ (q + 1) 0 ≤ E q / ξ q 0 / 4 + X / 2 := by
        rw [div_le_iff₀ ha']
        have e1 := s1.trans (mul_le_mul_of_nonneg_right (hexc _ hδ0 h3) ha.le)
        set δ := E q / ξ q 0
        have e2 : (δ / 4 + X / 2) * (99 / 100 * ξ q 0) ≤ (δ / 4 + X / 2) * ξ (q + 1) 0 :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
        nlinarith only [e1, e2, mul_nonneg hδ0 ha.le, mul_nonneg hX ha.le]
      refine ⟨h1', ?_, by linarith only [hnew, h3, hXD, hD]⟩
      have h4 : ((4 : ℝ) ^ (q + 1))⁻¹ * D = ((4 : ℝ) ^ q)⁻¹ * D / 4 := by
        rw [pow_succ, mul_inv]; ring
      rw [h4]
      linarith only [hnew, h2]
  obtain ⟨p1, p2, -⟩ := phase1 q₀ le_rfl
  obtain ⟨p3, -, p4⟩ := hgeom q₀ le_rfl p1
  -- the second phase
  have phase2 (s : ℕ) (hs : s ≤ S) : 4 / 5 * Real.exp (μ * s / 2) ≤ ξ (q₀ + s) 0 ∧
      vecNorm (ξ (q₀ + s) - ξ (q₀ + s) 0 • basisVec 0) ≤ ξ (q₀ + s) 0 / 4 ∧
      E (q₀ + s) / ξ (q₀ + s) 0 ≤ X := by
    induction s with
    | zero =>
      refine ⟨?_, p4, by rw [add_zero]; linarith only [p2, hcontr]⟩
      rw [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, add_zero]
      linarith only [p3, htop]
    | succ s ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have ha : 0 < ξ (q₀ + s) 0 := lt_of_lt_of_le (by positivity) h1
      have hδ0 : 0 ≤ E (q₀ + s) / ξ (q₀ + s) 0 := div_nonneg (hE _) ha.le
      obtain ⟨s1, -, s3⟩ := hstep (q₀ + s) (by omega) ha h2 (h3.trans hXD)
      obtain ⟨g1, g2⟩ := growth_step hd hμ0 hμ1 ha h2
        (s3.trans (mul_le_mul_of_nonneg_right (hgain _ hδ0 h3) ha.le))
      have hmono : ξ (q₀ + s) 0 ≤ ξ (q₀ + s + 1) 0 :=
        (le_mul_of_one_le_left ha.le (Real.one_le_exp (by positivity))).trans g1
      have ha' := ha.trans_le hmono
      refine ⟨?_, g2, ?_⟩
      · have he : Real.exp (μ * (s + 1 : ℕ) / 2) = Real.exp (μ / 2) * Real.exp (μ * s / 2) := by
          rw [← Real.exp_add]; push_cast; ring_nf
        rw [he]
        refine le_trans ?_ g1
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (μ / 2)).le
        linarith only [this]
      · change E (q₀ + s + 1) / ξ (q₀ + s + 1) 0 ≤ X
        rw [div_le_iff₀ ha']
        have e1 := s1.trans (mul_le_mul_of_nonneg_right (hexc _ hδ0 (h3.trans hXD)) ha.le)
        have e2 := mul_le_mul_of_nonneg_right h3 ha.le
        have e3 := mul_le_mul_of_nonneg_left hmono hX
        linarith only [e1, e2, e3, mul_nonneg hX ha.le]
  exact phase2 S le_rfl

end QuenchedIntermittency.QuadrupoleGrowth
