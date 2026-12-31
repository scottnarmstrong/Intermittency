module

public import IntermittentField.Inviscid.Cell.Div
public import IntermittentField.Inviscid.Cell.Holder
public import IntermittentField.Inviscid.Cell.Local
public import IntermittentField.Inviscid.Bridge.Diffusivity
public import IntermittentField.Inviscid.Bridge.Cutoff
public import SpontaneousStochasticity.Bilinear.CellPairing

import SpontaneousStochasticity.Perturb.SmoothLoad
import IntermittentField.Inviscid.Coarse.ShellSum
import IntermittentField.Inviscid.PreA.AdjointField

/-!
# The deterministic pairing on one cell

`sections/07-inviscid.tex:88-92`, the deterministic half of (e.inv.cell). On the regularity event, `u`
(solution of `a_0` on `D` with zero load) and `v` (solution of `a_0^t` with load `G`) restrict to `3Q ⊆ D` and
are recentered at `c = w(z)`: `-∇·a_n∇u = ∇·F`, `-∇·a_n^t∇v = ∇·G'` with `F = (u - c)∇·δk`,
`G' = G - (v - c)∇·δk` (`ivcell_local_solution`). Given Hölder bounds `P_u`, `P_v`, `K_G` of exponent
`α = 1 - β` on `D̄`, `ivcell_pairNorm_le` and `ivcell_div_bounds` give `N(u,F) ≤ (1 + 4d⁶S) 3^{-βn} P_u` and
`N(v,G') ≤ (1 + 4d⁶S) 3^{-βn} P_v + s_n⁻¹ 3^{αn} K_G`, where `S = skewSize` is `H/σ̄_n`; SS
`bilinear_cell_pairing` then gives the pairing bound `|ν∫_Q χ∇u·∇v| ≤ ‖χ‖ |Q| σ̄_n Θ_n(Q) N(u,F) N(v,G')`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support Pairing PairingScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The divergence of a negated field. -/
theorem ivcell_matFieldDiv_neg (K : Vec d → Mat d) (x : Vec d) :
    matFieldDiv (fun x ↦ -K x) x = -matFieldDiv K x := by
  funext j
  simp only [matFieldDiv_apply, Pi.neg_apply, Matrix.neg_apply, euclideanCoordDeriv, fderiv_fun_neg,
    neg_apply, Finset.sum_neg_distrib]

/-- The skew difference `a_0 - a_n` of the coefficient fields is a `C²` skew field. -/
theorem ivcell_diff_smooth (M : ABKModel d) (hγ : 0 < M.gamma) {ω : ℤ → ShellField d}
    (hω : ω ∈ ivbridge_regEvent M) (ν : ℝ) {n : ℤ} (hn : n ≤ 0) :
    ContDiff ℝ 2 (fun y ↦ coeffField ν 0 ω y - coeffField ν n ω y) ∧
      ∀ y, matTranspose (coeffField ν 0 ω y - coeffField ν n ω y) =
        -(coeffField ν 0 ω y - coeffField ν n ω y) := by
  have hg := Gauge.lowerTailGood_of_omegaReg hγ ⟨ω, hω⟩
  rcases ivcoarse_diff_cases ν n hn ω with ⟨-, h⟩ | ⟨h, -⟩
  · have he : (fun y ↦ coeffField ν 0 ω y - coeffField ν n ω y) =
        fun y ↦ ∑ i ∈ Finset.Ioc n 0, ω i y := funext h
    refine ⟨he ▸ ContDiff.sum fun i _ ↦ (ω i).contDiff_two, fun y ↦ ?_⟩
    rw [h y]
    change (∑ i ∈ Finset.Ioc n 0, ω i y).transpose = _
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (ω i).skew y
  · exact absurd hg h

/-- The constants of (e.inv.normalization): `s⁻¹ 3^{αn} P (A + d r B) ≤ 4 d⁶ S 3^{-βn} P`. -/
private theorem ivcell_const_le [NeZero d] {s S P β : ℝ} {n : ℤ} (hs : 0 < s) (hS : 0 ≤ S)
    (hP : 0 ≤ P) :
    s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * (P * ((d : ℝ) ^ 2 * (3 : ℝ) ^ (-n) * (s * S) +
      (d : ℝ) * (3 : ℝ) ^ (n + 1) * ((d : ℝ) ^ 5 * (3 : ℝ) ^ (-(2 * n)) * (s * S)))) ≤
      4 * (d : ℝ) ^ 6 * S * ((3 : ℝ) ^ (-β * (n : ℝ)) * P) := by
  have ha : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hT : (0 : ℝ) < (3 : ℝ) ^ (-β * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h1 : (3 : ℝ) ^ ((1 - β) * (n : ℝ)) = (3 : ℝ) ^ n * (3 : ℝ) ^ (-β * (n : ℝ)) := by
    rw [show (1 - β) * (n : ℝ) = (n : ℝ) + -β * (n : ℝ) by ring, Real.rpow_add (by norm_num),
      Real.rpow_intCast]
  have h2 : (3 : ℝ) ^ (-(2 * n)) = ((3 : ℝ) ^ n)⁻¹ ^ 2 := by
    rw [zpow_neg, mul_comm, zpow_mul, zpow_two, inv_pow, sq]
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [h1, h2, zpow_neg, zpow_add_one₀ (by norm_num)]
  generalize (3 : ℝ) ^ n = a at ha ⊢
  generalize (3 : ℝ) ^ (-β * (n : ℝ)) = T at hT ⊢
  have : s⁻¹ * (a * T) * (P * ((d : ℝ) ^ 2 * a⁻¹ * (s * S) + (d : ℝ) * (a * 3) *
      ((d : ℝ) ^ 5 * (a⁻¹) ^ 2 * (s * S)))) = (T * P) * S * ((d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6) := by
    field_simp
  rw [this]
  have h6 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ hd (by norm_num)
  have hTP : 0 ≤ T * P := mul_nonneg hT.le hP
  nlinarith [mul_nonneg hTP hS, mul_nonneg (mul_nonneg hTP hS) (sub_nonneg.2 h6)]

/-- **The deterministic pairing bound on one cell** (SS (2.8) with the recentering,
`sections/07-inviscid.tex:88-92`). -/
theorem ivcell_det_pairing [NeZero d] {γ cstar : ℝ} (hc : 0 < cstar) (hγ : 0 < γ)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (Creg : ℝ)
    (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (ν : {v : ℝ // 0 < v}) {n : ℤ} (hn : n ≤ 0) (z : Vec d) {D : Set (Vec d)}
    (hU : openCube z ((3 : ℝ) ^ (n + 1)) ⊆ D)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hfin : skewSize (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) n
      (openCube z ((3 : ℝ) ^ (n + 1))) (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≠ ⊤)
    (u v : H1Function D) (G : Vec d → Vec d)
    (hu : IsDivFormWeakSolutionOn (coeffField ν.1 0 ω).toFun D u (fun _ ↦ 0))
    (hv : IsDivFormWeakSolutionOn (adjointCoeffField (coeffField ν.1 0 ω).toFun) D v G)
    (hcu : ContinuousOn u.toFun (closure D)) (hcv : ContinuousOn v.toFun (closure D))
    (hcG : ContinuousOn G (closure D)) {Pu Pv KG : ℝ} (hPu : 0 ≤ Pu) (hPv : 0 ≤ Pv) (hKG : 0 ≤ KG)
    (hu' : ∀ x ∈ closure D, ∀ y ∈ closure D,
      |u.toFun x - u.toFun y| ≤ Pu * euclideanDist x y ^ (1 - Creg * Real.sqrt γ))
    (hv' : ∀ x ∈ closure D, ∀ y ∈ closure D,
      |v.toFun x - v.toFun y| ≤ Pv * euclideanDist x y ^ (1 - Creg * Real.sqrt γ))
    (hG' : ∀ x ∈ closure D, ∀ y ∈ closure D,
      euclideanDist (G x) (G y) ≤ KG * euclideanDist x y ^ (1 - Creg * Real.sqrt γ))
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ openCube z ((3 : ℝ) ^ n)) :
    let hP := ivbridge_shellLaw M hM hc
    let β := Creg * Real.sqrt γ
    let s := sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n
    let S := (skewSize s n (openCube z ((3 : ℝ) ^ (n + 1)))
      (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y)).toReal
    |ν.1 * ∫ x in openCube z ((3 : ℝ) ^ n), χ x * vecDot (u.grad x) (v.grad x)| ≤
      (pairingTestSize n χ).toReal * (volume (openCube z ((3 : ℝ) ^ n))).toReal * s *
        (localPairingRandomScore hP Creg n ν z ω).toReal *
        ((1 + 4 * (d : ℝ) ^ 6 * S) * (3 : ℝ) ^ (-β * (n : ℝ)) * Pu) *
        ((1 + 4 * (d : ℝ) ^ 6 * S) * (3 : ℝ) ^ (-β * (n : ℝ)) * Pv +
          s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * KG) := by
  have hγM : M.gamma = γ := hM.1
  subst hγM
  intro hP β s S
  let j : OmegaReg d M.gamma := ⟨ω, hω⟩
  let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ j)
  have hs : 0 < s := (effectiveDiffusivity M.P hP n ν).2
  have hr : 0 < (3 : ℝ) ^ (n + 1) := zpow_pos (by norm_num) _
  have hU' : openCube z ((3 : ℝ) ^ (n + 1)) = Metric.ball z ((3 : ℝ) ^ (n + 1) / 2) :=
    Classical.openCube_eq_supBall z hr
  have hUo : IsOpen (openCube z ((3 : ℝ) ^ (n + 1))) := hU' ▸ Metric.isOpen_ball
  have hUc : IsCompact (closure (openCube z ((3 : ℝ) ^ (n + 1)))) :=
    hU' ▸ (Metric.isBounded_ball).isCompact_closure
  have hUcv : Convex ℝ (openCube z ((3 : ℝ) ^ (n + 1))) := hU' ▸ convex_ball _ _
  have hUcl : closure (openCube z ((3 : ℝ) ^ (n + 1))) ⊆ closure D := closure_mono hU
  obtain ⟨hK2, hKs⟩ := ivcell_diff_smooth M hγ hω ν.1 hn
  obtain ⟨hdA, hdB⟩ := ivcell_div_bounds hK2 hs n hUo hUcv hfin
  -- coefficient identities
  have hcm (m : ℤ) (x : Vec d) :
      coeffField ν.1 m ω x = ν.1 • (1 : Mat d) + Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ j) x := by
    rw [ivbridge_coeffField_split, ivbridge_cutoff_eq M hγ hω]
  have hadj (x : Vec d) : adjointCoeffField (coeffField ν.1 0 ω).toFun x =
      (ν.1 • (1 : Mat d) + -κ x) + -(coeffField ν.1 0 ω x - coeffField ν.1 n ω x) := by
    rw [ivpre_adjointField_eq ν.1 ω (Gauge.lowerTailGood_of_omegaReg hγ j) x, hcm 0, hcm n]
    simp only [neg_one_smul, κ]
    abel
  have hfwd : (coeffField ν.1 0 ω).toFun = fun x ↦ (ν.1 • (1 : Mat d) + κ x) +
      (coeffField ν.1 0 ω x - coeffField ν.1 n ω x) := funext fun x ↦ by
    rw [hcm n x]; simp only [κ]; abel
  have hcontA : ∀ i l, ContinuousOn (fun x ↦ (ν.1 • (1 : Mat d) + κ x) i l)
      (closure (openCube z ((3 : ℝ) ^ (n + 1)))) := fun i l ↦
    (continuous_const.add (Cutoff.continuous_cutoff_entry n _ i l)).continuousOn
  set K : Vec d → Mat d := fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y with hKdef
  set U := openCube z ((3 : ℝ) ^ (n + 1)) with hUdef
  have hK1 : ContDiff ℝ 1 K := hK2.of_le (by norm_num)
  have hKn : ContDiff ℝ 1 (fun x ↦ -K x) := hK1.neg
  have hKns : ∀ x, matTranspose (-K x) = -(-K x) := fun x ↦ by
    simp only [matTranspose] at hKs ⊢
    rw [Matrix.transpose_neg, hKs x]
  have hdivc (l : Fin d) : Continuous fun x ↦ matFieldDiv K x l :=
    continuous_matFieldDiv_apply (fun a b ↦ contDiff_pi.mp (contDiff_pi.mp hK1 a) b) l
  have hfin' : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hUc.measure_lt_top⟩
  have hGL : MemVectorL2 U G := (Perturb.perturb_memLp_top_of_continuousOn_closure
    hUo.measurableSet hUc (hcG.mono hUcl)).mono_exponent le_top
  have hu1 := hu
  rw [hfwd] at hu1
  have hv1 := hv
  rw [funext hadj] at hv1
  have hsu := ivcell_local_solution hUo hUc hU hK1 hKs hcontA (g := fun _ ↦ 0)
    MemLp.zero hu1 (u.toFun z)
  have hsv := ivcell_local_solution hUo hUc hU hKn hKns (A := fun x ↦ ν.1 • (1 : Mat d) + -κ x)
    (fun i l ↦ (continuous_const.add (Cutoff.continuous_cutoff_entry n _ i l).neg).continuousOn) hGL hv1 (v.toFun z)
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hβ1 : β < 1 := by linarith only [hβ]
  have hSnn : 0 ≤ S := ENNReal.toReal_nonneg
  replace hdA : ∀ x ∈ U, ‖HilbertVec.ofVec (matFieldDiv K x)‖ ≤ (d : ℝ) ^ 2 * (3 : ℝ) ^ (-n) * (s * S) := hdA
  replace hdB : ∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (matFieldDiv K x) - HilbertVec.ofVec (matFieldDiv K y)‖ ≤
      (d : ℝ) ^ 5 * (3 : ℝ) ^ (-(2 * n)) * (s * S) * euclideanDist x y := hdB
  have hB0 : 0 ≤ (d : ℝ) ^ 5 * (3 : ℝ) ^ (-(2 * n)) * (s * S) := by positivity
  have hcl (x : Vec d) (hx : x ∈ U) : x ∈ closure D := subset_closure (hU hx)
  have hdA' : ∀ x ∈ U, ‖HilbertVec.ofVec (matFieldDiv (fun x ↦ -K x) x)‖ ≤
      (d : ℝ) ^ 2 * (3 : ℝ) ^ (-n) * (s * S) := fun x hx ↦ by
    rw [ivcell_matFieldDiv_neg, ← HilbertVec.ofVecL_apply, map_neg, norm_neg, HilbertVec.ofVecL_apply]
    exact hdA x hx
  have hdB' : ∀ x ∈ U, ∀ y ∈ U, ‖HilbertVec.ofVec (matFieldDiv (fun x ↦ -K x) x) -
      HilbertVec.ofVec (matFieldDiv (fun x ↦ -K x) y)‖ ≤
      (d : ℝ) ^ 5 * (3 : ℝ) ^ (-(2 * n)) * (s * S) * euclideanDist x y := fun x hx y hy ↦ by
    rw [ivcell_matFieldDiv_neg, ivcell_matFieldDiv_neg]
    simp only [← HilbertVec.ofVecL_apply, map_neg, neg_sub_neg]
    rw [norm_sub_rev]
    simpa only [HilbertVec.ofVecL_apply] using hdB x hx y hy
  have hGd (x y : Vec d) : ‖HilbertVec.ofVec (G x) - HilbertVec.ofVec (G y)‖ = euclideanDist (G x) (G y) := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    simp only [← HilbertVec.ofVecL_apply, map_sub]
  have hnu := ivcell_pairNorm_le (z := z) (n := n) (β := β) (s := s) (P := Pu) (K := 0) hd hβ₀ hβ1 hs hPu
    hB0 (w := u.toFun) (g := fun _ ↦ 0) (Dv := matFieldDiv K)
    (fun x hx y hy ↦ hu' x (hcl x hx) y (hcl y hy)) (fun x _ y _ ↦ by simp) hdA hdB
  have hnv := ivcell_pairNorm_le (z := z) (n := n) (β := β) (s := s) (P := Pv) (K := KG) hd hβ₀ hβ1 hs hPv
    hB0 (w := v.toFun) (g := G) (Dv := matFieldDiv (fun x ↦ -K x))
    (fun x hx y hy ↦ hv' x (hcl x hx) y (hcl y hy))
    (fun x hx y hy ↦ (hGd x y).le.trans (hG' x (hcl x hx) y (hcl y hy))) hdA' hdB'
  have hFc : ContinuousOn (fun x ↦ (fun _ ↦ (0 : Vec d)) x + (u.toFun x - u.toFun z) • matFieldDiv K x)
      (closure U) := by
    refine continuousOn_pi.2 fun l ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
    exact ((hcu.mono hUcl).sub continuousOn_const).mul (hdivc l).continuousOn
  have hGc : ContinuousOn (fun x ↦ G x + (v.toFun x - v.toFun z) • matFieldDiv (fun x ↦ -K x) x)
      (closure U) := by
    refine continuousOn_pi.2 fun l ↦ ?_
    simp only [ivcell_matFieldDiv_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    exact ((continuous_apply l).comp_continuousOn (hcG.mono hUcl)).add
      (((hcv.mono hUcl).sub continuousOn_const).mul (hdivc l).continuousOn.neg)
  have hfin2 (a b : ℝ) : ENNReal.ofReal a + ENNReal.ofReal b ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hfu := ne_top_of_le_ne_top (hfin2 _ _) hnu
  have hfv := ne_top_of_le_ne_top (hfin2 _ _) hnv
  have hB := Bilinear.bilinear_cell_pairing hP Creg hβ₀ hβ ν n z j (u.restrict hUo hU) (v.restrict hUo hU) _ _ χ
    (hcu.mono hUcl) (hcv.mono hUcl) hFc hGc hsu hsv hχ hχc hχs hfu.lt_top hfv.lt_top
  have hc3 (P : ℝ) (hP : 0 ≤ P) := ivcell_const_le (d := d) (s := s) (S := S) (β := β) (n := n) hs hSnn hP
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-β * (n : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have h4 : (0 : ℝ) ≤ s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) :=
    mul_nonneg (inv_nonneg.2 hs.le) (Real.rpow_nonneg (by norm_num) _)
  have hNu : (holderPairNorm n β s U u.toFun (fun x ↦ (fun _ ↦ (0 : Vec d)) x +
      (u.toFun x - u.toFun z) • matFieldDiv K x)).toReal ≤
      (1 + 4 * (d : ℝ) ^ 6 * S) * (3 : ℝ) ^ (-β * (n : ℝ)) * Pu := by
    refine (ENNReal.toReal_mono (hfin2 _ _) hnu).trans ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg h3 hPu),
      ENNReal.toReal_ofReal (mul_nonneg h4 (by positivity))]
    nlinarith [hc3 Pu hPu]
  have hNv : (holderPairNorm n β s U v.toFun (fun x ↦ G x +
      (v.toFun x - v.toFun z) • matFieldDiv (fun x ↦ -K x) x)).toReal ≤
      (1 + 4 * (d : ℝ) ^ 6 * S) * (3 : ℝ) ^ (-β * (n : ℝ)) * Pv +
        s⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * KG := by
    refine (ENNReal.toReal_mono (hfin2 _ _) hnv).trans ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg h3 hPv),
      ENNReal.toReal_ofReal (mul_nonneg h4 (by positivity))]
    nlinarith [hc3 Pv hPv]
  have hA : 0 ≤ (pairingTestSize n χ).toReal * (volume (openCube z ((3 : ℝ) ^ n))).toReal * s *
      (localPairingRandomScore hP Creg n ν z ω).toReal := by positivity
  exact hB.trans (mul_le_mul (mul_le_mul_of_nonneg_left hNu hA) hNv ENNReal.toReal_nonneg
    (mul_nonneg hA (le_trans ENNReal.toReal_nonneg hNu)))

end IntermittentField
