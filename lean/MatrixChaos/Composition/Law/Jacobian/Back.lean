module

public import MatrixChaos.Composition.Law.Jacobian.Law
public import MatrixChaos.Frozen.Defs.eulerProductRight
public import MatrixChaos.Frozen.Defs.compEulerBack
public import MatrixChaos.Composition.Law.Jacobian.Indep
import MatrixChaos.Composition.Law.Jacobian.Product
import MatrixChaos.Brownian.Mesh.IncrementLaw
import MatrixChaos.Composition.Instance.Driver
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The transposed Jacobian of the backward Euler scheme

For `g ≡ γ` the transposed Jacobian of the backward Euler composition of `[s, t]` in `N` steps is the
product, earliest step first, of independent factors `1 + √γ (D Δ_jW)ᵀ(Z_{j+1})`
(`jacobian_transpose_flowEuler`, `iIndepFun_jacFactor`), each with the law of
`1 + (G'_{(j+1)T/N} - G'_{jT/N})`, `T = γ (t - s)` (`identDistrib_one_add_nvJac_sub`); the products
therefore have the same law as `eulerProductRight G' T N` (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem getD_gridOn (s t : ℝ≥0) {N k : ℕ} (hk : k ≤ N) :
    (gridOn s t N).getD k 0 = s + (k : ℝ≥0) * (t - s) / N := by
  simp only [gridOn, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : k < N + 1), Option.map_some, Option.getD_some]

private theorem take_gridOn (s t : ℝ≥0) {N k : ℕ} (hk : k ≤ N) :
    (gridOn s t N).take (k + 1) = (List.range (k + 1)).map fun j : ℕ => s + (j : ℝ≥0) * (t - s) / N := by
  rw [gridOn, ← List.map_take, List.take_range, min_eq_left (by omega : k + 1 ≤ N + 1)]

/-- `jacFactor` as a matrix. -/
@[expose] noncomputable def jacFactorMat (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := jacFactor c f y

/-- The cumulative intensities of the backward Euler steps, in the order they are applied. -/
@[expose] noncomputable def backClock (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.range k, (g (t - ((j + 1 : ℕ) : ℝ≥0) * (t - s) / N)).toNNReal * ((t - s) / N)

theorem backClock_step (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N k : ℕ) :
    backClock g s t N (k + 1) = backClock g s t N k +
      (g (t - ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N)).toNNReal * ((t - s) / N) :=
  Finset.sum_range_succ _ _

theorem backClock_monotone (g : ℝ≥0 → ℝ) (s t : ℝ≥0) (N : ℕ) :
    Monotone (backClock g s t N) :=
  monotone_nat_of_le_succ fun k => by rw [backClock_step]; exact le_self_add

/-- The transposed Jacobian is the ordered product of the intensity-weighted Euler factors. -/
theorem jacobian_transpose_compEulerBack_steps (hW : IsCompNoise P W Q) (g : ℝ≥0 → ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) {N : ℕ} (hN : 0 < N) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (jacobian (fun y => (compEulerBack W g s t N ω y : Fin d → ℝ)) x)ᵀ =
      ((List.range N).map fun k =>
        jacFactorMat (Real.sqrt (g (t - (0 + ((k + 1 : ℕ) : ℝ≥0) * (t - s) / N))))
          (fun z => revNoise W t (((k + 1 : ℕ) : ℝ≥0) * (t - s) / N) ω z -
            revNoise W t ((k : ℝ≥0) * (t - s) / N) ω z)
          (flowEuler (revNoise W t) (fun _ v => Real.sqrt (g (t - v))) ((List.range (k + 1)).map
            fun j : ℕ => (0 : ℝ≥0) + (j : ℝ≥0) * (t - s) / N) ω x)).prod := by
  have hV (u : ℝ≥0) (ω : Ω) : Differentiable ℝ (revNoise W t u ω) :=
    ((hW.smooth t ω).sub (hW.smooth (t - u) ω)).differentiable (by simp)
  rw [compEulerBack_eq_flowEuler W g hst N hN]
  refine (jacobian_transpose_flowEuler (V := revNoise W t) (b := fun _ v => Real.sqrt (g (t - v))) hV _ ω
    x).trans ?_
  have hlen : (gridOn 0 (t - s) N).length - 1 = N := by simp [gridOn]
  rw [hlen]
  refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
  have hk' : k < N := List.mem_range.1 hk
  rw [getD_gridOn _ _ hk'.le, getD_gridOn _ _ (Nat.succ_le_of_lt hk'), take_gridOn _ _ hk'.le]
  simp only [jacFactorMat, jacFactor, zero_add, tsub_zero, Nat.succ_eq_add_one]


private theorem jacFactor_revNoise (hW : IsCompNoise P W Q) (c : ℝ) (t u u' : ℝ≥0) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) :
    jacFactor c (fun z => revNoise W t u' ω z - revNoise W t u ω z) y =
      (1 : Matrix (Fin d) (Fin d) ℝ) + c • (nvJac W y (t - u) ω - nvJac W y (t - u') ω) := by
  have hf (v : ℝ≥0) : DifferentiableAt ℝ (W v ω) y := ((hW.smooth v ω).differentiable (by simp)) y
  ext k l
  simp only [jacFactor, nvJac_apply_fderiv, nvJac, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  congr 2
  have : (fun z => revNoise W t u' ω z - revNoise W t u ω z) =
      fun z => W (t - u) ω z - W (t - u') ω z := by
    funext z
    simp only [revNoise]
    abel
  rw [this, fderiv_fun_sub (hf _) (hf _)]
  simp only [_root_.sub_apply, PiLp.sub_apply]

private theorem range_map_eq_ofFn {α : Type*} (N : ℕ) (g : ℕ → α) :
    (List.range N).map g = List.ofFn fun k : Fin N => g k := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- A function `Fin d → Fin d → ℝ` as a matrix, so that products are matrix products. -/
private abbrev toMat (m : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := m

private theorem measurable_prod_ofFn (N : ℕ) :
    Measurable (fun z : Fin N → Fin d → Fin d → ℝ =>
      (List.ofFn fun k => toMat (z k)).prod) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  rw [show (fun z : Fin N → Fin d → Fin d → ℝ =>
      (List.ofFn fun k => toMat (z k)).prod) =
      (fun z => ((List.ofFn fun k : Fin N => fun z : Fin N → Fin d → Fin d → ℝ =>
        toMat (z k)).map fun g => g z).prod) by
    simp only [List.map_ofFn, Function.comp_def]]
  exact List.measurable_fun_prod _ fun g hg => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
    exact measurable_pi_apply j

/-- The Jacobian of the backward scheme has the law of the right Euler product on its clock. -/
theorem identDistrib_jacobian_transpose_compEulerBack_steps (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    (g : ℝ≥0 → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) {N : ℕ}
    (hN : 0 < N) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ} (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) :
    IdentDistrib
      (fun ω => (jacobian (fun y => (compEulerBack W g s t N ω y : Fin d → ℝ)) x)ᵀ)
      (fun ω => ((List.range N).map fun k =>
        1 + (G' (backClock g s t N (k + 1)) ω - G' (backClock g s t N k) ω)).prod) P P' := by
  have := hW.gaussian.isProbabilityMeasure
  let a : ℕ → ℝ≥0 := fun j => 0 + (j : ℝ≥0) * (t - s) / N
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun _ v => Real.sqrt (g (t - v))
  let c : ℕ → ℝ := fun k => b (a k) (a (k + 1))
  let θ := backClock g s t N
  let η : ℕ → Ω' → Fin d → Fin d → ℝ := fun k ω =>
    ((1 : Matrix (Fin d) (Fin d) ℝ) + (G' (θ (k + 1)) ω - G' (θ k) ω) : Matrix (Fin d) (Fin d) ℝ)
  have ha : Monotone a := fun i j h => by dsimp only [a]; gcongr
  have haN : a N ≤ t := by
    simpa only [a, zero_add, mul_div_cancel_left₀ (t - s) (Nat.cast_ne_zero.2 hN.ne')] using
      (tsub_le_self : t - s ≤ t)
  have hfixed (k : ℕ) (hk : k < N) (y : EuclideanSpace ℝ (Fin d)) :
      IdentDistrib (γ := Matrix (Fin d) (Fin d) ℝ) (fun ω => (jacFactor (c k)
        (fun z => revNoise W t (a (k + 1)) ω z - revNoise W t (a k) ω z) y : Matrix (Fin d) (Fin d) ℝ))
        (η k) P P' := by
    have hat : a (k + 1) ≤ t := (ha (Nat.succ_le_of_lt hk)).trans haN
    have hak : a k ≤ t := (ha k.le_succ).trans hat
    let τ := (g (t - a (k + 1))).toNNReal * ((t - s) / N)
    have hlen : ((t - a k : ℝ≥0) : ℝ) - ((t - a (k + 1) : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) / N := by
      rw [NNReal.coe_sub hak, NNReal.coe_sub hat]
      simp only [a, zero_add, NNReal.coe_div, NNReal.coe_mul, Nat.cast_add, Nat.cast_one, NNReal.coe_natCast]
      push_cast
      ring
    have hτ : (τ : ℝ) = c k ^ 2 * (((t - a k : ℝ≥0) : ℝ) - ((t - a (k + 1) : ℝ≥0) : ℝ)) := by
      rw [hlen]
      simp only [τ, c, b, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal', Real.sq_sqrt']
    have hθ : θ (k + 1) = θ k + τ := by simp only [θ, backClock_step, τ, a, zero_add]
    simpa only [η, hθ, jacFactor_revNoise hW] using
      identDistrib_one_add_nvJac_sub hW hQ hC y (tsub_le_tsub_left (ha k.le_succ) t)
        (c k) hG' (θ k) τ hτ
  obtain ⟨hi, hm, hmeas⟩ := iIndepFun_jacFactor_steps (b := b)
    (hW.isFlowDriver_rev hd hQ t) ha haN c x (μ := fun k => P'.map (η k))
    (fun k hk y => (hfixed k hk y).map_eq)
  have hηi : iIndepFun (fun k : Fin N => η k) P' :=
    ((hG'.indepIncrements.nat (backClock_monotone g s t N)).precomp Fin.val_injective).comp
      (fun _ m => ((1 : Matrix (Fin d) (Fin d) ℝ) + m : Matrix (Fin d) (Fin d) ℝ))
      (fun _ => measurable_id.const_add _)
  have hξη (k : Fin N) : IdentDistrib (fun ω => jacFactor (c k)
      (fun z => revNoise W t (a (k + 1)) ω z - revNoise W t (a k) ω z)
      (flowEuler (revNoise W t) b ((List.range (k + 1)).map a) ω x)) (η k) P P' :=
    ⟨(hmeas k).aemeasurable, (hfixed k k.isLt x).aemeasurable_snd, hm k⟩
  have hfin := (IdentDistrib.pi hξη hi hηi).comp (measurable_prod_ofFn (d := d) N)
  convert hfin using 1
  · funext ω
    rw [jacobian_transpose_compEulerBack_steps hW g hst hN, range_map_eq_ofFn]
    simp only [a, b, c, jacFactorMat, zero_add, Function.comp_apply]
  · funext ω
    rw [range_map_eq_ofFn]
    rfl


end MatrixChaos
