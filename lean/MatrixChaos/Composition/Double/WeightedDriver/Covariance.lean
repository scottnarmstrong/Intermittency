module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Covariances of finite weighted increments

A finite linear combination of increments is represented by its step function on time.
Covariances of two such combinations are integrals of the product of those step functions
against the covariance density.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace MatrixChaos

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The deterministic coefficient of a finite sum of weighted increments. -/
@[expose] noncomputable def wStepCoeff {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (a b : ι → ℝ≥0) (s : ℝ) : ℝ :=
  ∑ j ∈ I, (Ioc (a j : ℝ) (b j : ℝ)).indicator (fun _ => c j) s

private theorem wLevel_integrable {K : ℝ → ℝ} (hK : Continuous K) (a b : ℝ≥0) :
    Integrable ((Ioc (a : ℝ) (b : ℝ)).indicator K) volume :=
  ((hK.intervalIntegrable (a : ℝ) (b : ℝ)).1).integrable_indicator measurableSet_Ioc

private theorem wLevel_diff {a b : ℝ≥0} (hab : a ≤ b) (s : ℝ) :
    (Ioc 0 (b : ℝ)).indicator (fun _ => (1 : ℝ)) s -
      (Ioc 0 (a : ℝ)).indicator (fun _ => (1 : ℝ)) s =
    (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => (1 : ℝ)) s := by
  have ha : (0 : ℝ) ≤ a := a.coe_nonneg
  have h : (a : ℝ) ≤ b := NNReal.coe_le_coe.mpr hab
  by_cases hs : 0 < s
  · rcases le_or_gt s (a : ℝ) with hsa | hsa
    · simp [indicator, mem_Ioc, hs, hsa, hsa.trans h, not_lt.mpr hsa]
    · by_cases hsb : s ≤ (b : ℝ) <;>
        simp [indicator, mem_Ioc, hs, hsa, not_le.mpr hsa, hsb]
  · have hs' : ¬(a : ℝ) < s := fun hs' => hs (ha.trans_lt hs')
    simp [indicator, mem_Ioc, hs, hs']

private theorem wLevel_mul_apply (K : ℝ → ℝ) (a b : ℝ≥0) (s : ℝ) :
    ((Ioc 0 (a : ℝ)).indicator (fun _ => (1 : ℝ)) s *
        (Ioc 0 (b : ℝ)).indicator (fun _ => (1 : ℝ)) s) * K s =
      (Ioc 0 ((min a b : ℝ≥0) : ℝ)).indicator K s := by
  by_cases ha : 0 < s ∧ s ≤ (a : ℝ) <;> by_cases hb : 0 < s ∧ s ≤ (b : ℝ)
  all_goals
    have hm : (0 < s ∧ s ≤ (a : ℝ) ∧ s ≤ (b : ℝ)) ↔
        (0 < s ∧ s ≤ (a : ℝ)) ∧ (0 < s ∧ s ≤ (b : ℝ)) := by tauto
    simp [indicator, mem_Ioc, NNReal.coe_min, hm, ha, hb]

private theorem wLevel_integral_mul (K : ℝ → ℝ) (a b : ℝ≥0) :
    (∫ s, ((Ioc 0 (a : ℝ)).indicator (fun _ => (1 : ℝ)) s *
        (Ioc 0 (b : ℝ)).indicator (fun _ => (1 : ℝ)) s) * K s) =
      ∫ s in (0 : ℝ)..(min a b : ℝ≥0), K s := by
  rw [intervalIntegral.integral_of_le (min a b).coe_nonneg, ← integral_indicator measurableSet_Ioc]
  simp only [wLevel_mul_apply]

private theorem wIncrement_cov {U V : ℝ≥0 → Ω → ℝ} {K : ℝ → ℝ} (hK : Continuous K)
    (hU : ∀ t, MemLp (U t) 2 P) (hV : ∀ t, MemLp (V t) 2 P)
    (hUV : ∀ r r', (∫ ω, U r ω * V r' ω ∂P) =
      ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), K s)
    {a b a' b' : ℝ≥0} (hab : a ≤ b) (hab' : a' ≤ b') :
    (∫ ω, (U b ω - U a ω) * (V b' ω - V a' ω) ∂P) =
    ∫ s, ((Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => (1 : ℝ)) s *
      (Ioc (a' : ℝ) (b' : ℝ)).indicator (fun _ => (1 : ℝ)) s) * K s := by
  let L (a b : ℝ≥0) (s : ℝ) :=
    ((Ioc 0 (a : ℝ)).indicator (fun _ => (1 : ℝ)) s *
      (Ioc 0 (b : ℝ)).indicator (fun _ => (1 : ℝ)) s) * K s
  have hL (a b : ℝ≥0) : Integrable (L a b) := by
    refine (wLevel_integrable hK 0 (min a b)).congr (.of_forall fun s => ?_)
    exact (wLevel_mul_apply K a b s).symm
  have hprod (c e : ℝ≥0) : Integrable (fun ω => U c ω * V e ω) P :=
    (hU c).integrable_mul (hV e)
  simp only [sub_mul, mul_sub]
  have hsub {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
      (∫ ω, f ω - g ω ∂P) = (∫ ω, f ω ∂P) - ∫ ω, g ω ∂P := integral_sub hf hg
  rw [hsub (f := fun ω => U b ω * V b' ω - U a ω * V b' ω)
    (g := fun ω => U b ω * V a' ω - U a ω * V a' ω)
    ((hprod b b').sub (hprod a b')) ((hprod b a').sub (hprod a a')),
    hsub (hprod b b') (hprod a b'), hsub (hprod b a') (hprod a a')]
  simp_rw [hUV, ← wLevel_integral_mul K]
  change ((∫ s, L b b' s) - ∫ s, L a b' s) - ((∫ s, L b a' s) - ∫ s, L a a' s) = _
  have hsubR {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
      (∫ s, f s - g s) = (∫ s, f s) - ∫ s, g s := integral_sub hf hg
  rw [← hsubR (hL b b') (hL a b'), ← hsubR (hL b a') (hL a a'),
    ← hsubR (f := fun s => L b b' s - L a b' s)
      (g := fun s => L b a' s - L a a' s) ((hL b b').sub (hL a b')) ((hL b a').sub (hL a a'))]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only [L]
  rw [← wLevel_diff hab s, ← wLevel_diff hab' s]
  ring

/-- The covariance of two finite weighted sums over increasing cells. -/
theorem integral_wStep_mul {ι κ : Type*} {U V : ℝ≥0 → Ω → ℝ} {K : ℝ → ℝ}
    (hK : Continuous K) (hU : ∀ t, MemLp (U t) 2 P) (hV : ∀ t, MemLp (V t) 2 P)
    (hUV : ∀ r r', (∫ ω, U r ω * V r' ω ∂P) =
      ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), K s)
    (I : Finset ι) (J : Finset κ) (c : ι → ℝ) (e : κ → ℝ)
    {a b : ι → ℝ≥0} {a' b' : κ → ℝ≥0}
    (hab : ∀ i ∈ I, a i ≤ b i) (hab' : ∀ j ∈ J, a' j ≤ b' j) :
    (∫ ω, (∑ i ∈ I, c i * (U (b i) ω - U (a i) ω)) *
      (∑ j ∈ J, e j * (V (b' j) ω - V (a' j) ω)) ∂P) =
    ∫ s, (wStepCoeff I c a b s * wStepCoeff J e a' b' s) * K s := by
  let X i (ω : Ω) := c i * (U (b i) ω - U (a i) ω)
  let Y j (ω : Ω) := e j * (V (b' j) ω - V (a' j) ω)
  let L i j (s : ℝ) :=
    ((Ioc (a i : ℝ) (b i : ℝ)).indicator (fun _ => c i) s *
      (Ioc (a' j : ℝ) (b' j : ℝ)).indicator (fun _ => e j) s) * K s
  have hL (i j) : Integrable (L i j) := by
    let A := Ioc (a i : ℝ) (b i : ℝ)
    let B := Ioc (a' j : ℝ) (b' j : ℝ)
    refine (((wLevel_integrable hK (a i) (b i)).indicator (show MeasurableSet B from measurableSet_Ioc)).const_mul
      (c i * e j)).congr (.of_forall fun s => ?_)
    by_cases ha : s ∈ A <;> by_cases hb : s ∈ B <;>
      simp only [A, B] at ha hb
    all_goals simp [L, B, indicator_of_mem, indicator_of_notMem, ha, hb]
  have hX i : MemLp (X i) 2 P := ((hU _).sub (hU _)).const_mul _
  have hY j : MemLp (Y j) 2 P := ((hV _).sub (hV _)).const_mul _
  change (∫ ω, (∑ i ∈ I, X i ω) * (∑ j ∈ J, Y j ω) ∂P) = _
  simp only [Finset.sum_mul, Finset.mul_sum, wStepCoeff]
  change (∫ ω, ∑ j ∈ J, ∑ i ∈ I, X i ω * Y j ω ∂P) =
    ∫ s, ∑ j ∈ J, ∑ i ∈ I, L i j s
  have hXY (i j) : Integrable (fun ω => X i ω * Y j ω) P := (hX i).integrable_mul (hY j)
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ (fun i _ => hXY i j)),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hL i j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (fun i _ => hXY i j),
    integral_finsetSum _ (fun i _ => hL i j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hXeq (ω : Ω) : X i ω * Y j ω = (c i * e j) *
      ((U (b i) ω - U (a i) ω) * (V (b' j) ω - V (a' j) ω)) := by dsimp [X, Y]; ring
  simp only [hXeq]
  rw [integral_const_mul, wIncrement_cov hK hU hV hUV (hab i hi) (hab' j hj), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hs : s ∈ Ioc (a i : ℝ) (b i : ℝ) <;> by_cases ht : s ∈ Ioc (a' j : ℝ) (b' j : ℝ)
  all_goals
    simp only [mem_Ioc] at hs ht
    simp [L, indicator, mem_Ioc, hs, ht]

end MatrixChaos
