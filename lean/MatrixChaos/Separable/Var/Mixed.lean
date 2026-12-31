module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.sepChaos
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.Moments.Limit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-! # The mixed moment of separable chaos and its driving noise

At one Euler step the only new mixed moment is the covariance of the two new
increments multiplied by the mean of the earlier product. The earlier product
has mean the identity, so the increment covariances telescope.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]


private theorem mixed_step
    {U D : Ω → Matrix (Fin d) (Fin d) ℝ} {Y W : Ω → ℝ}
    (hind : IndepFun (fun ω => (U ω, Y ω)) (fun ω => (D ω, W ω)) P)
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hD : ∀ i j, MemLp (fun ω => D ω i j) 2 P)
    (hY : MemLp Y 2 P) (hW : MemLp W 2 P)
    (hmean : matrixIntegral P U = 1)
    (hDc : ∀ i j, ∫ ω, D ω i j ∂P = 0)
    (hWc : ∫ ω, W ω ∂P = 0) (i j : Fin d) :
    (∫ ω, ((1 + D ω) * U ω) i j * (Y ω + W ω) ∂P) =
      (∫ ω, U ω i j * Y ω ∂P) + ∫ ω, D ω i j * W ω ∂P := by
  classical
  have hm (r s : Fin d) : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A r s :=
    (measurable_pi_apply s).comp (measurable_pi_apply r)
  have hc (r s : Fin d) : (∫ ω, U ω r s ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) r s :=
    congr_fun (congr_fun hmean r) s
  have h1i : Integrable (fun ω => U ω i j * W ω) P := (hU i j).integrable_mul hW
  have h1 : (∫ ω, U ω i j * W ω ∂P) = 0 := by
    have hh : IndepFun (fun ω => U ω i j) W P :=
      hind.comp ((hm i j).comp measurable_fst) measurable_snd
    rw [hh.integral_fun_mul_eq_mul_integral (hU i j).aestronglyMeasurable
      hW.aestronglyMeasurable, hWc, mul_zero]
  have h2 (r : Fin d) :
      Integrable (fun ω => (U ω r j * Y ω) * D ω i r) P ∧
        (∫ ω, (U ω r j * Y ω) * D ω i r ∂P) = 0 := by
    have hh : IndepFun (fun ω => U ω r j * Y ω) (fun ω => D ω i r) P :=
      hind.comp (((hm r j).comp measurable_fst).mul measurable_snd)
      ((hm i r).comp measurable_fst)
    have h := (hU r j).integrable_mul hY
    have h' := (hD i r).integrable one_le_two
    exact ⟨hh.integrable_mul h h', by
      rw [hh.integral_fun_mul_eq_mul_integral h.aestronglyMeasurable h'.aestronglyMeasurable,
        hDc, mul_zero]⟩
  have h3 (r : Fin d) :
      Integrable (fun ω => U ω r j * (D ω i r * W ω)) P ∧
        (∫ ω, U ω r j * (D ω i r * W ω) ∂P) =
          (1 : Matrix (Fin d) (Fin d) ℝ) r j * ∫ ω, D ω i r * W ω ∂P := by
    have hh : IndepFun (fun ω => U ω r j) (fun ω => D ω i r * W ω) P :=
      hind.comp ((hm r j).comp measurable_fst)
      (((hm i r).comp measurable_fst).mul measurable_snd)
    have h := (hU r j).integrable one_le_two
    have h' := (hD i r).integrable_mul hW
    exact ⟨hh.integrable_mul h h', by
      rw [hh.integral_fun_mul_eq_mul_integral h.aestronglyMeasurable h'.aestronglyMeasurable, hc]⟩
  have he (ω : Ω) : ((1 + D ω) * U ω) i j * (Y ω + W ω) =
      (U ω i j * Y ω + U ω i j * W ω) +
        ∑ r, ((U ω r j * Y ω) * D ω i r + U ω r j * (D ω i r * W ω)) := by
    rw [add_mul, one_mul, Matrix.add_apply, add_mul, Matrix.mul_apply]
    simp only [Finset.sum_mul, mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp_rw [he]
  have h0i : Integrable (fun ω => U ω i j * Y ω) P := (hU i j).integrable_mul hY
  have hsum : Integrable (fun ω => ∑ r, ((U ω r j * Y ω) * D ω i r +
      U ω r j * (D ω i r * W ω))) P :=
    integrable_finsetSum _ fun r _ => (h2 r).1.fun_add (h3 r).1
  rw [integral_add (h0i.fun_add h1i) hsum,
    integral_add h0i h1i, h1, add_zero,
    integral_finsetSum _ (fun r _ => (h2 r).1.fun_add (h3 r).1)]
  simp_rw [fun r => integral_add (h2 r).1 (h3 r).1, fun r => (h2 r).2,
    fun r => (h3 r).2, zero_add, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

omit [IsProbabilityMeasure P] in
private theorem sep_step_indep (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ≥0} (hab : a ≤ b) {π : List ℝ≥0}
    (hπ : IsPartition a π) (k l : Fin d) :
    IndepFun
      (fun ω => (eulerProd (fun s ω => β • X s ω x) π ω, X a ω y k l))
      (fun ω => (β • (X b ω x - X a ω x), (X b ω y - X a ω y) k l)) P := by
  let past := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) a
  let future := ⨆ r : ℝ≥0,
    MeasurableSpace.comap (fun ω z => X (a + r) ω z - X a ω z) inferInstance
  have hsub : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hp (s : ℝ≥0) (hs : s ≤ a) (z : EuclideanSpace ℝ (Fin d)) : Measurable[past] fun ω => X s ω z :=
    (measurable_pi_apply z).comp (Measurable.of_comap_le
      (le_sup_of_le_left (le_iSup₂ (f := fun u (_ : u ≤ a) =>
        MeasurableSpace.comap (X u) inferInstance) s hs)))
  have hpU : Measurable[past] (eulerProd (fun s ω => β • X s ω x) π) := by
    refine measurable_eulerProd _ fun p h => ?_
    have hp' := List.of_mem_zip h
    exact ((hp p.2 (hπ.le_of_mem (List.mem_of_mem_tail hp'.2)) x).const_smul β).fun_sub
      ((hp p.1 (hπ.le_of_mem hp'.1) x).const_smul β)
  have hf (z : EuclideanSpace ℝ (Fin d)) : Measurable[future] fun ω => X b ω z - X a ω z := by
    have hm : Measurable[future] fun ω z => X (a + (b - a)) ω z - X a ω z :=
      Measurable.of_comap_le (le_iSup (fun r : ℝ≥0 =>
        MeasurableSpace.comap (fun ω z => X (a + r) ω z - X a ω z) inferInstance) (b - a))
    rw [add_tsub_cancel_of_le hab] at hm
    exact hm.eval
  have hm : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A k l :=
    (measurable_pi_apply l).comp (measurable_pi_apply k)
  rw [IndepFun_iff_Indep]
  have hind : @Indep Ω future past mΩ P :=
    @IsSepNoise.indep_increments_past d Ω mΩ P X σS2 σΩ2 k₀ hX a
  exact @indep_of_indep_of_le Ω _ _ _ _ mΩ P hind.symm
    (hpU.prodMk (hm.comp (hp a le_rfl y))).comap_le
    (((hf x).const_smul β).prodMk (hm.comp (hf y))).comap_le

private theorem sep_euler_entry_mul_noise (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk₀1 : k₀ 0 = 1) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} {π : List ℝ≥0}
    (hπ : IsPartition t π) (i j k l : Fin d) :
    (∫ ω, eulerProd (fun s ω => β • X s ω x) π ω i j * X t ω y k l ∂P) =
      β * isoTensor d σS2 σΩ2 i j k l * kernelK k₀ t x y := by
  refine IsPartition.induction (motive := fun t π =>
    (∫ ω, eulerProd (fun s ω => β • X s ω x) π ω i j * X t ω y k l ∂P) =
      β * isoTensor d σS2 σΩ2 i j k l * kernelK k₀ t x y) ?_ ?_ hπ
  · simp only [eulerProd_singleton, integral_const_mul, hX.centred, mul_zero,
      kernelK, NNReal.coe_zero, intervalIntegral.integral_same]
  · intro a b π hπa hab ih
    let driver := (hX.isSlBrownian_apply hk₀1 x).isEulerDriver β b
    let driverY := (hX.isSlBrownian_apply hk₀1 y).isEulerDriver 1 b
    have hU (i j : Fin d) := driver.memLp_eulerProd
      (π := π) (fun _ hs => (hπa.le_of_mem hs).trans hab.le) i j (p := 2) ENNReal.ofNat_ne_top
    have hD (i j : Fin d) :
        MemLp (fun ω => (β • (X b ω x - X a ω x)) i j) 2 P := by
      simpa only [smul_sub] using driver.memLp_increment hab.le le_rfl i j
        (p := 2) ENNReal.ofNat_ne_top
    have hY : MemLp (fun ω => X a ω y k l) 2 P := by
      simpa only [one_smul] using driverY.memLp_apply hab.le k l (p := 2) ENNReal.ofNat_ne_top
    have hW : MemLp (fun ω => (X b ω y - X a ω y) k l) 2 P := by
      simpa only [one_smul] using driverY.memLp_increment hab.le le_rfl k l
        (p := 2) ENNReal.ofNat_ne_top
    have hmean := (driver.integrable_eulerProd (hπa.2.2.imp le_of_lt)
      (fun _ hs => (hπa.le_of_mem hs).trans hab.le)).2
    have hDc (i j : Fin d) : ∫ ω, (β • (X b ω x - X a ω x)) i j ∂P = 0 := by
      simpa only [smul_sub] using driver.integral_increment hab.le le_rfl i j
    have hWc : ∫ ω, (X b ω y - X a ω y) k l ∂P = 0 := by
      simpa only [one_smul] using driverY.integral_increment hab.le le_rfl k l
    have hs := mixed_step (sep_step_indep hX β x y hab.le hπa k l) hU hD hY hW hmean hDc hWc i j
    have hw (ω : Ω) : X a ω y k l + (X b ω y - X a ω y) k l = X b ω y k l := by
      rw [Matrix.sub_apply, add_sub_cancel]
    simp only [hw] at hs
    simp only [eulerProd_concat (B := fun s ω => β • X s ω x) hπa.2.1, ← smul_sub]
    rw [hs, ih]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
      hX.integral_increment_mul hab.le]
    ring

/-- Pairing the limiting Euler product with the noise extracts its linear term. -/
theorem sepChaos_integral_entry_mul_noise
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) {t : ℝ≥0} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    (∫ ω, sepChaos hX β t x ω i j * X t ω y k l ∂P) =
      β * isoTensor d σS2 σΩ2 i j k l * kernelK k₀ t x y := by
  let f (n : ℕ) (ω : Ω) := eulerProduct (fun s ω => X s ω x) β t (2 ^ n) ω i j
  let g (ω : Ω) := X t ω y k l
  let L (ω : Ω) := sepChaos hX β t x ω i j
  have hL := (sepChaos_spec hX β t x).1
  have hf (n : ℕ) : MemLp (f n) 2 P := by
    dsimp only [f]
    rw [eulerProduct_eq_eulerProd]
    exact ((hX.isSlBrownian_apply hk₀1 x).isEulerDriver β t).memLp_eulerProd
      (fun _ hs => (isPartition_uniformPartition ht (by positivity : 0 < 2 ^ n)).le_of_mem hs)
      i j ENNReal.ofNat_ne_top
  have hg : MemLp g 2 P := ((hX.isSlBrownian_apply hk₀1 y).cov t).1 k l |>.1
  have hconv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf L (hL.1 i j)).2 (hL.2 i j)
  have h := hconv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hg.toLp g))
  have he {u : Ω → ℝ} (hu : MemLp u 2 P) :
      inner ℝ (hu.toLp u) (hg.toLp g) = ∫ ω, u ω * g ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with ω huω hgω
    rw [huω, hgω, RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [he] at h
  have heuler (n : ℕ) : (∫ ω, f n ω * g ω ∂P) =
      β * isoTensor d σS2 σΩ2 i j k l * kernelK k₀ t x y := by
    simp only [f, g, eulerProduct_eq_eulerProd]
    exact sep_euler_entry_mul_noise hX hk₀1 β x y
      (isPartition_uniformPartition ht (by positivity)) i j k l
  simp_rw [heuler] at h
  exact (tendsto_nhds_unique tendsto_const_nhds h).symm

end MatrixChaos.Separable
