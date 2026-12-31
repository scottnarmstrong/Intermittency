module

public import MatrixChaos.Composition.Double.CrossDriver.Clock
public import MatrixChaos.Composition.Double.Limit.Kernel
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import MatrixChaos.Frozen.Defs.meshIncrement
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Composition.Double.WeightedDriver.Law
import MatrixChaos.Composition.Double.CrossDriver.Gaussian
import MatrixChaos.Composition.Double.CrossDriver.Partition
import MatrixChaos.Composition.Double.CrossDriver.WeightedLimit
import MatrixChaos.Composition.TreeData.Cross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The continuous drivers in the crossover clock

The driver in `sections/07-pf-composition.tex:75` is obtained by time-changing and stopping
the pathwise weighted Jacobian. Its Euler products and the left-endpoint weighted products
of the original Jacobians converge to the same matrix in `L²`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private noncomputable def crossStop {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (t s : ℝ≥0) : ℝ≥0 :=
  ⟨crossClockStop hγ hρ t.coe_nonneg s, (crossClockStop_mem hγ hρ t.coe_nonneg s).1⟩

private theorem crossStop_min {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) (a b s r : ℝ≥0) :
    min (crossStop hγ hρ a s) (crossStop hγ hρ b r) =
    min (crossStop hγ hρ a (min s r)) (crossStop hγ hρ b (min s r)) := by
  apply NNReal.coe_injective
  simp only [NNReal.coe_min]
  apply (crossClock_strictMono hγ hρ).injective
  have he (t v : ℝ≥0) : crossClock γ ρ (crossStop hγ hρ t v) =
      min (v : ℝ) (crossClock γ ρ t) :=
    crossClock_crossClockStop hγ hρ t.coe_nonneg v.coe_nonneg
  simp only [(crossClock_strictMono hγ hρ).monotone.map_min, he, NNReal.coe_min]
  rw [min_min_min_comm (s : ℝ) _ (r : ℝ), min_min_min_comm (min (s : ℝ) r), min_self]

private theorem crossGauss_scalar
    {J B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (h : IsGaussianProcess (E := Fin m → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
      (fun r ω i => (Matrix.of.symm (B r ω i), Matrix.of.symm (J r ω i))) P) :
    IsGaussianProcess (fun (q : ℝ≥0 × (Bool × Fin m × Fin d × Fin d)) ω =>
      if q.2.1 then B q.1 ω q.2.2.1 q.2.2.2.1 q.2.2.2.2
      else J q.1 ω q.2.2.1 q.2.2.2.1 q.2.2.2.2) P := by
  let L (k l : Fin d) : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).comp
      (ContinuousLinearMap.proj (φ := fun _ : Fin d => Fin d → ℝ) k)
  let A (q : ℝ≥0 × (Bool × Fin m × Fin d × Fin d)) :
      (Fin m → (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)) →L[ℝ] ℝ :=
    (L q.2.2.2.1 q.2.2.2.2).comp ((if q.2.1 then ContinuousLinearMap.fst ℝ _ _
      else ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj (φ := fun _ : Fin m => (Fin d → Fin d → ℝ) ×
        (Fin d → Fin d → ℝ)) q.2.2.1))
  have hg := (h.comp_right Prod.fst).comp_left A
  refine hg.congr fun ⟨r, c, i, k, l⟩ => .of_forall fun ω => ?_
  cases c <;> rfl

/-- The drivers of Theorem 3.6(iv) in the `τ` clock (`07:75`). -/
theorem IsCompNoise.exists_crossEulerDriver (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) {g : ℝ≥0 → ℝ}
    (hg : ∀ v : ℝ≥0, g v = γ / (1 + ρ * Real.exp (2 * γ * v)))
    (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) (Λ : ℝ≥0)
    (ht : ∀ i, crossClock γ ρ (t i) ≤ Λ) :
    ∃ B : ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ,
      (∀ τ, Measurable (B τ)) ∧ (∀ ω, ContinuousOn (fun τ => B τ ω) (Set.Iic Λ)) ∧
      (∀ᵐ ω ∂P, B 0 ω = 0) ∧
      IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
        (fun (τ : Set.Iic Λ) ω i => Matrix.of.symm (B τ ω i)) P ∧
      HasIndepIncrements (fun τ : Set.Iic Λ => B τ) P ∧
      (∀ τ i k l, ∫ ω, B τ ω i k l ∂P = 0) ∧
      (∀ τ i j k l k' l', ∫ ω, B τ ω i k l * B τ ω j k' l' ∂P =
        ∫ s in (0 : ℝ)..τ, crossKernel (nvKer Q k l k' l') γ ρ (y i) (y j) (t i) (t j) s) ∧
      ∀ i, ∃ N : Ω → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun (n : ℕ) (ω : Ω) => ((List.range (2 ^ n)).reverse.map fun j : ℕ =>
          1 + Real.sqrt (g ((j : ℝ≥0) * t i / (2 ^ n : ℕ))) •
            meshIncrement (fun r ω => (jacobian (fun z => (W r ω z : Fin d → ℝ)) (y i))ᵀ)
              (t i) (2 ^ n) j ω).prod) atTop N ∧
        TendstoInL2 P (fun n : ℕ => eulerProduct (fun τ ω => B τ ω i) 1 Λ (2 ^ n)) atTop N := by
  have := hW.gaussian.isProbabilityMeasure
  let w (v : ℝ) := Real.sqrt (γ / (1 + ρ * Real.exp (2 * γ * v)))
  have hdpos (v : ℝ) : 0 < 1 + ρ * Real.exp (2 * γ * v) := by positivity
  have hw : ContDiff ℝ 1 w := by
    exact (contDiff_const.div (by fun_prop) fun v => (hdpos v).ne').sqrt
      (fun v => (div_pos hγ (hdpos v)).ne')
  have hw2 (v : ℝ) : w v ^ 2 = γ / (1 + ρ * Real.exp (2 * γ * v)) :=
    Real.sq_sqrt (div_pos hγ (hdpos v)).le
  obtain ⟨J, V, hJ, _, hVm, _, hVc, _, hV0, hG, hVe, hVV, hVJ⟩ :=
    hW.exists_wDriver hQ hw y
  let U (i : Fin m) (s : ℝ≥0) := crossStop hγ hρ (t i) s
  let B (s : ℝ≥0) (ω : Ω) (i : Fin m) := V (U i s) ω i
  have hU0 (i : Fin m) : U i 0 = 0 := by
    apply NNReal.coe_injective
    change crossClockStop hγ hρ _ 0 = 0
    simpa only [crossClock, intervalIntegral.integral_same] using
      crossClockStop_crossClock hγ hρ (t i).coe_nonneg le_rfl (t i).coe_nonneg
  have hBc (ω : Ω) : Continuous fun s => B s ω := by
    refine continuous_pi fun i => ((continuous_apply i).comp (hVc ω)).comp ?_
    exact ((continuous_crossClockStop hγ hρ (t i).coe_nonneg).comp
      NNReal.continuous_coe).subtype_mk _
  let I := Fin m × Fin d × Fin d
  let X (q : ℝ≥0 × I) (ω : Ω) := B q.1 ω q.2.1 q.2.2.1 q.2.2.2
  have hX : IsGaussianProcess X P := by
    exact (crossGauss_scalar hG).comp_right
      (fun (q : ℝ≥0 × I) => (U q.2.1 q.1, true, q.2))
  have hBg : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
      (fun s ω i => Matrix.of.symm (B s ω i)) P := by
    have hc := crossGaussian_collect (v := fun (s : ℝ≥0) (p : Fin m × Fin d × Fin d) => (s, p)) hX
    let L : (I → ℝ) →L[ℝ] (Fin m → Fin d → Fin d → ℝ) :=
      { toFun := fun f i k l => f (i,k,l)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact hc.comp_left (fun _ => L)
  have hBe (s : ℝ≥0) (i : Fin m) (k l : Fin d) : ∫ ω, B s ω i k l ∂P = 0 :=
    hVe (U i s) i k l
  have hBi : HasIndepIncrements B P := by
    intro n s hs
    let C (p q : I) (v : ℝ≥0) := ∫ u in (0 : ℝ)..(min (U p.1 v) (U q.1 v) : ℝ≥0),
      w u ^ 2 * nvKer Q p.2.1 p.2.2 q.2.1 q.2.2 (Real.exp u • (y p.1 - y q.1))
    have hc (v z : ℝ≥0) (p q : I) : ∫ ω, X (v,p) ω * X (z,q) ω ∂P = C p q (min v z) := by
      change ∫ ω, V (U p.1 v) ω p.1 p.2.1 p.2.2 * V (U q.1 z) ω q.1 q.2.1 q.2.2 ∂P = _
      rw [hVV, show min (U p.1 v) (U q.1 z) = min (U p.1 (min v z)) (U q.1 (min v z)) from
        crossStop_min hγ hρ (t p.1) (t q.1) v z]
    have hi := crossGaussian_indep hX (fun s p => hBe s p.1 p.2.1 p.2.2) hc
      (fun (j : Fin n) => hs (Fin.castSucc_le_succ j))
      (fun j k hjk => hs (show j.succ ≤ k.castSucc by exact_mod_cast hjk))
    exact hi.comp (fun _ (f : I → ℝ) i => Matrix.of fun k l => f (i,k,l))
      (fun _ => Measurable.of_eval fun i => Measurable.of_eval fun k =>
        Measurable.of_eval fun l => measurable_pi_apply (i,k,l))
  have hBm (s : ℝ≥0) : Measurable (B s) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).comp (hVm (U i s))
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [hV0] with ω h
    funext i
    simpa only [B, hU0] using congrFun h i
  have hBcov (s : ℝ≥0) (i j : Fin m) (k l k' l' : Fin d) :
      ∫ ω, B s ω i k l * B s ω j k' l' ∂P =
        ∫ u in (0 : ℝ)..s, crossKernel (nvKer Q k l k' l') γ ρ (y i) (y j) (t i) (t j) u := by
    change ∫ ω, V (U i s) ω i k l * V (U j s) ω j k' l' ∂P = _
    rw [hVV, integral_crossKernel hγ hρ _ _ _ (t i).coe_nonneg (t j).coe_nonneg s.coe_nonneg]
    simp only [hw2, NNReal.coe_min]
    rfl
  refine ⟨B, hBm, fun ω => (hBc ω).continuousOn, hB0, hBg.restrict _, ?_, hBe, hBcov, ?_⟩
  · intro n s hs
    exact hBi n (fun j => (s j : ℝ≥0)) (fun _ _ h => hs h)
  · intro i
    choose C hC using fun k l k' l' => hQ.bound_nvKer k l k' l'
    obtain ⟨C₀, hC₀⟩ := (Set.finite_range fun q : Fin d × Fin d × Fin d × Fin d =>
      C q.1 q.2.1 q.2.2.1 q.2.2.2).bddAbove
    have hbound (k l k' l' : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
        |nvKer Q k l k' l' z| ≤ max C₀ 0 :=
      ((hC k l k' l' z).trans (hC₀ ⟨(k,l,k',l'), rfl⟩)).trans (le_max_left _ _)
    let Sig (s : ℝ) (k l k' l' : Fin d) :=
      crossKernel (nvKer Q k l k' l') γ ρ (y i) (y i) (t i) (t i) s
    let D (s : ℝ≥0) (ω : Ω) := B s ω i
    have hD : IsEulerDriver P Λ (max C₀ 0) D Sig := by
      refine ⟨fun s => (measurable_pi_apply i).comp (hVm (U i s)), fun ω =>
        ((continuous_apply i).comp (hBc ω)).continuousOn, ?_, ?_, ?_,
        fun s _ k l => hBe s i k l, ?_, ?_, fun s _ => hBcov s i i⟩
      · filter_upwards [hB0] with ω h
        exact congrFun h i
      · exact (hBg.comp_left (fun _ => ContinuousLinearMap.proj i)).restrict _
      · intro n u hu
        exact (hBi n (fun j => (u j : ℝ≥0)) (fun _ _ h => hu h)).comp
          (fun _ M => M i) (fun _ => measurable_pi_apply i)
      · exact fun k l k' l' => measurable_crossKernel (hQ.continuous_nvKer k l k' l') hγ hρ _ _ _ _
      · exact fun s _ k l k' l' => abs_crossKernel_le (hbound k l k' l') (le_max_right _ _) _ _ _ _ _ _ _
    let f (u : ℝ≥0) := (crossClock γ ρ u).toNNReal
    have hf (u : ℝ≥0) : (f u : ℝ) = crossClock γ ρ u :=
      Real.coe_toNNReal _ (by simpa only [crossClock, intervalIntegral.integral_same] using
        (crossClock_strictMono hγ hρ).monotone u.coe_nonneg)
    have hf0 : f 0 = 0 := by simp [f, crossClock]
    have hfs : StrictMono f := fun a b hab => NNReal.coe_lt_coe.mp (by
      rw [hf, hf]
      exact crossClock_strictMono hγ hρ (by exact_mod_cast hab))
    have hLip (a b : ℝ≥0) : f b - f a ≤ γ.toNNReal * (b - a) := by
      rcases le_total a b with hab | hba
      · apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_sub (hfs.monotone hab), NNReal.coe_mul, Real.coe_toNNReal _ hγ.le,
          NNReal.coe_sub hab, hf, hf]
        exact (treeData_tau_sub_mem hγ hρ (by exact_mod_cast hab)).2
      · rw [tsub_eq_zero_of_le (hfs.monotone hba)]
        exact zero_le
    have hchg (u : ℝ≥0) (hu : u ≤ t i) : D (f u) = fun ω => V u ω i := by
      have he : U i (f u) = u := NNReal.coe_injective (by
        change crossClockStop hγ hρ _ (f u) = u
        rw [hf, crossClockStop_crossClock hγ hρ _ u.coe_nonneg (by exact_mod_cast hu)])
      funext ω
      simp only [D, B, he]
    have hst (s : ℝ≥0) (hs : f (t i) ≤ s) : D s = D (f (t i)) := by
      have he : U i s = t i := NNReal.coe_injective (by
        apply (crossClock_strictMono hγ hρ).injective
        change crossClock γ ρ (crossClockStop hγ hρ _ s) = _
        rw [crossClock_crossClockStop hγ hρ _ s.coe_nonneg, min_eq_right]
        exact (hf (t i)).symm.trans_le (NNReal.coe_le_coe.mpr hs))
      rw [hchg _ le_rfl]
      funext ω
      simp only [D, B, he]
    obtain ⟨N, hN, hN'⟩ := crossEuler_tendsto_transformed hD hf0 hfs hLip
      (show f (t i) ≤ Λ from NNReal.coe_le_coe.mp ((hf (t i)).trans_le (ht i))) hchg hst
    refine ⟨N, ?_, hN'⟩
    have hcen (r : ℝ≥0) (k l : Fin d) :
        (∫ ω, V r ω i k l ∂P) = 0 ∧ (∫ ω, J r ω i k l ∂P) = 0 := by
      refine ⟨hVe r i k l, ?_⟩
      rw [integral_congr_ae (g := fun ω => nvJac W (y i) r ω k l) ?_]
      · exact (hW.gaussian_nvJac_entries (y i)).2 (r,k,l)
      · filter_upwards [hJ r i] with ω hω
        rw [hω]
    have hJJ (r s : ℝ≥0) (k l k' l' : Fin d) :
        ∫ ω, J r ω i k l * J s ω i k' l' ∂P =
          ∫ u in (0 : ℝ)..(min r s : ℝ≥0), nvKer Q k l k' l' 0 := by
      rw [integral_congr_ae (g := fun ω => nvJac W (y i) r ω k l * nvJac W (y i) s ω k' l') ?_]
      · simpa only [sub_self, smul_zero] using hW.integral_nvJac_mul_cross hQ (y i) (y i) r s k l k' l'
      · filter_upwards [hJ r i, hJ s i] with ω hr hs
        rw [hr, hs]
    have hJV (r s : ℝ≥0) (k l k' l' : Fin d) :
        ∫ ω, J r ω i k l * V s ω i k' l' ∂P =
          ∫ u in (0 : ℝ)..(min r s : ℝ≥0), w u * nvKer Q k l k' l' 0 := by
      rw [integral_congr_ae (g := fun ω => V s ω i k' l' * J r ω i k l) (.of_forall fun _ => mul_comm _ _),
        hVJ, min_comm, sub_self]
      simp only [smul_zero]
      have hsym : nvKer Q k' l' k l 0 = nvKer Q k l k' l' 0 := by
        have h₁ := hJJ 1 1 k' l' k l
        have h₂ := hJJ 1 1 k l k' l'
        simp only [min_self, NNReal.coe_one, intervalIntegral.integral_const, sub_zero, one_smul] at h₁ h₂
        exact h₁.symm.trans ((integral_congr_ae (.of_forall fun _ => mul_comm _ _)).trans h₂)
      simp only [hsym]
    have hL := tendstoInL2_crossWeighted (J := fun r ω => J r ω i) (V := fun r ω => V r ω i) hw
      ((crossGauss_scalar hG).comp_right (fun (q : ℝ≥0 × (Bool × Fin d × Fin d)) =>
        (q.1,q.2.1,i,q.2.2)))
      hcen (le_max_right _ _) (fun k l k' l' =>
        (le_abs_self _).trans (hbound k l k' l' 0)) (fun r s p q => by
        rcases p with ⟨b, k, l⟩
        rcases q with ⟨c, k', l'⟩
        cases b <;> cases c
        · simpa only [Bool.false_eq_true, ite_false, one_mul] using hJJ r s k l k' l'
        · simpa only [Bool.false_eq_true, ite_false, ite_true, one_mul] using hJV r s k l k' l'
        · simpa only [Bool.false_eq_true, ite_false, ite_true, mul_one, sub_self, smul_zero]
            using hVJ r s i i k l k' l'
        · simpa only [ite_true, ← pow_two, sub_self, smul_zero] using hVV r s i i k l k' l') hN
    refine ⟨hL.1, fun k l => (hL.2 k l).congr fun n => eLpNorm_congr_ae ?_⟩
    filter_upwards [ae_all_iff.2 fun j : ℕ => hJ (wGrid (t i) n j) i] with ω hω
    simp only [hω]
    simp only [meshIncrement, hg, nvJac, wGrid, w, Nat.cast_add, Nat.cast_one]


end MatrixChaos
