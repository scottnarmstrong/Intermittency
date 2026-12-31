module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.IsJointVersion
import MatrixChaos.Energy.Sub.Cubes
import MatrixChaos.Energy.Sub.SeparatedSum
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The subcritical energy increment estimate. -/

public section

open MeasureTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem abs_sub_rpow_bound {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    |a - b| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (zero_le_one.trans hq)).trans ?_
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow (Real.toNNReal |a|) (Real.toNNReal |b|) hq
  simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h

private theorem abs_weight_mul_le (f a b : ℝ) (hf : |f| ≤ 1) : |f * (a - b)| ≤ |a - b| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hf

/-- The subcritical increment bound, valid also at noninteger starting times. -/
theorem integral_abs_energyIncrement_rpow_le
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hE : IsJointVersion hX β E)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet A →
      Bornology.IsBounded A → ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f →
      (∀ x, |f x| ≤ 1) → Function.support f ⊆ A → ∀ (s : ℝ≥0) (i j : Fin d),
      let Δ (ω : Ω) := energyM σS2 σΩ2 β E (s + 1) f ω i j - energyM σS2 σΩ2 β E s f ω i j
      MemLp Δ (ENNReal.ofReal q) P ∧
        (∫ ω, |Δ ω| ^ q ∂P) ≤ C * (volume A).toReal *
          Real.exp (-(q - 1) * (d - energyExponent d σS2 β * q / 2) * s) := by
  classical
  let θ := energyExponent d σS2 β * q * (q - 1) / 2
  let K := (2 : ℝ) ^ (q - 1) * (d : ℝ) ^ q * (Real.exp θ + 1)
  let N := ((2 : ℝ) ^ d) ^ (q - 1)
  let hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  have hK : 0 ≤ K := by positivity
  refine ⟨N * 2 * K, by positivity, ?_⟩
  intro A hA hAb f hfm hfb hfs s i j Δ
  let r := Real.exp (-(s : ℝ))
  obtain ⟨T, Q, col, hQ, hcover, hdis, hvol, hsep⟩ :=
    exists_energy_spatial_partition hA hAb (Real.exp_pos (-(s : ℝ)))
  have hQA (a : Fin d → ℤ) (ha : a ∈ T) : Q a ⊆ A := by
    rw [← hcover]
    exact Set.subset_iUnion_of_subset a (Set.subset_iUnion_of_subset ha Subset.rfl)
  let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := f x *
    (energyDensity σS2 σΩ2 β E (s + 1) ω x i j - energyDensity σS2 σΩ2 β E s ω x i j)
  let Z (a : Fin d → ℤ) (ω : Ω) := ∫ x in Q a, D ω x
  have hDm : Measurable (Function.uncurry D) :=
    (hfm.comp measurable_snd).mul
      ((measurable_energyDensity_apply hE (s + 1) i j).sub (measurable_energyDensity_apply hE s i j))
  have hLp {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (t : ℝ≥0) :=
    memLp_weighted_energyDensity hd hS hΩ hne hk₁ hk0 hE t (μ := μ) hfm hfb i j hq.le
  have hD {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] :
      MemLp (Function.uncurry D) (ENNReal.ofReal q) (P.prod μ) := by
    convert (hLp (μ := μ) (s + 1)).sub (hLp (μ := μ) s) using 1
    funext p
    simp only [D, Function.uncurry, mul_sub, Pi.sub_apply]
  have hfin {S : Set (EuclideanSpace ℝ (Fin d))} (hS' : Bornology.IsBounded S) :
      IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS'.measure_lt_top (μ := volume)⟩
  have hZ (a : Fin d → ℤ) (ha : a ∈ T) :
      MemLp (Z a) (ENNReal.ofReal q) P ∧
        (∫ ω, |Z a ω| ^ q ∂P) ≤ (r ^ d) ^ (q - 1) * ((volume (Q a)).toReal * (K * Real.exp (θ * s))) := by
    let := hfin (hAb.subset (hQA a ha))
    obtain ⟨hZ, hJ⟩ := memLp_spatialIntegral hq.le hDm (hD (μ := volume.restrict (Q a)))
    refine ⟨hZ, hJ.trans ?_⟩
    have hpoint (x : EuclideanSpace ℝ (Fin d)) : (∫ ω, |D ω x| ^ q ∂P) ≤ K * Real.exp (θ * s) := by
      let F (t : ℝ≥0) (ω : Ω) := energyDensity σS2 σΩ2 β E t ω x i j
      have hF (t : ℝ≥0) := integral_abs_energyDensity_rpow_le hd hS hΩ hne hk₁ hk0 hE t x i j hq.le
      have hbound : ∀ ω, |D ω x| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|F (s + 1) ω| ^ q + |F s ω| ^ q) :=
        fun ω => (Real.rpow_le_rpow (abs_nonneg _) (abs_weight_mul_le _ _ _ (hfb x))
          (zero_le_one.trans hq.le)).trans (abs_sub_rpow_bound hq.le _ _)
      calc
        _ ≤ ∫ ω, (2 : ℝ) ^ (q - 1) * (|F (s + 1) ω| ^ q + |F s ω| ^ q) ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
            (((hF _).1.add (hF _).1).const_mul _) (.of_forall hbound)
        _ ≤ (2 : ℝ) ^ (q - 1) * ((d : ℝ) ^ q * Real.exp (θ * (s + 1 : ℝ≥0)) +
            (d : ℝ) ^ q * Real.exp (θ * s)) := by
          rw [integral_const_mul, integral_add (hF (s + 1)).1 (hF s).1]
          exact mul_le_mul_of_nonneg_left (add_le_add (hF (s + 1)).2 (hF s).2) (by positivity)
        _ = _ := by
          rw [NNReal.coe_add, NNReal.coe_one, show θ * ((s : ℝ) + 1) = θ * s + θ by ring, Real.exp_add]
          dsimp only [K]
          ring
    have hI : Integrable (fun x => ∫ ω, |D ω x| ^ q ∂P) (volume.restrict (Q a)) := by
      have H := (hD (μ := volume.restrict (Q a))).integrable_norm_rpow
        (by simp [zero_lt_one.trans hq]) ENNReal.ofReal_ne_top
      simpa only [Function.uncurry, ENNReal.toReal_ofReal (zero_le_one.trans hq.le), Real.norm_eq_abs]
        using H.integral_prod_right
    have hconst := integral_mono hI (integrable_const _) hpoint
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hconst
    have hv : (volume (Q a)).toReal ≤ r ^ d := by
      change (volume (Q a)).toReal ≤ Real.exp (-(s : ℝ)) ^ d
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ Real.exp (-(s : ℝ)) ^ d by positivity)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol a)
    rw [MeasureTheory.measureReal_def, Measure.restrict_apply_univ]
    exact mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg hv (sub_nonneg.mpr hq.le)) hconst
      (integral_nonneg fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)
  have hfiniteA := hfin hAb
  have hΔ : Δ =ᵐ[P] fun ω => ∑ a ∈ T, Z a ω := by
    have ht (t : ℝ≥0) := ((hLp (μ := volume.restrict A) t).integrable
      (by simpa using hq.le)).prod_right_ae
    filter_upwards [ht (s + 1), ht s] with ω h₁ h₂
    change IntegrableOn (fun x => f x * energyDensity σS2 σΩ2 β E (s + 1) ω x i j) A at h₁
    change IntegrableOn (fun x => f x * energyDensity σS2 σΩ2 β E s ω x i j) A at h₂
    have hZ' : (∫ x in A, D ω x) = ∑ a ∈ T, Z a ω := by
      rw [← hcover, integral_biUnion_finset T (fun a _ => hQ a) (fun a _ b _ hab => hdis a b hab)]
      intro a ha
      apply IntegrableOn.mono_set _ (hQA a ha)
      convert h₁.sub h₂ using 1
      funext x
      simp only [D, mul_sub, Pi.sub_apply]
    have hA' (t : ℝ≥0) :
        (A.indicator (fun x => f x * energyDensity σS2 σΩ2 β E t ω x i j)) =
          fun x => f x * energyDensity σS2 σΩ2 β E t ω x i j := by
      funext x
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx]
      · have hz : f x = 0 := Function.notMem_support.1 (fun h => hx (hfs h))
        simp only [Set.indicator_of_notMem hx, hz, zero_mul]
    rw [← hZ']
    simp only [Δ, energyM, matrixIntegral, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hA' (s + 1), ← hA' s, integral_indicator hA, integral_indicator hA, ← integral_sub h₁ h₂]
    simp only [D, mul_sub]
  have hZsum : MemLp (fun ω => ∑ a ∈ T, Z a ω) (ENNReal.ofReal q) P :=
    memLp_finsetSum T fun a ha => (hZ a ha).1
  refine ⟨hZsum.ae_eq hΔ.symm, ?_⟩
  rw [integral_congr_ae (hΔ.mono fun ω hω => by rw [hω])]
  let Tc (c : Fin d → Fin 2) := T.filter (fun a => col a = c)
  let W (c : Fin d → Fin 2) (ω : Ω) := ∑ a ∈ Tc c, Z a ω
  have hW (c : Fin d → Fin 2) :
      (∫ ω, |W c ω| ^ q ∂P) ≤ 2 * ∑ a ∈ Tc c, ∫ ω, |Z a ω| ^ q ∂P := by
    have H := integral_abs_sum_energyIncrements_rpow_le hd hS hΩ hne hk hE
      (Tc c).attach (fun a => Q a.val) (fun a => hQ a.val)
      (fun a => hAb.subset (hQA a.val (Finset.mem_filter.mp a.property).1)) s
      (fun a b hab => hsep a.val b.val (Subtype.val_injective.ne hab)
        ((Finset.mem_filter.mp a.property).2.trans (Finset.mem_filter.mp b.property).2.symm))
      hfm hfb i j hq hq'
    change (∫ ω, |∑ a ∈ (Tc c).attach, Z a.val ω| ^ q ∂P) ≤
      2 * ∑ a ∈ (Tc c).attach, ∫ ω, |Z a.val ω| ^ q ∂P at H
    calc
      _ = ∫ ω, |∑ a ∈ (Tc c).attach, Z a.val ω| ^ q ∂P := by
        apply integral_congr_ae
        exact .of_forall fun ω => congrArg (fun z : ℝ => |z| ^ q)
          (Finset.sum_attach (Tc c) (fun a => Z a ω)).symm
      _ ≤ _ := H
      _ = _ := congrArg (fun z : ℝ => 2 * z)
        (Finset.sum_attach (Tc c) (fun a => ∫ ω, |Z a ω| ^ q ∂P))
  have hbW (c : Fin d → Fin 2) : Integrable (fun ω => |W c ω| ^ q) P := by
    have hl := memLp_finsetSum (Tc c) fun a ha => (hZ a (Finset.mem_filter.mp ha).1).1
    simpa only [W, Real.norm_eq_abs, ENNReal.toReal_ofReal (zero_le_one.trans hq.le)] using
      hl.integrable_norm_rpow (by simp [zero_lt_one.trans hq]) ENNReal.ofReal_ne_top
  have hcombine (ω : Ω) :
      |∑ a ∈ T, Z a ω| ^ q ≤ N * ∑ c, |W c ω| ^ q := by
    rw [← Finset.sum_fiberwise T col (Z · ω)]
    change |∑ c, W c ω| ^ q ≤ _
    refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (zero_le_one.trans hq.le)).trans ?_
    simpa only [N, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat] using
      Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun c => W c ω) hq.le
  calc
    _ ≤ ∫ ω, N * ∑ c, |W c ω| ^ q ∂P :=
      integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        ((integrable_finsetSum _ fun c _ => hbW c).const_mul _) (.of_forall hcombine)
    _ ≤ N * (2 * ∑ a ∈ T, ∫ ω, |Z a ω| ^ q ∂P) := by
      rw [integral_const_mul, integral_finsetSum _ (fun c _ => hbW c)]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c _ => hW c).trans_eq ?_) (by positivity)
      rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ ≤ N * (2 * ∑ a ∈ T, (r ^ d) ^ (q - 1) * ((volume (Q a)).toReal * (K * Real.exp (θ * s)))) := by
      gcongr with a ha
      exact (hZ a ha).2
    _ = _ := by
      have hv := measure_biUnion_finset (μ := volume) (s := T)
        (fun a _ b _ hab => hdis a b hab) (fun a _ => hQ a)
      rw [hcover] at hv
      have hv' := congrArg ENNReal.toReal hv
      rw [ENNReal.toReal_sum (fun a ha => ((hAb.subset (hQA a ha)).measure_lt_top (μ := volume)).ne)] at hv'
      simp_rw [← mul_assoc, mul_comm ((r ^ d) ^ (q - 1)), mul_assoc, ← Finset.sum_mul, ← hv']
      have hr : (r ^ d) ^ (q - 1) = Real.exp (-(s : ℝ) * d * (q - 1)) := by
        change (Real.exp (-(s : ℝ)) ^ d) ^ (q - 1) = _
        rw [← Real.rpow_natCast, ← Real.exp_mul, ← Real.exp_mul]
      rw [hr]
      dsimp only [θ]
      rw [show -(q - 1) * (((d : ℝ) - energyExponent d σS2 β * q / 2) * s) =
          -(s : ℝ) * d * (q - 1) + energyExponent d σS2 β * q * (q - 1) / 2 * s by ring, Real.exp_add]
      ring

end MatrixChaos.Energy
