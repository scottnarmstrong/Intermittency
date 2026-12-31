module

public import MatrixChaos.Energy.Sub.SeparatedSum
public import Mathlib.Analysis.Complex.Basic
import MatrixChaos.Energy.Sub.Cubes
import MatrixChaos.Energy.Sub.SpatialIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Spatial parity estimates for the real and imaginary parts of complex increments (`12-spectra.tex:157`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Function
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem tiltParity_finMeasure {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Bornology.IsBounded A) : IsFiniteMeasure (volume.restrict A) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using hA.measure_lt_top (μ := volume)⟩

private theorem tiltParity_integrable_rpow {U : Type*} [MeasurableSpace U] {μ : Measure U}
    {f : U → ℝ} {q : ℝ} (hq : 0 < q) (hLp : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x => |f x| ^ q) μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
    hLp.integrable_norm_rpow (by simp [hq]) ENNReal.ofReal_ne_top

private theorem tiltParity_piece {D : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hDm : Measurable (uncurry D)) {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : MeasurableSet Q) (hQb : Bornology.IsBounded Q) {q r M : ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (hvol : volume Q ≤ ENNReal.ofReal (r ^ d))
    (hD : MemLp (uncurry D) (ENNReal.ofReal q) (P.prod (volume.restrict Q)))
    (hM : ∀ x ∈ Q, (∫ ω, |D ω x| ^ q ∂P) ≤ M) :
    MemLp (fun ω => ∫ x in Q, D ω x) (ENNReal.ofReal q) P ∧
      (∫ ω, |∫ x in Q, D ω x| ^ q ∂P) ≤ (r ^ d) ^ (q - 1) * ((volume Q).toReal * M) := by
  let := tiltParity_finMeasure hQb
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hLp, hJ⟩ := Energy.memLp_spatialIntegral hq hDm hD
  have hI := (tiltParity_integrable_rpow hq0 hD).integral_prod_right
  have hMv : ∫ x in Q, (∫ ω, |D ω x| ^ q ∂P) ≤ (volume Q).toReal * M := by
    have H := integral_mono_ae hI (integrable_const M) (by
      filter_upwards [ae_restrict_mem hQ] with x hx
      exact hM x hx)
    simpa only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, uncurry_apply_pair] using H
  have hv : (volume Q).toReal ≤ r ^ d := by
    simpa only [ENNReal.toReal_ofReal (pow_nonneg hr.le _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  refine ⟨hLp, hJ.trans ?_⟩
  rw [measureReal_def, Measure.restrict_apply_univ]
  exact mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg hv (sub_nonneg.mpr hq)) hMv
    (integral_nonneg fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (by positivity)

/-- The `q`-th moment (`1 < q ≤ 2`) of `∫_A D` for a field `D` that, at each point `x`, is measurable for every σ-algebra containing
the past that makes the restarted chaos at `x` measurable, and is conditionally centred given every σ-algebra containing the past that is
independent of that chaos: split `A` into cells separated at scale `e^{-j}` and apply the separated-sum estimate. -/
theorem tiltParity_real_bound (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (j : ℕ) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {D : Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hDm : Measurable (uncurry D))
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hD : MemLp (uncurry D) (ENNReal.ofReal q) (P.prod (volume.restrict A)))
    {M : ℝ} (hM : ∀ x ∈ A, (∫ ω, |D ω x| ^ q ∂P) ≤ M) :
    let past := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) j
    letI : MeasurableSpace Ω := mΩ
    let B (x : EuclideanSpace ℝ (Fin d)) : Ω → Matrix (Fin d) (Fin d) ℝ :=
      sepChaos (Separable.isSepNoise_restart hX j (SatisfiesK2.satisfiesK1 hd hk).1)
        β 1 (Real.exp (j : ℝ) • x)
    (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m → Measurable[m] (B x) →
      Measurable[m] (fun ω => D ω x)) →
    (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m →
      Indep (MeasurableSpace.comap (B x) inferInstance) m P →
      P[(fun ω => D ω x) | m] =ᵐ[P] 0) →
    Integrable (fun ω => |∫ x in A, D ω x| ^ q) P ∧
      (∫ ω, |∫ x in A, D ω x| ^ q ∂P) ≤
        ((2 : ℝ) ^ d) ^ (q - 1) * (2 * ((Real.exp (-(j : ℝ)) ^ d) ^ (q - 1) *
          ((volume A).toReal * M))) := by
  classical
  intro past B hmeas hcenter
  let _ : MeasurableSpace Ω := mΩ
  let := tiltParity_finMeasure hAb
  let r := Real.exp (-(j : ℝ))
  have hr : 0 < r := Real.exp_pos _
  let N := ((2 : ℝ) ^ d) ^ (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨T, Q, col, hQ, hcover, hdis, hvol, hsep⟩ := Energy.exists_energy_spatial_partition hA hAb hr
  have hQA (i : Fin d → ℤ) (hi : i ∈ T) : Q i ⊆ A := by
    rw [← hcover]
    exact subset_iUnion_of_subset i (subset_iUnion_of_subset hi Subset.rfl)
  let Z (i : Fin d → ℤ) (ω : Ω) : ℝ := ∫ x in Q i, D ω x
  have hLp (i : Fin d → ℤ) (hi : i ∈ T) :
      MemLp (uncurry D) (ENNReal.ofReal q) (P.prod (volume.restrict (Q i))) :=
    hD.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (hQA i hi) le_rfl))
  have hZ (i : Fin d → ℤ) (hi : i ∈ T) :
      MemLp (Z i) (ENNReal.ofReal q) P ∧
      (∫ ω, |Z i ω| ^ q ∂P) ≤ (r ^ d) ^ (q - 1) * ((volume (Q i)).toReal * M) :=
    tiltParity_piece hDm (hQ i) (hAb.subset (hQA i hi)) hq.le hr (hvol i) (hLp i hi)
      (fun x hx => hM x (hQA i hi hx))
  let Tc (c : Fin d → Fin 2) := T.filter (fun i => col i = c)
  let W (c : Fin d → Fin 2) (ω : Ω) := ∑ i ∈ Tc c, Z i ω
  have hW (c : Fin d → Fin 2) :
      (∫ ω, |W c ω| ^ q ∂P) ≤ 2 * ∑ i ∈ Tc c, ∫ ω, |Z i ω| ^ q ∂P := by
    have H := Energy.integral_abs_sum_separated_rpow_le (hX := hX) (β := β) hd hk
      (Tc c).attach (fun i => Q i.val) (fun i => hQ i.val)
      (fun i => hAb.subset (hQA i.val (Finset.mem_filter.mp i.property).1)) j
      (fun i k hik => by
        simpa only [NNReal.coe_natCast] using hsep i.val k.val (Subtype.val_injective.ne hik)
          ((Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp k.property).2.symm))
      (f := fun _ => 1) measurable_const hDm hq hq'
      (fun i => by simpa only [one_mul, Function.uncurry_def] using hLp i.val (Finset.mem_filter.mp i.property).1)
      hmeas hcenter
    simp only [one_mul] at H
    change (∫ ω, |∑ a ∈ (Tc c).attach, Z a.val ω| ^ q ∂P) ≤
      2 * ∑ a ∈ (Tc c).attach, ∫ ω, |Z a.val ω| ^ q ∂P at H
    calc
      _ = ∫ ω, |∑ a ∈ (Tc c).attach, Z a.val ω| ^ q ∂P :=
        integral_congr_ae (.of_forall fun ω => congrArg (fun z : ℝ => |z| ^ q)
          (Finset.sum_attach (Tc c) (fun a => Z a ω)).symm)
      _ ≤ _ := H
      _ = _ := congrArg (fun z : ℝ => 2 * z)
        (Finset.sum_attach (Tc c) (fun a => ∫ ω, |Z a ω| ^ q ∂P))
  have hbW (c : Fin d → Fin 2) : Integrable (fun ω => |W c ω| ^ q) P :=
    tiltParity_integrable_rpow hq0
      (memLp_finsetSum (Tc c) fun i hi => (hZ i (Finset.mem_filter.mp hi).1).1)
  have hDsum : (fun ω => ∫ x in A, D ω x) =ᵐ[P] fun ω => ∑ i ∈ T, Z i ω := by
    have hi := (hD.integrable (by simpa using hq.le)).prod_right_ae
    filter_upwards [hi] with ω hω
    rw [← hcover, integral_biUnion_finset T (fun i _ => hQ i) (fun i _ k _ hik => hdis i k hik)]
    have hw : IntegrableOn (D ω) A volume := by
      simpa only [IntegrableOn, uncurry_apply_pair] using hω
    exact fun i hi => hw.mono_set (hQA i hi)
  have hInt : Integrable (fun ω => |∫ x in A, D ω x| ^ q) P :=
    tiltParity_integrable_rpow hq0 ((memLp_finsetSum T fun i hi => (hZ i hi).1).ae_eq hDsum.symm)
  refine ⟨hInt, ?_⟩
  rw [integral_congr_ae (hDsum.mono fun _ h => congrArg (fun x : ℝ => |x| ^ q) h)]
  have hcombine (ω : Ω) : |∑ i ∈ T, Z i ω| ^ q ≤ N * ∑ c, |W c ω| ^ q := by
    rw [← Finset.sum_fiberwise T col (Z · ω)]
    change |∑ c, W c ω| ^ q ≤ _
    refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hq0.le).trans ?_
    simpa only [N, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat] using
      Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun c => W c ω) hq.le
  calc
    _ ≤ ∫ ω, N * ∑ c, |W c ω| ^ q ∂P :=
      integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        ((integrable_finsetSum _ fun c _ => hbW c).const_mul _) (.of_forall hcombine)
    _ ≤ N * (2 * ∑ i ∈ T, ∫ ω, |Z i ω| ^ q ∂P) := by
      rw [integral_const_mul, integral_finsetSum _ (fun c _ => hbW c)]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c _ => hW c).trans_eq ?_) (by positivity)
      rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ ≤ N * (2 * ∑ i ∈ T, (r ^ d) ^ (q - 1) * ((volume (Q i)).toReal * M)) := by
      gcongr with i hi
      exact (hZ i hi).2
    _ = _ := by
      have hvolSum := measure_biUnion_finset (μ := volume) (s := T)
        (fun i _ k _ hik => hdis i k hik) (fun i _ => hQ i)
      rw [hcover] at hvolSum
      have hvolReal := congrArg ENNReal.toReal hvolSum
      rw [ENNReal.toReal_sum (fun i hi => ((hAb.subset (hQA i hi)).measure_lt_top (μ := volume)).ne)] at hvolReal
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← hvolReal]

/-- The spatial parity gain for a complex increment follows by applying the real separated-sum estimate to each
component. The two band inputs are the measurability and conditional centering of the increment after independent
bands are revealed. -/
theorem integral_norm_rpow_tiltIncrement_of_band
    (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    (j : ℕ) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) {D : Ω → EuclideanSpace ℝ (Fin d) → ℂ}
    (hDm : Measurable (uncurry D)) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2)
    (hD : MemLp (uncurry D) (ENNReal.ofReal q) (P.prod (volume.restrict A)))
    {M : ℝ} (hM : ∀ x ∈ A, Integrable (fun ω => ‖D ω x‖ ^ q) P ∧
      (∫ ω, ‖D ω x‖ ^ q ∂P) ≤ M) :
    let past := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) j
    letI : MeasurableSpace Ω := mΩ
    let B (x : EuclideanSpace ℝ (Fin d)) : Ω → Matrix (Fin d) (Fin d) ℝ :=
      sepChaos (Separable.isSepNoise_restart hX j (SatisfiesK2.satisfiesK1 hd hk).1)
        β 1 (Real.exp (j : ℝ) • x)
    (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m → Measurable[m] (B x) →
      Measurable[m] (fun ω => D ω x)) →
    (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m →
      Indep (MeasurableSpace.comap (B x) inferInstance) m P →
      P[(fun ω => (D ω x).re) | m] =ᵐ[P] 0 ∧ P[(fun ω => (D ω x).im) | m] =ᵐ[P] 0) →
    (∀ᵐ ω ∂P, IntegrableOn (D ω) A) ∧ Integrable (fun ω => ‖∫ x in A, D ω x‖ ^ q) P ∧
      (∫ ω, ‖∫ x in A, D ω x‖ ^ q ∂P) ≤
        (2 : ℝ) ^ q * (((2 : ℝ) ^ d) ^ (q - 1) * (2 * ((Real.exp (-(j : ℝ)) ^ d) ^ (q - 1) *
          ((volume A).toReal * M)))) := by
  intro past B hmeas hcenter
  let _ : MeasurableSpace Ω := mΩ
  let := tiltParity_finMeasure hAb
  let C := ((2 : ℝ) ^ d) ^ (q - 1) * (2 * ((Real.exp (-(j : ℝ)) ^ d) ^ (q - 1) *
    ((volume A).toReal * M)))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hcomp (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
      (hc : ∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m →
        Indep (MeasurableSpace.comap (B x) inferInstance) m P →
        P[(fun ω => L (D ω x)) | m] =ᵐ[P] 0) :
      Integrable (fun ω => |∫ x in A, L (D ω x)| ^ q) P ∧
        (∫ ω, |∫ x in A, L (D ω x)| ^ q ∂P) ≤ C := by
    refine tiltParity_real_bound (hX := hX) (β := β) hd hk j hA hAb
      (D := fun ω x => L (D ω x)) (L.continuous.measurable.comp hDm) hq hq' (L.comp_memLp' hD) ?_ ?_ hc
    · intro x hx
      exact (integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (hM x hx).1 (.of_forall fun ω => Real.rpow_le_rpow (abs_nonneg _) (hL _) hq0.le)).trans
        (hM x hx).2
    · exact fun x m hm hp hb => L.continuous.measurable.comp (hmeas x m hm hp hb)
  have hRe := hcomp Complex.reCLM Complex.abs_re_le_norm (fun x m hm hp hb => (hcenter x m hm hp hb).1)
  have hIm := hcomp Complex.imCLM Complex.abs_im_le_norm (fun x m hm hp hb => (hcenter x m hm hp hb).2)
  have hInt : ∀ᵐ ω ∂P, IntegrableOn (D ω) A := by
    exact (hD.integrable (by simpa using hq.le)).prod_right_ae
  let Z (ω : Ω) : ℂ := ∫ x in A, D ω x
  let R (ω : Ω) : ℝ := ∫ x in A, (D ω x).re
  let I (ω : Ω) : ℝ := ∫ x in A, (D ω x).im
  have hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (|R ω| ^ q + |I ω| ^ q) := by
    filter_upwards [hInt] with ω hω
    have hr : R ω = (Z ω).re := integral_re (𝕜 := ℂ) hω
    have hi : I ω = (Z ω).im := integral_im (𝕜 := ℂ) hω
    refine (Real.rpow_le_rpow (y := |R ω| + |I ω|) (norm_nonneg _) ?_ hq0.le).trans ?_
    · rw [hr, hi]
      exact Complex.norm_le_abs_re_add_abs_im _
    · have h := NNReal.rpow_add_le_mul_rpow_add_rpow (|R ω|).toNNReal (|I ω|).toNNReal hq.le
      simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h
  have hIR : Integrable (fun ω => |R ω| ^ q) P := hRe.1
  have hII : Integrable (fun ω => |I ω| ^ q) P := hIm.1
  have hbInt := (hIR.add hII).const_mul ((2 : ℝ) ^ (q - 1))
  have hZi : Integrable (fun ω => ‖Z ω‖ ^ q) P :=
    hbInt.mono' ((hDm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).norm
      |>.measurable.pow_const q |>.aestronglyMeasurable)
      (hbound.mono fun _ h => by rw [Real.norm_of_nonneg (by positivity)]; exact h)
  refine ⟨hInt, hZi, ?_⟩
  calc
    _ ≤ ∫ ω, (2 : ℝ) ^ (q - 1) * (|R ω| ^ q + |I ω| ^ q) ∂P :=
      integral_mono_ae hZi hbInt hbound
    _ ≤ (2 : ℝ) ^ (q - 1) * (C + C) := by
      rw [integral_const_mul, integral_add hIR hII]
      exact mul_le_mul_of_nonneg_left (add_le_add hRe.2 hIm.2) (by positivity)
    _ = _ := by
      rw [show C + C = 2 * C by ring, ← mul_assoc, ← Real.rpow_add_one two_ne_zero]
      rw [sub_add_cancel]

end MatrixChaos.Spectra
