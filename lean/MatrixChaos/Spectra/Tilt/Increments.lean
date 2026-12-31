module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.SeparatedSum
import MatrixChaos.Spectra.Tilt.SpatialMoments
import MatrixChaos.Energy.Sub.Cubes
import MatrixChaos.Energy.Sub.SpatialIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Lemma 12.5(i) (`12-spectra.tex:75`): the uniform moment bound for tilt increments. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

universe uLaw

/-- The subcritical tilt increment bound, using the QR Brownian law. -/
theorem tilt_measures_increments_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (_hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (_hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
    ∃ C : ℝ, 0 < C ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (_ : ∀ (hd : 2 ≤ d) (_hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
            {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (_hβ : β ≠ 0)
            (_hv : energyExponent d σS2 β < 2 * d)
            {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
            (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
            {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ),
            let v := energyExponent d σS2 β
            let S : Matrix (Fin d) (Fin d) ℝ :=
              Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
            let G := fun t ω => detOneFlow σS2 σΩ2 β E' t ω x * Ξ
            have hG : ∀ t ω, (G t ω).det ≠ 0 := fun t ω =>
              detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
            let L : ℝ≥0 → Ω → Fin d → ℝ := fun t ω => qrLog (G t ω) (hG t ω)
            IsDriftedBrownian L (qrDrift d hd v) S P ∧
            (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω ∈ sumZero d) ∧
            (∀ n : ℕ,
              (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
                let B := bandFlow σS2 σΩ2 β E' n (n + t) ω x (le_add_of_nonneg_right t.2)
                  (detOneFlow_det_ne_zero hE' n ω x)
                let O := qrFrame (G n ω) (hG n ω)
                have hBO : (B * O).det ≠ 0 := by
                  have hB : B.det ≠ 0 := by
                    dsimp [B, bandFlow]
                    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
                    exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
                      (inv_ne_zero (detOneFlow_det_ne_zero hE' n ω x))
                  rw [Matrix.det_mul]
                  exact mul_ne_zero hB ((Matrix.UnitaryGroup.det_isUnit
                    ⟨O, qrFrame_mem_orthogonalGroup (G n ω) (hG n ω)⟩).ne_zero)
                L (n + t) ω - L n ω = qrLog (B * O) hBO) ∧
              Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => L (n + t) ω - L n ω) inferInstance)
                (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) P ∧
              IsDriftedBrownian (fun t ω => L (n + t) ω - L n ω) (qrDrift d hd v) S P) ∧
            ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
              (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)⁻¹)⁻¹ ≤ Real.exp (L t ω i) ∧
              Real.exp (L t ω i) ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x) ∧
              |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x))),
      ∀ (θ : Fin d → ℝ) (hθmem : θ ∈ Θ)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        ∀ (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        have hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        let Iθ := qrRate d hd v hv0 (tiltPoint d hd v θ hθ)
        let weights := fun E' (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) ω x =>
          tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
            (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
        ∀ E' (hE' : IsSmoothContVersion hX β E'),
          let w := weights E' hE'
          ∀ A : Set V, MeasurableSet A → Bornology.IsBounded A →
            ∀ f : V → ℝ, Measurable f → (∀ x, |f x| ≤ A.indicator 1 x) →
              ∀ j : ℕ,
                let g := fun ω x => f x * (w (j + 1 : ℕ) ω x - w j ω x)
                let D := fun ω => |∫ x, g ω x| ^ s
                (∀ᵐ ω ∂P, Integrable (g ω) volume) ∧ Integrable D P ∧
                  ∫⁻ ω, ENNReal.ofReal (D ω) ∂P ≤
                    ENNReal.ofReal (C * (volume A).toReal *
                      Real.exp (-(s - 1) * (d - s * Iθ) * j)) := by
  classical
  intro v hv0 hΘD
  let K := (2 : ℝ) ^ (s - 1) * (Real.exp ((s - 1) * d) + 1)
  let N := ((2 : ℝ) ^ d) ^ (s - 1)
  refine ⟨N * 2 * K, by positivity, ?_⟩
  intro φ hk Ω _ P _ X hX hQR θ hθmem Ξ hΞm hΞ hθ V Iθ weights E' hE' w A hA hAb f hfm hf j g D
  let r := Real.exp (-(j : ℝ))
  have hsI : s * Iθ < d := (hΘD θ hθmem).choose_spec
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hL (x : V) (O : Matrix (Fin d) (Fin d) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) :=
    (hQR hd hS hΩ hk hX hβ hv hE' x hO).1
  have hfb (x : V) : |f x| ≤ 1 := (hf x).trans (by
    by_cases hx : x ∈ A <;> simp [hx])
  have hfz (x : V) (hx : x ∉ A) : f x = 0 := by
    have H := hf x
    rw [Set.indicator_of_notMem hx] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  obtain ⟨T, Q, col, hQ, hcover, hdis, hvol, hsep⟩ :=
    Energy.exists_energy_spatial_partition hA hAb (Real.exp_pos (-(j : ℝ)))
  have hQA (a : Fin d → ℤ) (ha : a ∈ T) : Q a ⊆ A := by
    rw [← hcover]
    exact Set.subset_iUnion_of_subset a (Set.subset_iUnion_of_subset ha Subset.rfl)
  let Z (a : Fin d → ℤ) (ω : Ω) := ∫ x in Q a, g ω x
  have hw (t : ℝ≥0) : Measurable fun p : Ω × V => w t p.1 p.2 := measurable_tiltWeight hE' t
  have hgm : Measurable (Function.uncurry g) :=
    (hfm.comp measurable_snd).mul ((hw _).sub (hw _))
  have hG {μ : Measure V} [IsFiniteMeasure μ] : MemLp (Function.uncurry g) (ENNReal.ofReal s) (P.prod μ) := by
    have H (t : ℝ≥0) := memLp_weighted_tiltWeight (hθ := hθ) (hv0 := hv0) (hΞm := hΞm)
      (hΞ := hΞ) hE' (fun x => hL x (Ξ x) (hΞ x)) t hs0 (μ := μ) hfm hfb
    convert (H (j + 1 : ℕ)).sub (H j) using 1
    funext p
    simp only [g, w, weights, Function.uncurry, mul_sub, Pi.sub_apply]
  have hfin {S : Set V} (hS' : Bornology.IsBounded S) : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS'.measure_lt_top (μ := volume)⟩
  let a := (s ^ 2 - s) * Iθ
  have ha : a ≤ (s - 1) * d := by
    calc
      _ = (s - 1) * (s * Iθ) := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsI.le (sub_nonneg.mpr hs1.le)
  have hpoint (x : V) : (∫ ω, |g ω x| ^ s ∂P) ≤ K * Real.exp (a * j) := by
    have hm (t : ℝ≥0) : Integrable (fun ω => w t ω x ^ s) P ∧
        (∫ ω, w t ω x ^ s ∂P) = Real.exp (a * t) := by
      simpa only [w, weights, tiltWeight, a, Iθ, v] using
        integral_rpow_tilt_exponential hv0 (hθ := hθ) (hL x (Ξ x) (hΞ x)) t s
    have hw0 (t : ℝ≥0) (ω : Ω) : 0 ≤ w t ω x := Real.exp_nonneg _
    have hb (ω : Ω) : |g ω x| ^ s ≤ (2 : ℝ) ^ (s - 1) * (w (j + 1 : ℕ) ω x ^ s + w j ω x ^ s) := by
      have h := NNReal.rpow_add_le_mul_rpow_add_rpow (w (j + 1 : ℕ) ω x).toNNReal
        (w j ω x).toNNReal hs1.le
      have hs : |g ω x| ≤ w (j + 1 : ℕ) ω x + w j ω x := by
        change |f x * (w (j + 1 : ℕ) ω x - w j ω x)| ≤ _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hfb x)).trans
          (by simpa only [abs_of_nonneg (hw0 _ ω)] using abs_sub (w (j + 1 : ℕ) ω x) (w j ω x))
      exact (Real.rpow_le_rpow (abs_nonneg _) hs hs0.le).trans (by
        simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
          Real.coe_toNNReal _ (hw0 _ ω)] using NNReal.coe_le_coe.mpr h)
    calc
      _ ≤ ∫ ω, (2 : ℝ) ^ (s - 1) * (w (j + 1 : ℕ) ω x ^ s + w j ω x ^ s) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
          (((hm _).1.add (hm _).1).const_mul _) (.of_forall hb)
      _ = (2 : ℝ) ^ (s - 1) * (Real.exp a + 1) * Real.exp (a * j) := by
        rw [integral_const_mul, integral_add (hm _).1 (hm _).1, (hm _).2, (hm _).2]
        push_cast
        rw [show a * ((j : ℝ) + 1) = a + a * j by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        dsimp only [K]
        gcongr
  have hZ (i : Fin d → ℤ) (hi : i ∈ T) :
      MemLp (Z i) (ENNReal.ofReal s) P ∧
        (∫ ω, |Z i ω| ^ s ∂P) ≤
          (r ^ d) ^ (s - 1) * ((volume (Q i)).toReal * (K * Real.exp (a * j))) := by
    let := hfin (hAb.subset (hQA i hi))
    obtain ⟨hp, hJ⟩ := Energy.memLp_spatialIntegral hs1.le hgm (hG (μ := volume.restrict (Q i)))
    refine ⟨hp, hJ.trans ?_⟩
    have hI : Integrable (fun x => ∫ ω, |g ω x| ^ s ∂P) (volume.restrict (Q i)) := by
      have H := (hG (μ := volume.restrict (Q i))).integrable_norm_rpow
        (by simp [hs0]) ENNReal.ofReal_ne_top
      simpa only [Function.uncurry, ENNReal.toReal_ofReal hs0.le, Real.norm_eq_abs]
        using H.integral_prod_right
    have hconst := integral_mono hI (integrable_const _) hpoint
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hconst
    have hvQ : (volume (Q i)).toReal ≤ r ^ d := by
      change (volume (Q i)).toReal ≤ Real.exp (-(j : ℝ)) ^ d
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ Real.exp (-(j : ℝ)) ^ d by positivity)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol i)
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg hvQ (sub_nonneg.mpr hs1.le)) hconst
      (integral_nonneg fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)
  let := hfin hAb
  have hgA : ∀ᵐ ω ∂P, IntegrableOn (g ω) A :=
    ((hG (μ := volume.restrict A)).integrable (by simpa using hs1.le)).prod_right_ae
  have hg0 (ω : Ω) (x : V) (hx : x ∉ A) : g ω x = 0 := by simp only [g, hfz x hx, zero_mul]
  have hg : ∀ᵐ ω ∂P, Integrable (g ω) volume := hgA.mono fun ω hω => by
    have hi : A.indicator (g ω) = g ω := Set.indicator_eq_self.mpr fun x hx => by
      by_contra hn
      exact hx (hg0 ω x hn)
    rw [← hi]
    exact hω.integrable_indicator hA
  have hΔ : (fun ω => ∫ x, g ω x) =ᵐ[P] fun ω => ∑ i ∈ T, Z i ω := hgA.mono fun ω hω => by
    change (∫ x, g ω x) = ∑ i ∈ T, Z i ω
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hg0 ω), ← hcover,
      integral_biUnion_finset T (fun i _ => hQ i) (fun i _ k _ hik => hdis i k hik)]
    exact fun i hi => hω.mono_set (hQA i hi)
  have hZsum : MemLp (fun ω => ∑ i ∈ T, Z i ω) (ENNReal.ofReal s) P :=
    memLp_finsetSum T fun i hi => (hZ i hi).1
  have hDi : Integrable D P := by
    have H := (hZsum.ae_eq hΔ.symm).integrable_norm_rpow (by simp [hs0]) ENNReal.ofReal_ne_top
    simpa only [D, Real.norm_eq_abs, ENNReal.toReal_ofReal hs0.le] using H
  refine ⟨hg, hDi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hDi (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [D]
  rw [integral_congr_ae (hΔ.mono fun _ hω => congrArg (fun z : ℝ => |z| ^ s) hω)]
  let Tc (c : Fin d → Fin 2) := T.filter (fun i => col i = c)
  let W (c : Fin d → Fin 2) (ω : Ω) := ∑ i ∈ Tc c, Z i ω
  have hW (c : Fin d → Fin 2) :
      (∫ ω, |W c ω| ^ s ∂P) ≤ 2 * ∑ i ∈ Tc c, ∫ ω, |Z i ω| ^ s ∂P := by
    have H := integral_abs_sum_tiltIncrements_rpow_le (hv0 := hv0) (hθ := hθ) (hΞm := hΞm)
      (hΞ := hΞ) hk hE' hL (Tc c).attach (fun i => Q i.val) (fun i => hQ i.val)
      (fun i => hAb.subset (hQA i.val (Finset.mem_filter.mp i.property).1)) j
      (fun i k hik => hsep i.val k.val (Subtype.val_injective.ne hik)
        ((Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp k.property).2.symm))
      hfm hfb hs1 _hs2
    change (∫ ω, |∑ a ∈ (Tc c).attach, Z a.val ω| ^ s ∂P) ≤
      2 * ∑ a ∈ (Tc c).attach, ∫ ω, |Z a.val ω| ^ s ∂P at H
    calc
      _ = ∫ ω, |∑ a ∈ (Tc c).attach, Z a.val ω| ^ s ∂P := by
        apply integral_congr_ae
        exact .of_forall fun ω => congrArg (fun z : ℝ => |z| ^ s)
          (Finset.sum_attach (Tc c) (fun a => Z a ω)).symm
      _ ≤ _ := H
      _ = _ := congrArg (fun z : ℝ => 2 * z)
        (Finset.sum_attach (Tc c) (fun a => ∫ ω, |Z a ω| ^ s ∂P))
  have hbW (c : Fin d → Fin 2) : Integrable (fun ω => |W c ω| ^ s) P := by
    have hl := memLp_finsetSum (Tc c) fun a ha => (hZ a (Finset.mem_filter.mp ha).1).1
    simpa only [W, Real.norm_eq_abs, ENNReal.toReal_ofReal (zero_le_one.trans hs1.le)] using
      hl.integrable_norm_rpow (by simp [hs0]) ENNReal.ofReal_ne_top
  have hcombine (ω : Ω) :
      |∑ a ∈ T, Z a ω| ^ s ≤ N * ∑ c, |W c ω| ^ s := by
    rw [← Finset.sum_fiberwise T col (Z · ω)]
    change |∑ c, W c ω| ^ s ≤ _
    refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (zero_le_one.trans hs1.le)).trans ?_
    simpa only [N, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Nat.cast_pow, Nat.cast_ofNat] using
      Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun c => W c ω) hs1.le
  calc
    _ ≤ ∫ ω, N * ∑ c, |W c ω| ^ s ∂P :=
      integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        ((integrable_finsetSum _ fun c _ => hbW c).const_mul _) (.of_forall hcombine)
    _ ≤ N * (2 * ∑ a ∈ T, ∫ ω, |Z a ω| ^ s ∂P) := by
      rw [integral_const_mul, integral_finsetSum _ (fun c _ => hbW c)]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun c _ => hW c).trans_eq ?_) (by positivity)
      rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ ≤ N * (2 * ∑ i ∈ T, (r ^ d) ^ (s - 1) * ((volume (Q i)).toReal * (K * Real.exp (a * j)))) := by
      gcongr with i hi
      exact (hZ i hi).2
    _ = _ := by
      have hvolSum := measure_biUnion_finset (μ := volume) (s := T)
        (fun i _ k _ hik => hdis i k hik) (fun i _ => hQ i)
      rw [hcover] at hvolSum
      have hvolReal := congrArg ENNReal.toReal hvolSum
      rw [ENNReal.toReal_sum (fun i hi => ((hAb.subset (hQA i hi)).measure_lt_top (μ := volume)).ne)] at hvolReal
      simp_rw [← mul_assoc, mul_comm ((r ^ d) ^ (s - 1)), mul_assoc, ← Finset.sum_mul, ← hvolReal]
      have hr : (r ^ d) ^ (s - 1) = Real.exp (-(j : ℝ) * d * (s - 1)) := by
        change (Real.exp (-(j : ℝ)) ^ d) ^ (s - 1) = _
        rw [← Real.rpow_natCast, ← Real.exp_mul, ← Real.exp_mul]
      rw [hr, show -(s - 1) * (((d : ℝ) - s * Iθ) * j) =
          -(j : ℝ) * d * (s - 1) + a * j by dsimp only [a]; ring, Real.exp_add]
      ring

end MatrixChaos.Spectra
