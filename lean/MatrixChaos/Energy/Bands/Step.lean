module

public import MatrixChaos.Energy.Bands.Norms
public import MatrixChaos.Energy.Bands.Telescoping
import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Separable.Restart.FieldLaw
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Topology.Instances.Matrix

/-! Taking the (L^q) norm of the bandwise telescoping inequality. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β q : ℝ}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The nonnegative extended value of the Frobenius norm. -/
@[expose] noncomputable def bandsNorm (A : Matrix (Fin d) (Fin d) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (frobNorm A)

theorem bandsNorm_continuous : Continuous (bandsNorm (d := d)) :=
  ENNReal.continuous_ofReal.comp bands_frobNorm_continuous

private theorem bandsNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℝ) :
    bandsNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, bandsNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bandsNorm, frobNorm, frob]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (ENNReal.ofReal_le_ofReal (frobNorm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (frobNorm_nonneg _) (frobNorm_nonneg _)]
    exact add_le_add le_rfl ih

private theorem bandsNorm_mul_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    bandsNorm (A * B) ≤ bandsNorm A * bandsNorm B := by
  exact (ENNReal.ofReal_le_ofReal (frobNorm_mul_le A B)).trans_eq
    (ENNReal.ofReal_mul (frobNorm_nonneg _))

/-- The selected coordinates of a band have the law of the corresponding scaled coordinates
of the original chaos, also when the latter is evaluated using a joint version. -/
theorem bandsLp_observe {I : Type*} [Countable I]
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hE : IsJointVersion hX β E)
    (s t : ℝ≥0) (z : I → EuclideanSpace ℝ (Fin d))
    (F : (I → Matrix (Fin d) (Fin d) ℝ) → ℝ≥0∞) (hF : Measurable F) :
    eLpNorm' (fun ω => F (fun j => bandsChaos hX hk β s t (z j) ω)) q P =
      eLpNorm' (fun ω => F (fun j => E (t - s) ω (Real.exp (s : ℝ) • z j))) q P := by
  let f (A : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ) :=
    F (fun j => A (t - s, z j)) ^ q
  have hf : Measurable f := ENNReal.continuous_rpow_const.measurable.comp
    (hF.comp (Measurable.of_eval fun j => measurable_pi_apply (t - s, z j)))
  have hlaw := ((Separable.identDistrib_sepChaos_band_field hX hk β s).comp hf).lintegral_eq
  have hva : ∀ᵐ ω ∂P, ∀ j, E (t - s) ω (Real.exp (s : ℝ) • z j) =
      sepChaos hX β (t - s) (Real.exp (s : ℝ) • z j) ω :=
    ae_all_iff.2 fun j => hE.2 _ _
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  congr 1
  exact hlaw.trans (lintegral_congr_ae (hva.mono fun ω hω => by
    change F (fun j => sepChaos hX β (t - s) (Real.exp (s : ℝ) • z j) ω) ^ q =
      F (fun j => E (t - s) ω (Real.exp (s : ℝ) • z j)) ^ q
    simp only [hω]))

private theorem bandsLp_three (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    {s u t : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t)
    {I : Type*} (z : I → EuclideanSpace ℝ (Fin d))
    {F G H : (I → Matrix (Fin d) (Fin d) ℝ) → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) :
    eLpNorm' (fun ω => H (fun j => bandsChaos hX hk β u t (z j) ω) *
      G (fun j => bandsChaos hX hk β s u (z j) ω) *
      F (fun j => bandsChaos hX hk β 0 s (z j) ω)) q P =
    eLpNorm' (fun ω => H (fun j => bandsChaos hX hk β u t (z j) ω)) q P *
      eLpNorm' (fun ω => G (fun j => bandsChaos hX hk β s u (z j) ω)) q P *
      eLpNorm' (fun ω => F (fun j => bandsChaos hX hk β 0 s (z j) ω)) q P := by
  let a : Fin 3 → ℝ≥0 := ![u, s, 0]
  let b : Fin 3 → ℝ≥0 := ![t, u, s]
  let g : Fin 3 → (I → Matrix (Fin d) (Fin d) ℝ) → ℝ≥0∞ := ![H, G, F]
  have hab (i : Fin 3) : a i ≤ b i := by
    fin_cases i <;> simp [a, b, hsu, hut]
  have hdisj : Pairwise fun i j => b i ≤ a j ∨ b j ≤ a i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a, b]
  let Y (i : Fin 3) (ω : Ω) (j : I) := bandsChaos hX hk β (a i) (b i) (z j) ω
  have hind : iIndepFun Y P := Separable.iIndep_bands hX hk hk0 β a b hab (fun _ => z) hdisj
  have hg (i : Fin 3) : Measurable (g i) := by
    fin_cases i <;> simpa [g] using (by first | exact hH | exact hG | exact hF)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm (i : Fin 3) : Measurable (g i ∘ Y i) :=
    (hg i).comp (Measurable.of_eval fun j =>
      (sepChaos (Separable.isSepNoise_restart hX (a i) hk.1) β _ _).measurable)
  have h := bandsLp_prod hq Finset.univ (fun i => g i ∘ Y i) hm (hind.comp g hg)
  simpa [Fin.prod_univ_three, a, b, g, Y, Function.comp_def, Pi.mul_def, mul_assoc] using h

private noncomputable def bandsSuffix (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk : SatisfiesK1 k₀) (β : ℝ) (i n : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ j, bandsNorm (bandsChaos hX hk β ((i : ℝ≥0) + 1) n (z j) ω)

private noncomputable def bandsOsc (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (hk : SatisfiesK1 k₀) (β : ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ j, bandsNorm (bandsChaos hX hk β i ((i : ℝ≥0) + 1) (z j) ω -
    bandsChaos hX hk β i ((i : ℝ≥0) + 1) x ω)

private theorem bandsLp_term_le (hd : 2 ≤ d) (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {i n : ℕ} (hi : i < n) (x : EuclideanSpace ℝ (Fin d))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) :
    eLpNorm' (fun ω => bandsSuffix hX hk β i n z ω * bandsOsc hX hk β i x z ω *
      bandsNorm (E i ω x)) q P ≤
      eLpNorm' (bandsSuffix hX hk β i n z) q P * eLpNorm' (bandsOsc hX hk β i x z) q P *
        eLpNorm' (fun ω => bandsNorm (E i ω x)) q P := by
  let w : Option ℕ → EuclideanSpace ℝ (Fin d) := fun j => j.elim x z
  let F (A : Option ℕ → Matrix (Fin d) (Fin d) ℝ) := bandsNorm (A none)
  let G (A : Option ℕ → Matrix (Fin d) (Fin d) ℝ) := ⨆ j, bandsNorm (A (some j) - A none)
  let H (A : Option ℕ → Matrix (Fin d) (Fin d) ℝ) := ⨆ j, bandsNorm (A (some j))
  have hmNorm := (bandsNorm_continuous (d := d)).measurable
  let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hF : Measurable F := hmNorm.comp (measurable_pi_apply none)
  have hG : Measurable G := Measurable.iSup fun j =>
    hmNorm.comp ((measurable_pi_apply (some j)).sub (measurable_pi_apply none))
  have hH : Measurable H := Measurable.iSup fun j => hmNorm.comp (measurable_pi_apply (some j))
  have hin : ((i : ℝ≥0) + 1) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have he := bandsLp_three (β := β) hq hX hk hk0 (show (i : ℝ≥0) ≤ i + 1 from le_self_add)
    hin w hF hG hH
  let C (ω : Ω) := bandsNorm (bandsChaos hX hk β 0 i x ω)
  have hC : C =ᵐ[P] fun ω => bandsNorm (E i ω x) :=
    (bands_zero_start_ae hd hX hk hk0 hE i x).mono fun _ h => congrArg bandsNorm h
  change eLpNorm' (fun ω => bandsSuffix hX hk β i n z ω * bandsOsc hX hk β i x z ω * C ω) q P =
    eLpNorm' (bandsSuffix hX hk β i n z) q P * eLpNorm' (bandsOsc hX hk β i x z) q P *
      eLpNorm' C q P at he
  calc
    _ ≤ eLpNorm' (fun ω => bandsSuffix hX hk β i n z ω * bandsOsc hX hk β i x z ω * C ω) q P :=
      bandsLp_mono hq.le (hC.mono fun _ hw => mul_le_mul' le_rfl hw.ge)
    _ = _ := he
    _ ≤ _ := mul_le_mul' le_rfl (bandsLp_mono hq.le (hC.mono fun _ h => h.le))

private theorem bands_telescope_norm_ae (hd : 2 ≤ d)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, (⨆ j, bandsNorm (E n ω (z j) - E n ω x)) ≤
      ∑ i ∈ Finset.range n, bandsSuffix hX hk β i n z ω * bandsOsc hX hk β i x z ω *
        bandsNorm (E i ω x) := by
  filter_upwards [ae_all_iff.2 (fun j => bands_telescope_ae hd hX hk hk0 hE n x (z j))] with ω ht
  refine iSup_le fun j => ?_
  rw [ht j]
  refine (bandsNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (bandsNorm_mul_le _ _).trans (mul_le_mul' ?_ le_rfl)
  exact (bandsNorm_mul_le _ _).trans (mul_le_mul'
    (le_iSup (fun j => bandsNorm (bandsChaos hX hk β ((i : ℝ≥0) + 1) n (z j) ω)) j)
    (le_iSup (fun j => bandsNorm (bandsChaos hX hk β i ((i : ℝ≥0) + 1) (z j) ω -
      bandsChaos hX hk β i ((i : ℝ≥0) + 1) x ω)) j))

omit [IsProbabilityMeasure P] in
/-- Finite-sum inequality for the extended moment norm, raised to `min 1 q`. -/
theorem bandsLp_sum_rpow_le {ι : Type*} (hq : 0 < q) (s : Finset ι) (D : ι → Ω → ℝ≥0∞)
    (hD : ∀ i ∈ s, Measurable (D i)) :
    eLpNorm' (∑ i ∈ s, D i) q P ^ min 1 q ≤
      ∑ i ∈ s, eLpNorm' (D i) q P ^ min 1 q := by
  by_cases h : 1 ≤ q
  · simpa only [min_eq_left h, ENNReal.rpow_one] using
      (eLpNorm'_sum_le (μ := P) (fun i hi => (hD i hi).aestronglyMeasurable) h)
  have hq1 : q ≤ 1 := le_of_lt (lt_of_not_ge h)
  classical
  simp only [min_eq_right hq1, eLpNorm'_eq_lintegral_enorm, enorm_eq_self,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one, Finset.sum_apply]
  rw [← lintegral_finsetSum s (fun i hi => (hD i hi).pow_const q)]
  apply lintegral_mono
  intro ω
  clear hD
  change (∑ i ∈ s, D i ω) ^ q ≤ ∑ i ∈ s, D i ω ^ q
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1).trans (add_le_add_right ih _)

/-- The powered oscillation norm is bounded by the sum of the powered products
of the three independent band norms. -/
theorem bandsLp_telescope_rpow_le (hd : 2 ≤ d) (hq : 0 < q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) :
    eLpNorm' (fun ω => ⨆ j, bandsNorm (E n ω (z j) - E n ω x)) q P ^ min 1 q ≤
      ∑ i ∈ Finset.range n,
        (eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β ((i : ℝ≥0) + 1) n (z j) ω)) q P *
        eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β i ((i : ℝ≥0) + 1) (z j) ω -
          bandsChaos hX hk β i ((i : ℝ≥0) + 1) x ω)) q P *
        eLpNorm' (fun ω => bandsNorm (E i ω x)) q P) ^ min 1 q := by
  let D (i : ℕ) (ω : Ω) := bandsSuffix hX hk β i n z ω * bandsOsc hX hk β i x z ω *
    bandsNorm (E i ω x)
  have hn := (bandsNorm_continuous (d := d)).measurable
  let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hm (s t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
      Measurable (bandsChaos hX hk β s t y) :=
    (sepChaos (Separable.isSepNoise_restart hX s hk.1) β _ _).measurable
  have hD (i : ℕ) : Measurable (D i) := by
    have ha : Measurable (bandsSuffix hX hk β i n z) :=
      Measurable.iSup fun j => hn.comp (hm _ _ (z j))
    have hb : Measurable (bandsOsc hX hk β i x z) :=
      Measurable.iSup fun j => hn.comp ((hm _ _ (z j)).sub (hm _ _ x))
    have hc : Measurable (fun ω => bandsNorm (E i ω x)) :=
      hn.comp ((hE.1 i).comp (measurable_id.prodMk measurable_const))
    exact (ha.mul hb).mul hc
  have hm0 : 0 ≤ min 1 q := le_min zero_le_one hq.le
  calc
    _ ≤ eLpNorm' (∑ i ∈ Finset.range n, D i) q P ^ min 1 q := by
      apply ENNReal.rpow_le_rpow _ hm0
      apply bandsLp_mono hq.le
      exact (bands_telescope_norm_ae hd hX hk hk0 hE n x z).mono fun ω hw => by
        simpa only [Finset.sum_apply, D] using hw
    _ ≤ ∑ i ∈ Finset.range n, eLpNorm' (D i) q P ^ min 1 q :=
      bandsLp_sum_rpow_le hq _ D (fun i _ => hD i)
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      ENNReal.rpow_le_rpow (bandsLp_term_le hd hq hX hk hk0 hE (Finset.mem_range.mp hi) x z) hm0

/-- The oscillation norm on a countable sample is at most the sum of products of
the three independent band norms in the telescope. -/
theorem bandsLp_telescope_le (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (n : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) :
    eLpNorm' (fun ω => ⨆ j, bandsNorm (E n ω (z j) - E n ω x)) q P ≤
      ∑ i ∈ Finset.range n,
        eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β ((i : ℝ≥0) + 1) n (z j) ω)) q P *
        eLpNorm' (fun ω => ⨆ j, bandsNorm (bandsChaos hX hk β i ((i : ℝ≥0) + 1) (z j) ω -
          bandsChaos hX hk β i ((i : ℝ≥0) + 1) x ω)) q P *
        eLpNorm' (fun ω => bandsNorm (E i ω x)) q P := by
  simpa only [min_eq_left hq, ENNReal.rpow_one] using
    bandsLp_telescope_rpow_le hd (zero_lt_one.trans_le hq) hX hk hk0 hE n x z

end MatrixChaos.Energy
