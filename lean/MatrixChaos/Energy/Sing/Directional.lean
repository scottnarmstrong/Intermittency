module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyExponent
public import Mathlib.MeasureTheory.Measure.WithDensity
import MatrixChaos.Energy.Sing.Peyriere
import MatrixChaos.Energy.Sub.DensityBounds
import MatrixChaos.Energy.Sub.Moment
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Common.FieldLaw.Field
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Frozen.tendsto_energyM_energyLimit
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! At an integer time the Peyrière measure for a diagonal energy entry has the finite-time
energy density on the product of the time filtration and the spatial Borel sigma-algebra. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit mΩ [IsProbabilityMeasure P] in
private theorem energySing_diag_nonneg (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : 0 ≤ energyDensity σS2 σΩ2 β E t ω x i i :=
  ((posSemidef_conjTranspose_mul_self (E t ω x)).smul (Real.exp_nonneg _)).diag_nonneg

omit [IsProbabilityMeasure P] in
private theorem energySing_withDensity_apply
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsSymPosRadon μ ρ)
    {D A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hD : Bornology.IsBounded D)
    (i : Fin d) :
    ((μ.restrict D).withDensity fun x => ENNReal.ofReal (ρ x i i)) A =
      ENNReal.ofReal (symRadonApply μ ρ (A ∩ D) i i) := by
  let := h.locallyFinite
  let : IsFiniteMeasure (μ.restrict (A ∩ D)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hD.subset inter_subset_right).measure_lt_top⟩
  have hm : Measurable (fun x => ρ x i i) := h.measurable.eval.eval
  have hdi : Integrable (fun x => ρ x i i) (μ.restrict (A ∩ D)) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using h.abs_apply_le_one x i i)
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA, ←
    ofReal_integral_eq_lintegral_ofReal hdi (.of_forall fun x => (h.posSemidef x).diag_nonneg)]
  rfl

private theorem energySing_setIntegral_eq
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hsub : energyExponent d σS2 β < 2 * d) (hL : IsEnergyLimit hX β ν dens)
    (hE : IsJointVersion hX β E)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hmD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (i : Fin d) {n : ℕ} {G : Set Ω}
    (hG : MeasurableSet[augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n] G) :
    (∫ ω in G, symRadonApply (ν ω) (dens ω) D i i ∂P) =
      ∫ ω in G, energyM σS2 σΩ2 β E n (D.indicator 1) ω i i ∂P := by
  let F := augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator 1
  let U (t : ℝ≥0) (ω : Ω) : ℝ := energyM σS2 σΩ2 β E t f ω i i
  let L (ω : Ω) : ℝ := symRadonApply (ν ω) (dens ω) D i i
  have hmart : Martingale U F P := (martingale_energyM hd hS hΩ (hk.satisfiesK1 hd)
    (Kernel.k2_apply_zero hk) hX hβ hE (measurable_const.indicator hmD)
    ⟨1, fun x => by by_cases hx : x ∈ D <;> simp [hx]⟩
    (hbD.subset support_indicator_subset) (indicator_nonneg fun _ _ => zero_le_one)).1 i i
  obtain ⟨q, hq, hlim⟩ := tendsto_energyM_energyLimit hd hS hΩ hk hX hβ hsub
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  have ht := ((hlim D hmD hbD ν dens hL).2.1 E hE).1 i i
  have ht' : Tendsto (fun m : ℕ => eLpNorm (U m - L) 1 (P.restrict G)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ht.comp tendsto_natCast_atTop_atTop) (fun _ => bot_le) fun m =>
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hc : Tendsto (fun m : ℕ => ∫ ω in G, U m ω ∂P) atTop (𝓝 (∫ ω in G, L ω ∂P)) :=
    tendsto_integral_of_L1' L (.of_forall fun m => (hmart.integrable m).restrict) ht'
  have he : (fun m : ℕ => ∫ ω in G, U m ω ∂P) =ᶠ[atTop]
      fun _ => ∫ ω in G, U n ω ∂P := by
    filter_upwards [eventually_ge_atTop n] with m hnm
    rw [← setIntegral_condExp (F.le n) (hmart.integrable m) hG]
    exact setIntegral_congr_ae (F.le n G hG) <|
      (hmart.condExp_ae_eq (Nat.cast_le.mpr hnm)).mono fun _ he _ => he
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' he.symm)

private theorem energySing_setLIntegral_eq
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hsub : energyExponent d σS2 β < 2 * d) (hL : IsEnergyLimit hX β ν dens)
    (hE : IsJointVersion hX β E)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hmD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (i : Fin d) {n : ℕ} {G : Set Ω}
    (hG : MeasurableSet[augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n] G) :
    (∫⁻ ω in G, ENNReal.ofReal (symRadonApply (ν ω) (dens ω) D i i) ∂P) =
      ∫⁻ p, ENNReal.ofReal (energyDensity σS2 σΩ2 β E n p.1 p.2 i i)
        ∂((P.restrict G).prod (volume.restrict D)) := by
  let L (ω : Ω) : ℝ := symRadonApply (ν ω) (dens ω) D i i
  have hL₀ (ω : Ω) : 0 ≤ L ω := by
    let := (hL.1 ω).locallyFinite
    exact ((hL.1 ω).posSemidef_symRadonApply hmD hbD.measure_lt_top.ne).diag_nonneg
  obtain ⟨q, hq, hlim⟩ := tendsto_energyM_energyLimit hd hS hΩ hk hX hβ hsub
  have hLi : Integrable L P :=
    ((hlim D hmD hbD ν dens hL).1 i i).integrable
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hLi.restrict (.of_forall hL₀),
    energySing_setIntegral_eq hd hS hΩ hk hβ hsub hL hE hmD hbD i hG,
    lintegral_prod _ (measurable_energyDensity_apply hE n i i).ennreal_ofReal.aemeasurable]
  have hae := ae_locallyIntegrable_energyDensity hd hS hΩ (hk.satisfiesK1 hd)
    (Kernel.k2_apply_zero hk) hE n
  have he : (fun ω => (∫⁻ x in D,
      ENNReal.ofReal (energyDensity σS2 σΩ2 β E n ω x i i))) =ᵐ[P.restrict G]
      (fun ω => ENNReal.ofReal (energyM σS2 σΩ2 β E n (D.indicator 1) ω i i)) := by
    filter_upwards [ae_restrict_of_ae hae (s := G)] with ω hω
    let u := fun x => energyDensity σS2 σΩ2 β E n ω x i i
    have hi : IntegrableOn u D :=
      ((hω i i).integrableOn_isCompact hbD.isCompact_closure).mono_set subset_closure
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => energySing_diag_nonneg n ω x i)]
    congr 1
    rw [← integral_indicator hmD]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change D.indicator u x = D.indicator 1 x * u x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [lintegral_congr_ae he]
  have hmart := (martingale_energyM hd hS hΩ (hk.satisfiesK1 hd) (Kernel.k2_apply_zero hk)
      hX hβ hE (measurable_const.indicator hmD)
      ⟨1, fun x => by by_cases hx : x ∈ D <;> simp [hx]⟩
      (hbD.subset support_indicator_subset) (indicator_nonneg fun _ _ => zero_le_one))
  have hpos : ∀ᵐ ω ∂P.restrict G, 0 ≤ energyM σS2 σΩ2 β E n (D.indicator 1) ω i i :=
    ae_restrict_of_ae ((hmart.2.1 n).mono fun _ h => h.diag_nonneg)
  exact ofReal_integral_eq_lintegral_ofReal ((hmart.1 i i).integrable n).restrict hpos

private theorem energySing_halfMoment
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ)
    (hE : IsJointVersion hX β E) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∫⁻ ω, ENNReal.ofReal (energyDensity σS2 σΩ2 β E n ω x i i ^ (1 / 2 : ℝ)) ∂P) =
      ENNReal.ofReal (Real.exp (-(energyExponent d σS2 β) / 8 * n)) := by
  let e : Fin d → ℝ := Pi.single i 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  obtain ⟨hi, h⟩ := integral_energyDensity_quad_rpow hd hS.le hΩ
    (fun h => hS.ne' (congrArg Prod.fst h)) (hk.satisfiesK1 hd) (Kernel.k2_apply_zero hk) hX
    hE n x he (1 / 2)
  simp only [e, single_dotProduct, one_mul, mulVec_single_one, col_apply] at hi h
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun ω => Real.rpow_nonneg (energySing_diag_nonneg n ω x i) _), h]
  congr 2
  push_cast
  ring

/-- Each restricted diagonal component of the subcritical limit is singular.
The fixed-time half-moment bounds both error probabilities at the threshold one. -/
theorem ae_energyLimit_diagonal_restrict_singular
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hsub : energyExponent d σS2 β < 2 * d) (hL : IsEnergyLimit hX β ν dens)
    (hE : IsJointVersion hX β E)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hmD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (i : Fin d) :
    ∀ᵐ ω ∂P, ((ν ω).restrict D).withDensity (fun x => ENNReal.ofReal (dens ω x i i)) ⟂ₘ volume := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  let mV : MeasurableSpace V := inferInstance
  let μ : Measure V := volume.restrict D
  let κ (ω : Ω) : Measure V := ((ν ω).restrict D).withDensity fun x => ENNReal.ofReal (dens ω x i i)
  have hκ (A : Set V) (hA : MeasurableSet A) (ω : Ω) :
      κ ω A = ENNReal.ofReal (symRadonApply (ν ω) (dens ω) (A ∩ D) i i) :=
    energySing_withDensity_apply (hL.1 ω) hA hbD i
  have hκfin (ω : Ω) : IsFiniteMeasure (κ ω) :=
    ⟨by rw [hκ univ .univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨q, hq, hlim⟩ := tendsto_energyM_energyLimit hd hS hΩ hk hX hβ hsub
  have hκm : Measurable (fun ω : NullMeasurableSpace Ω P => κ ω) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h := (hlim (A ∩ D) (hA.inter hmD) (hbD.subset inter_subset_right) ν dens hL).1 i i
    exact (h.aemeasurable.ennreal_ofReal.congr (ae_of_all P fun ω => (hκ A hA ω).symm)).nullMeasurable.measurable'
  obtain ⟨Q, hQ⟩ := exists_integratedSectionMeasure P κ hκfin hκm
  have hQprod (G : Set Ω) (hG : MeasurableSet G) (A : Set V) (hA : MeasurableSet A) :
      Q (G ×ˢ A) = ∫⁻ ω in G, ENNReal.ofReal (symRadonApply (ν ω) (dens ω) (A ∩ D) i i) ∂P := by
    rw [(hQ _ (hG.prod hA)).2, ← lintegral_indicator hG]
    apply lintegral_congr
    intro ω
    rw [mk_preimage_prod_right_eq_if]
    by_cases hw : ω ∈ G <;> simp [hw, hκ A hA ω]
  let : IsFiniteMeasure Q :=
    ⟨by
      rw [← univ_prod_univ, hQprod univ .univ univ .univ, univ_inter, Measure.restrict_univ]
      have h := ((hlim D hmD hbD ν dens hL).1 i i).integrable
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le)
      have h₀ (ω : Ω) : 0 ≤ symRadonApply (ν ω) (dens ω) D i i := by
        let := (hL.1 ω).locallyFinite
        exact ((hL.1 ω).posSemidef_symRadonApply hmD hbD.measure_lt_top.ne).diag_nonneg
      rw [← ofReal_integral_eq_lintegral_ofReal h (.of_forall h₀)]
      exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hbD.measure_lt_top⟩
  let F := augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t))
  let u (n : ℕ) (p : Ω × V) := energyDensity σS2 σΩ2 β E n p.1 p.2 i i
  have hum (n : ℕ) : Measurable (u n) := measurable_energyDensity_apply hE n i i
  have hex (n : ℕ) : ∃ w : Ω × V → ℝ, Measurable[(F n).prod mV] w ∧
      (∀ p, 0 ≤ w p) ∧ (∀ᵐ ω ∂P, ∀ᵐ x ∂volume, w (ω, x) = u n (ω, x)) := by
    let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have hsec (x : V) : Measurable[F n] fun ω => u n (ω, x) := by
      have hmat : Measurable[F n] fun ω => E n ω x :=
        @StronglyMeasurable.measurable Ω _ _ (F n) _ _ _ _
          (Separable.stronglyMeasurable_sepChaos_filtration hX (Kernel.k2_apply_zero hk) β hE n x)
      let : MeasurableSpace Ω := F n
      have hentry (j : Fin d) : Measurable[F n] fun ω => E n ω x j i := hmat.eval.eval
      simpa only [u, energyDensity, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply, Pi.mul_apply]
        using (Finset.measurable_fun_sum Finset.univ fun j _ => (hentry j).mul (hentry j)).const_mul
          (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * (n : ℝ≥0))))
    obtain ⟨w, hwm, hw⟩ := exists_measurable_prod_ae_eq (P := P) (F.le n) volume (hum n) hsec
    refine ⟨fun p => max (w p.1 p.2) 0, hwm.max measurable_const, fun _ => le_max_right _ _, ?_⟩
    filter_upwards [hw] with ω hw
    filter_upwards [hw] with x hx
    exact (congrArg (max · 0) hx).trans (max_eq_left (energySing_diag_nonneg n ω x i))
  choose w hwm hw₀ hwu using hex
  have hm (n : ℕ) : (F n).prod mV ≤ mΩ.prod mV :=
    sup_le_sup (MeasurableSpace.comap_mono (F.le n)) le_rfl
  have hwM (n : ℕ) : Measurable (w n) := (hwm n).mono (hm n) le_rfl
  let R (n : ℕ) := (P.prod μ).withDensity (fun p => ENNReal.ofReal (w n p))
  have hQR (n : ℕ) {s : Set (Ω × V)} (hs : MeasurableSet[(F n).prod mV] s) :
      Q s = R n s := by
    refine eq_on_subsigma_prod_of_rectangles (F.le n) (fun G A hG hA => ?_) hs
    have hGa := F.le n G hG
    rw [hQprod G hGa A hA, energySing_setLIntegral_eq hd hS hΩ hk hβ hsub hL hE
      (hA.inter hmD) (hbD.subset inter_subset_right) i hG]
    change _ = (P.prod μ).withDensity (fun p => ENNReal.ofReal (w n p)) (G ×ˢ A)
    rw [withDensity_apply _ (hGa.prod hA), ← Measure.prod_restrict, Measure.restrict_restrict hA]
    have he : w n =ᵐ[(P.restrict G).prod (volume.restrict (A ∩ D))] u n := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hwM n) (hum n))).2
      filter_upwards [ae_restrict_of_ae (hwu n) (s := G)] with ω hω
      exact ae_restrict_of_ae hω
    exact lintegral_congr_ae (he.symm.fun_comp ENNReal.ofReal)
  have hmoment (n : ℕ) :
      (∫⁻ p, ENNReal.ofReal (w n p ^ (1 / 2 : ℝ)) ∂P.prod μ) =
        μ univ * ENNReal.ofReal (Real.exp (-(energyExponent d σS2 β) / 8 * n)) := by
    have he : w n =ᵐ[P.prod μ] u n :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hwM n) (hum n))).2
        ((hwu n).mono fun _ h => ae_restrict_of_ae h)
    have he' : (fun p => ENNReal.ofReal (w n p ^ (1 / 2 : ℝ))) =ᵐ[P.prod μ]
        (fun p => ENNReal.ofReal (u n p ^ (1 / 2 : ℝ))) :=
      he.fun_comp (fun a => ENNReal.ofReal (a ^ (1 / 2 : ℝ)))
    rw [lintegral_congr_ae he']
    have hum' : Measurable (fun p => ENNReal.ofReal (u n p ^ (1 / 2 : ℝ))) :=
      ((Real.continuous_rpow_const (by norm_num)).measurable.comp (hum n)).ennreal_ofReal
    rw [lintegral_prod_symm' _ hum']
    simp_rw [u, energySing_halfMoment hd hS hΩ hk hE n, lintegral_const, mul_comm]
  let s (n : ℕ) := {p | 1 ≤ w n p}
  have hs (n : ℕ) : MeasurableSet[(F n).prod mV] (s n) := by
    let : MeasurableSpace (Ω × V) := (F n).prod mV
    exact measurableSet_le measurable_const (hwm n)
  have hbound (n : ℕ) := density_threshold_bounds (P.prod μ) (hwM n) (hw₀ n)
  have ha : 0 < energyExponent d σS2 β := by
    unfold energyExponent tensorB
    exact mul_pos (mul_pos (by norm_num) (div_pos (mul_pos (by norm_num) hS) (by positivity)))
      (sq_pos_of_ne_zero hβ)
  have hsum : (∑' n : ℕ, μ univ * ENNReal.ofReal
      (Real.exp (-(energyExponent d σS2 β) / 8 * n))) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    apply ENNReal.mul_ne_top (measure_ne_top μ _)
    simp_rw [mul_comm (-(energyExponent d σS2 β) / 8)]
    exact (Real.summable_exp_nat_mul_iff.2
      (div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by norm_num))).tsum_ofReal_ne_top
  have hsmall : (∑' n, (P.prod μ) (s n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => ?_)
    exact (hbound n).1.trans_eq (hmoment n)
  have hlarge : (∑' n, Q (s n)ᶜ) ≠ ∞ := by
    refine ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => ?_)
    rw [hQR n (hs n).compl]
    exact (hbound n).2.trans_eq (hmoment n)
  have hae := ae_section_singular_of_summable (fun s hs => (hQ s hs).2)
    (fun s hs => (hQ s hs).1) (fun n => hm n _ (hs n)) hsmall hlarge
  filter_upwards [hae] with ω hω
  obtain ⟨N, hN, hz, hz'⟩ := hω
  refine ⟨(Nᶜ ∩ D)ᶜ, (hN.compl.inter hmD).compl, ?_, ?_⟩
  · rw [hκ _ (hN.compl.inter hmD).compl]
    have he : (Nᶜ ∩ D)ᶜ ∩ D = N ∩ D := by
      ext x
      by_cases hx : x ∈ D <;> simp [hx]
    rw [he, ← hκ N hN]
    exact hz
  · rw [compl_compl]
    exact (Measure.restrict_apply hN.compl).symm.trans hz'

end MatrixChaos.Energy
