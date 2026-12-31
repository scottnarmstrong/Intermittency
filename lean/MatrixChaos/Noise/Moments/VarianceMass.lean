module

public import MatrixChaos.Noise.Moments.RestartMass
import MatrixChaos.Noise.Moments.WeightedEnergy
import MatrixChaos.Separable.Restart.Process
import MatrixChaos.Separable.Var.SpatialL2
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The mixed past and restart energy bound on a rescaled test set. -/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem measurable_noiseFrobSq : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M ^ 2) := by
  simpa only [Real.rpow_two] using (continuous_frobNorm_rpow (d := d) (q := 2) (by norm_num)).measurable

private theorem noiseFrobSq_prod_L2 {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hn : (σS2, σΩ2) ≠ (0, 0))
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E) (t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) :
    MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => frobNorm (E t z.1 (f z.2)) ^ 2) 2 (P.prod μ) := by
  have hm := measurable_noiseFrobSq.comp ((hE.1 t).comp (measurable_fst.prodMk (hf.comp measurable_snd)))
  have H (x) := integral_frobNorm_sq_rpow_sepChaos_le hd hS hΩ hn hk hk0 hE t (f x)
    (q := 2) one_le_two
  simp only [Real.rpow_two] at H
  exact Separable.memLp_two_prod_of_integral_sq_le hm (fun x =>
    (memLp_two_iff_integrable_sq (hm.comp measurable_prodMk_right).aestronglyMeasurable).2 (H x).1)
    (fun x => (H x).2)

/-- A rescaled bounded test set has an energy moment obtained by freezing the
independent restarted field after the split time. -/
theorem exists_integral_rpow_noiseCubeMass_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0) (hE : IsJointVersion hX β E)
    {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) (hsub : energyExponent d σS2 β * q < 2 * d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ B : ℝ≥0, ∀ (s u : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)),
      let Q := (fun x => Real.exp (s : ℝ) • (x - x₀)) ⁻¹' A
      let Y (ω : Ω) := ∫ x in Q, frobNorm (E (s + u) ω x) ^ 2
      Integrable (fun ω => Y ω ^ q) P ∧
        (∫ ω, Y ω ^ q ∂P) ≤ (d * (B : ℝ)) ^ q *
          Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 (2 * q) * s +
            (- (d : ℝ) * s + tensorC σS2 σΩ2 * β ^ 2 * u) * q) := by
  obtain ⟨B, hB⟩ := exists_eLpNorm_noiseBandMass_le hd hS hΩ hk hβ hE hq hq' hsub hA hAb
  refine ⟨B, fun s u x₀ => ?_⟩
  let k := SatisfiesK2.satisfiesK1 hd hk
  let hk0 := Kernel.k2_apply_zero hk
  have hn : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  let R := Separable.isSepNoise_restart hX s k.1
  obtain ⟨ER, -, hER⟩ := exists_isJointVersion_sepChaos hd hS.le hΩ hn k hk0 R β
  let V := EuclideanSpace ℝ (Fin d)
  let f (x : V) := Real.exp (s : ℝ) • (x - x₀)
  let g (z : V) := x₀ + Real.exp (-(s : ℝ)) • z
  let Q := f ⁻¹' A
  let μ : Measure V := volume.restrict Q
  have hg : Continuous g := by fun_prop
  have hgf (x : V) : g (f x) = x := by
    simp only [g, f, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      add_sub_cancel]
  have hQb : Bornology.IsBounded Q :=
    ((hAb.isCompact_closure.image hg).isBounded).subset fun x hx =>
      ⟨f x, subset_closure hx, hgf x⟩
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.restrict Q from rfl, Measure.restrict_apply_univ]
    exact hQb.measure_lt_top⟩
  let T (ω : Ω) (x : V) := ER u ω (Real.exp (s : ℝ) • x)
  let T₀ (ω : Ω) (x : V) := sepChaos R β u (Real.exp (s : ℝ) • x) ω
  let a (ω : Ω) (x : V) := frobNorm (E s ω x) ^ 2
  let b₀ (ω : Ω) (x : V) : ℝ≥0 := ⟨frobNorm (T ω x) ^ 2, sq_nonneg _⟩
  let 𝓕 := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t))
  let 𝓖 := MeasurableSpace.comap T inferInstance
  let : MeasurableSpace Ω := mΩ
  let : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hmT : Measurable (Function.uncurry T) :=
    (hER.1 u).comp (f := fun z : Ω × V => (z.1, Real.exp (s : ℝ) • z.2)) (by fun_prop)
  have hTm : Measurable T := .of_eval fun x => hmT.comp measurable_prodMk_right
  have hG : 𝓖 ≤ mΩ := hTm.comap_le
  have hb₀ (ω x) : (frobNorm (T ω x) ^ 2).toNNReal = b₀ ω x :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  have hbm : Measurable (Function.uncurry b₀) := by
    change Measurable fun z : Ω × V => b₀ z.1 z.2
    simpa only [Function.comp_apply, Function.uncurry, hb₀] using
      (measurable_noiseFrobSq.comp hmT).real_toNNReal
  have hT₀m : Measurable T₀ := .of_eval fun x => (sepChaos R β u _).measurable
  have hInd : Indep 𝓖 (𝓕 s) P := by
    apply indep_of_indep_of_le_left
      (m₁ := MeasurableSpace.comap T₀ inferInstance ⊔
        MeasurableSpace.generateFrom {D | MeasurableSet D ∧ P D = 0})
    · apply (Indep.sup_nullSets ?_).symm
      refine (indep_of_indep_of_le_left (Separable.indep_sepChaos_restart_past hX k hk0 β s) ?_).symm
      have h := (Measurable.of_eval fun x : V => measurable_pi_apply (u, x)).comp
        (comap_measurable (fun ω (p : ℝ≥0 × V) => sepChaos R β p.1 (Real.exp (s : ℝ) • p.2) ω))
      exact h.comap_le
    · change MeasurableSpace.comap T inferInstance ≤ _
      rw [MeasurableSpace.comap_process_pi]
      refine iSup_le fun x => ?_
      exact (measurable_sup_nullSets_of_ae_eq hT₀m.comap_le
        (hmT.comp measurable_prodMk_right) ((measurable_pi_apply x).comp (comap_measurable T₀))
        (hER.2 u (Real.exp (s : ℝ) • x))).comap_le
  have ha : Measurable (Function.uncurry a) := measurable_noiseFrobSq.comp (hE.1 s)
  have hind : Indep (MeasurableSpace.comap a inferInstance) 𝓖 P := by
    refine indep_of_indep_of_le_left hInd.symm ?_
    rw [MeasurableSpace.comap_process_pi]
    exact iSup_le fun x => (measurable_noiseFrobSq.comp
      (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE s x).measurable).comap_le
  have hbs (x : V) : Measurable[𝓖] fun ω => b₀ ω x := by
    simpa only [Function.comp_apply, hb₀] using
      ((measurable_noiseFrobSq.comp ((measurable_pi_apply x).comp (comap_measurable T))).real_toNNReal)
  obtain ⟨b, hb, hbe⟩ := exists_measurable_prod_ae_eq (P := P) hG μ hbm hbs
  have hb2 := noiseFrobSq_prod_L2 (μ := μ) hd hS.le hΩ hn k hk0 hER u
    (by fun_prop : Measurable (fun x : V => Real.exp (s : ℝ) • x))
  have ha2 := noiseFrobSq_prod_L2 (μ := μ) hd hS.le hΩ hn k hk0 hE s (measurable_id (α := V))
  have hbi : ∀ᵐ ω ∂P, Integrable (fun x => (b ω x : ℝ)) μ := by
    filter_upwards [(hb2.integrable one_le_two).prod_right_ae, hbe] with ω hi he
    exact hi.congr (he.mono fun x hx => congrArg NNReal.toReal hx.symm)
  obtain ⟨hMass, hMassB⟩ := hB s u x₀ ER hER
  let L (ω : Ω) := ∫ x, (b₀ ω x : ℝ) ∂μ
  have hL0 (ω) : 0 ≤ L ω := integral_nonneg fun x => (b₀ ω x).coe_nonneg
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hL : Integrable (fun ω => L ω ^ q) P := by
    have H := hMass.integrable_norm_rpow'
    change Integrable (fun ω => ‖L ω‖ ^ (ENNReal.ofReal q).toReal) P at H
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hL0 _)] using H
  have hbEq : (fun ω => (∫ x, (b ω x : ℝ) ∂μ) ^ q) =ᵐ[P] fun ω => L ω ^ q :=
    hbe.mono fun ω he => congrArg (fun y : ℝ => y ^ q)
      (integral_congr_ae (he.mono fun x hx => congrArg NNReal.toReal hx))
  obtain ⟨hW, hWb⟩ := integral_abs_rpow_noiseWeighted_indep_le ha hq.le
    (M := (d : ℝ) ^ q * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 (2 * q) * s)) (by positivity)
    (fun x => by simpa only [a, abs_of_nonneg (sq_nonneg _ : 0 ≤ (_ : ℝ) ^ 2)] using
      integral_frobNorm_sq_rpow_sepChaos_le hd hS.le hΩ hn k hk0 hE s x hq.le)
    hbi (hL.congr hbEq.symm) hG hind hb
  let Y (ω : Ω) := ∫ x, frobNorm (E (s + u) ω x) ^ 2 ∂μ
  have hY0 (ω) : 0 ≤ Y ω := integral_nonneg fun _ => sq_nonneg _
  have hm := hE.1 (s + u)
  have hC : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, E (s + u) ω x = T ω x * E s ω x := by
    have hp : Measurable fun z : Ω × V => T z.1 z.2 * E s z.1 z.2 := by
      refine Matrix.measurable_iff.2 fun i j => ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ fun l _ =>
        (hmT.eval_matrix (i := i) (j := l)).mul ((hE.1 s).eval_matrix (i := l) (j := j))
    let : MeasurableEq (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableEq (Fin d → Fin d → ℝ))
    apply (Measure.ae_ae_comm
      (p := fun ω x => E (s + u) ω x = T ω x * E s ω x) (measurableSet_eq_fun hm hp)).mpr
    refine .of_forall fun x => ?_
    filter_upwards [hE.2 (s + u) x, hE.2 s x, hER.2 u (Real.exp (s : ℝ) • x),
      Separable.sepChaos_restart_ae hX k hk0 β s u x] with ω he hs hr hh
    change E (s + u) ω x = ER u ω (Real.exp (s : ℝ) • x) * E s ω x
    rw [he, hs, hr]
    exact hh
  have hU : ∀ᵐ ω ∂P, Y ω ^ q ≤ |∫ x, (b ω x : ℝ) * a ω x ∂μ| ^ q := by
    filter_upwards [hC, hbe, (hb2.integrable_mul ha2).prod_right_ae] with ω he hbE hprod
    have hprod' : Integrable (fun x => (b ω x : ℝ) * a ω x) μ :=
      hprod.congr (hbE.mono fun x hx => congrArg (fun b : ℝ≥0 => (b : ℝ) * a ω x) hx.symm)
    refine Real.rpow_le_rpow (hY0 ω) (le_trans ?_ (le_abs_self _)) hq0.le
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hprod' ?_
    filter_upwards [he, hbE] with x hx hx'
    rw [hx, hx']
    change frobNorm (T ω x * E s ω x) ^ 2 ≤ frobNorm (T ω x) ^ 2 * frobNorm (E s ω x) ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2
  have hYm : AEStronglyMeasurable (fun ω => Y ω ^ q) P :=
    ((measurable_noiseFrobSq.comp hm).stronglyMeasurable.integral_prod_right'.measurable
      |>.pow_const q).aestronglyMeasurable
  have hYi : Integrable (fun ω => Y ω ^ q) P := hW.mono' hYm
    (hU.mono fun ω hω => by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hY0 ω) _)])
  refine ⟨hYi, (integral_mono_ae hYi hW hU).trans (hWb.trans ?_)⟩
  rw [integral_congr_ae hbEq]
  let e := -(d : ℝ) * s + tensorC σS2 σΩ2 * β ^ 2 * u
  change MemLp L (ENNReal.ofReal q) P at hMass
  change eLpNorm L (ENNReal.ofReal q) P ≤ ENNReal.ofReal (Real.exp e) * B at hMassB
  have hbound : (eLpNorm L (ENNReal.ofReal q) P).toReal ≤ Real.exp e * B := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.coe_toReal] using ENNReal.toReal_mono (by finiteness) hMassB
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hMass.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hbound
  simp only [Real.norm_of_nonneg (hL0 _)] at hbound
  have hbound' := Real.rpow_le_rpow (Real.rpow_nonneg
    (integral_nonneg fun ω => Real.rpow_nonneg (hL0 ω) _) _) hbound hq0.le
  rw [← Real.rpow_mul (integral_nonneg fun ω => Real.rpow_nonneg (hL0 ω) _),
    inv_mul_cancel₀ hq0.ne', Real.rpow_one, Real.mul_rpow (Real.exp_nonneg _) (by positivity),
    ← Real.exp_mul] at hbound'
  refine (mul_le_mul_of_nonneg_left hbound' (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) (by positivity : 0 ≤ (B : ℝ)),
    Real.exp_add]
  dsimp only [e]
  ac_rfl

end MatrixChaos.Noise
