module

public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.CondCLT.Conditional
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.FieldLaw.Freezing
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.matrixIntegral_leftBrownian
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import MatrixChaos.Kernel.K2
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Separable.Var.SpatialL2

/-! # The Lyapunov bound for the cube contributions, given `𝓕_s`

`sections/10-pf-noise.tex:36–37, 50–53` (Steps 2 and 4 of the proof of Theorem 4.6). For spatially
separated bounded sets `Q a` (at distance at least `e^{-s}`), the variables
`ξ_a = c ⟨Φ 1_{Q a}, E_t - E_s⟩` are independent and centred given `𝓕_s`, and the conditional
Lyapunov bound `norm_integral_mul_exp_sum_sub_le` applies to them. -/

public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The pairing of `Φ 1_Q` with the increment `E'_t - E'_s`. -/
@[expose] noncomputable def blockPairing
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (s t : ℝ≥0) (ω : Ω) : ℝ :=
  funPairing (Q.indicator Φ) (fun x => E' t ω x - E' s ω x)

omit mΩ in
theorem blockPairing_eq (Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) (s t : ℝ≥0) (ω : Ω) :
    blockPairing E' Φ Q s t ω = ∫ x in Q, frob (Φ x) (E' t ω x - E' s ω x) := by
  rw [blockPairing, funPairing, ← integral_indicator hQ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Q <;> simp [hx, frob]

private theorem integral_frob_mul_sub_eq_zero {B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, Integrable (fun ω => B ω i j) P) (hB1 : matrixIntegral P B = 1)
    (C A : Matrix (Fin d) (Fin d) ℝ) : ∫ ω, frob C (B ω * A - A) ∂P = 0 := by
  have h1 (i j k : Fin d) : Integrable (fun ω => C i j * (B ω i k * A k j)) P :=
    ((hB i k).mul_const _).const_mul _
  have h2 (i j : Fin d) : Integrable (fun ω => C i j * (B ω * A - A) i j) P := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum]
    exact (integrable_finsetSum _ fun k _ => h1 i j k).sub (integrable_const _)
  have hI (i k : Fin d) : ∫ ω, B ω i k ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i k := by
    rw [← hB1]; rfl
  simp only [frob_eq_sum_entries]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h2 i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ fun k _ => h1 i j k) (integrable_const _),
    integral_finsetSum _ fun k _ => h1 i j k]
  simp only [integral_const_mul, integral_mul_const, hI, integral_const, probReal_univ, one_smul,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring


/-- The entries of a jointly measurable version are square integrable on `P ⊗ μ`, `μ` finite. -/
private theorem memLp_entry_prod (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') (t : ℝ≥0) (i j : Fin d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] :
    MemLp (fun p : Ω × EuclideanSpace ℝ (Fin d) => E' t p.1 p.2 i j) 2 (P.prod μ) := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  exact Separable.memLp_two_prod_of_integral_sq_le ((hE'.1 t).eval.eval)
    (fun x => Separable.sepMart_memLp_entry hE' t x i j)
    (fun x => Separable.sepMart_integral_sq_le hd (by norm_num) (by norm_num)
      (by simp) hk1 (Kernel.k2_apply_zero hk) hE' t x i j)

theorem norm_integral_mul_exp_blocks_le (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hE' : IsJointVersion hX β E') {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hΦm : Measurable Φ) {F : ℝ} (hΦb : ∀ x, frobNorm (Φ x) ≤ F)
    {ι : Type*} (T : Finset ι) (Q : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hQm : ∀ a, MeasurableSet (Q a)) (hQb : ∀ a, Bornology.IsBounded (Q a)) (s t : ℝ≥0)
    (hst : s ≤ t)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ x ∈ Q a, ∀ y ∈ Q b, Real.exp (-(s : ℝ)) ≤ ‖x - y‖)
    (c : ℝ) {p : ℝ} (hp : 2 < p) (hp3 : p ≤ 3)
    (hmom : ∀ a ∈ T, Integrable (fun ω => |c * blockPairing E' Φ (Q a) s t ω| ^ p) P)
    {ζ : Ω → ℂ}
    (hζm : StronglyMeasurable[augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) s] ζ) (hζ : ∀ ω, ‖ζ ω‖ ≤ 1) :
    ‖∫ ω, ζ ω * cexp ((∑ a ∈ T, c * blockPairing E' Φ (Q a) s t ω : ℝ) * I) ∂P -
      ∫ ω, ζ ω * (Real.exp (-(∑ a ∈ T, (P[fun ω => (c * blockPairing E' Φ (Q a) s t ω) ^ 2 |
        augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s]) ω) / 2) : ℂ)
        ∂P‖ ≤ 2 * ∑ a ∈ T, ∫ ω, |c * blockPairing E' Φ (Q a) s t ω| ^ p ∂P := by
  classical
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  have hk0 : k₀ 0 = 1 := Kernel.k2_apply_zero hk
  let past := augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) s
  let _ : MeasurableSpace Ω := mΩ
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let B (x : EuclideanSpace ℝ (Fin d)) :=
    sepChaos (Separable.isSepNoise_restart hX s hk1.1) β (t - s) (Real.exp (s : ℝ) • x)
  let m (a : Option T) : MeasurableSpace Ω := a.elim past fun a =>
    MeasurableSpace.comap (fun ω (x : Q a.1) => B x ω) inferInstance
  have hind : iIndep m P := by
    have H := Separable.iIndep_sepChaos_spatial_bands_past hX hd hk hk0 β s (fun _ : T => t)
      (fun _ => hst) (fun a (x : Q a.1) => x.val)
      (fun a b hab x y => hsep a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h)) x x.2 y y.2)
    simpa only [m, past, B, hk1] using H
  have hm (a : Option T) : m a ≤ mΩ := by
    cases a with
    | none => exact (augmentedFiltration P X _).le s
    | some a => exact (Measurable.of_eval fun x : Q a.1 => (B x).measurable).comap_le
  have hr (x : EuclideanSpace ℝ (Fin d)) :
      (fun ω => E' t ω x) =ᵐ[P] fun ω => B x ω * E' s ω x := by
    have h3 := Separable.sepChaos_restart_ae hX hk1 hk0 β s (t - s) x
    rw [add_tsub_cancel_of_le hst] at h3
    filter_upwards [hE'.2 t x, hE'.2 s x, h3] with ω h1 h2 h3
    rw [h1, h3, h2]
  have hBint (x : EuclideanSpace ℝ (Fin d)) :
      (∀ i j, Integrable (fun ω => B x ω i j) P) ∧ matrixIntegral P (B x) = 1 := by
    obtain ⟨hG, hB⟩ := sepChaos_eq_leftBrownian hd (by norm_num) (by norm_num) (by simp) hk1 hk0
      (Separable.isSepNoise_restart hX s hk1.1) β (Real.exp (s : ℝ) • x)
    have := matrixIntegral_leftBrownian hd (by norm_num) (by norm_num) (by simp) hG β (t - s)
    simp only [B, hB]
    exact ⟨this.1, this.2.1⟩
  have hEs (x : EuclideanSpace ℝ (Fin d)) : Measurable[past] (fun ω => E' s ω x) :=
    (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE' s x).measurable
  have hBm (a : T) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Q a.1) :
      Measurable[m (some a)] (B x) :=
    (measurable_pi_apply (⟨x, hx⟩ : Q a.1)).comp (comap_measurable (fun ω (y : Q a.1) => B y ω))
  have hFint (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω => frob (Φ x) (E' t ω x - E' s ω x)) P := by
    simp only [frob_eq_sum_entries, Matrix.sub_apply]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((Separable.sepMart_memLp_entry hE' t x i j).integrable one_le_two).sub
        ((Separable.sepMart_memLp_entry hE' s x i j).integrable one_le_two)).const_mul _
  have hGm : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      frob (Φ p.2) (E' t p.1 p.2 - E' s p.1 p.2)) := by
    simp only [frob_eq_sum_entries, Matrix.sub_apply]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((hΦm.eval.eval).comp measurable_snd).mul (((hE'.1 t).eval.eval).sub ((hE'.1 s).eval.eval))
  have hsec (a : T) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Q a.1) :
      Measurable[past ⊔ m (some a)] fun ω => frob (Φ x) (E' t ω x - E' s ω x) := by
    let m' := past ⊔ m (some a)
    let _ : MeasurableSpace Ω := mΩ
    have hm' : m' ≤ mΩ := sup_le (hm none) (hm (some a))
    have hA : Measurable[m'] (fun ω => E' s ω x) := (hEs x).mono le_sup_left le_rfl
    have hBx : Measurable[m'] (B x) := (hBm a x hx).mono le_sup_right le_rfl
    have hmult : Measurable[m'] fun ω => B x ω * E' s ω x := by
      let _ : MeasurableSpace Ω := m'
      refine Measurable.of_eval fun k => Measurable.of_eval fun l => ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ fun q _ => (hBx.eval.eval).mul (hA.eval.eval)
    have hEt : Measurable (fun ω => E' t ω x) :=
      (hE'.1 t).comp (measurable_id.prodMk measurable_const)
    have hEms := (measurable_sup_nullSets_of_ae_eq hm' hEt hmult (hr x)).mono
      (sup_le le_rfl (le_sup_right.trans le_sup_left)) le_rfl
    let _ : MeasurableSpace Ω := m'
    simp only [frob_eq_sum_entries, Matrix.sub_apply]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul ((hEms.eval.eval).sub (hA.eval.eval))
  have hfin (a : T) : IsFiniteMeasure (volume.restrict (Q a.1)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (hQb a.1).measure_lt_top (μ := volume)⟩
  have hZeq (a : T) (ω : Ω) : c * blockPairing E' Φ (Q a.1) s t ω =
      ∫ x, c * frob (Φ x) (E' t ω x - E' s ω x) ∂(volume.restrict (Q a.1)) := by
    rw [blockPairing_eq Φ (hQm a.1), integral_const_mul]
  have hZm (a : T) : AEStronglyMeasurable[past ⊔ m (some a)]
      (fun ω => c * blockPairing E' Φ (Q a.1) s t ω) P := by
    let := hfin a
    let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
      (Q a.1).indicator (fun x => c * frob (Φ x) (E' t ω x - E' s ω x)) x
    have hDm : Measurable (Function.uncurry D) := by
      convert (hGm.const_mul c).indicator (measurable_snd (hQm a.1)) using 1
      funext p
      by_cases hp : p.2 ∈ Q a.1 <;> simp [D, hp, Function.uncurry]
    have hDs (x : EuclideanSpace ℝ (Fin d)) : Measurable[past ⊔ m (some a)] fun ω => D ω x := by
      by_cases hx : x ∈ Q a.1
      · simpa only [D, Set.indicator_of_mem hx] using (hsec a x hx).const_mul c
      · simpa only [D, Set.indicator_of_notMem hx] using
          (@measurable_const ℝ Ω _ (past ⊔ m (some a)) (0 : ℝ))
    refine (Energy.aestronglyMeasurable_spatialIntegral (P := P) (μ := volume.restrict (Q a.1))
      (sup_le (hm none) (hm (some a))) hDm hDs).congr (.of_forall fun ω => ?_)
    show (∫ x, D ω x ∂(volume.restrict (Q a.1))) = c * blockPairing E' Φ (Q a.1) s t ω
    rw [hZeq a ω]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hQm a.1)] with x hx
    simp only [D, Set.indicator_of_mem hx]
  have hmean (a : T) :
      P[fun ω => c * blockPairing E' Φ (Q a.1) s t ω | past] =ᵐ[P] 0 := by
    let := hfin a
    let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := c * frob (Φ x) (E' t ω x - E' s ω x)
    have hent (t' : ℝ≥0) (i j : Fin d) :
        Integrable (fun p : Ω × EuclideanSpace ℝ (Fin d) => E' t' p.1 p.2 i j)
          (P.prod (volume.restrict (Q a.1))) :=
      (memLp_entry_prod hX hd hk hE' t' i j).integrable one_le_two
    have hint : Integrable (Function.uncurry D) (P.prod (volume.restrict (Q a.1))) := by
      simp only [D, frob_eq_sum_entries, Matrix.sub_apply]
      refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul c
      exact ((hent t i j).sub (hent s i j)).bdd_mul
        (((hΦm.eval.eval).comp measurable_snd).aestronglyMeasurable) (c := F)
        (.of_forall fun p => (Real.norm_eq_abs _).trans_le
          ((abs_apply_le_frobNorm _ i j).trans (hΦb _)))
    have h := Energy.condExp_spatialIntegral_eq_zero (P := P) (μ := volume.restrict (Q a.1))
      (m := past) (hm none) hint ?_
    · have : (fun ω => c * blockPairing E' Φ (Q a.1) s t ω) =
          fun ω => ∫ x, D ω x ∂(volume.restrict (Q a.1)) := funext (hZeq a)
      rw [this]
      exact h
    filter_upwards [ae_restrict_mem (hQm a.1)] with x hx
    have hBi : Indep (MeasurableSpace.comap (B x) inferInstance) past P :=
      indep_of_indep_of_le_left (hind.indep (Option.some_ne_none a)) (hBm a x hx).comap_le
    let h : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun q => c * frob (Φ x) (q.2 * q.1 - q.1)
    have hh : Measurable h := by
      have h₁ (i j : Fin d) : Measurable fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
          q.1 i j := measurable_fst.eval.eval
      have h₂ (i j : Fin d) : Measurable fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
          q.2 i j := measurable_snd.eval.eval
      simp only [h, frob_eq_sum_entries, Matrix.sub_apply, Matrix.mul_apply]
      refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ =>
        Finset.measurable_fun_sum _ fun j _ => measurable_const.mul ?_) _
      exact (Finset.measurable_fun_sum _ fun k _ => (h₂ i k).mul (h₁ k j)).sub (h₁ i j)
    have hDe : (fun ω => D ω x) =ᵐ[P] fun ω => h (E' s ω x, B x ω) := by
      filter_upwards [hr x] with ω hω
      simp only [D, h, hω]
    have hI : Integrable (fun ω => h (E' s ω x, B x ω)) P :=
      ((hFint x).const_mul c).congr hDe
    refine (condExp_congr_ae hDe).trans
      ((condExp_comp_indep_eq (hm none) (hEs x) (B x).measurable hBi hh hI).trans
        (.of_forall fun ω => ?_))
    simp only [h, integral_const_mul, integral_frob_mul_sub_eq_zero (hBint x).1 (hBint x).2,
      mul_zero, Pi.zero_apply]
  have hξ (a : T) :
      MemLp (fun ω => c * blockPairing E' Φ (Q a.1) s t ω) (ENNReal.ofReal p) P := by
    have hp0 : 0 ≤ p := by linarith
    have hae : AEStronglyMeasurable (fun ω => c * blockPairing E' Φ (Q a.1) s t ω) P := by
      obtain ⟨g, hg, hfg⟩ := hZm a
      exact ⟨g, hg.mono (sup_le (hm none) (hm (some a))), hfg⟩
    refine (integrable_norm_rpow_iff hae (by simp; linarith) ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal hp0, Real.norm_eq_abs] using hmom a.1 a.2
  have H := norm_integral_mul_exp_sum_sub_le hp hp3 (𝓖 := past) (mΩ := mΩ) (P := P)
    (𝓦 := fun a : T => m (some a))
    (ξ := fun (a : T) ω => c * blockPairing E' Φ (Q a.1) s t ω) (ζ := ζ) (hm none)
    (fun a => hm (some a)) hind hZm hξ hmean hζm (.of_forall hζ)
  have e1 (ω : Ω) : ∑ k : T, c * blockPairing E' Φ (Q k.1) s t ω =
      ∑ a ∈ T, c * blockPairing E' Φ (Q a) s t ω :=
    Finset.sum_coe_sort T (fun a => c * blockPairing E' Φ (Q a) s t ω)
  have e2 (ω : Ω) : ∑ k : T, (P[fun ω => (c * blockPairing E' Φ (Q k.1) s t ω) ^ 2 | past]) ω =
      ∑ a ∈ T, (P[fun ω => (c * blockPairing E' Φ (Q a) s t ω) ^ 2 | past]) ω :=
    Finset.sum_coe_sort T (fun a => (P[fun ω => (c * blockPairing E' Φ (Q a) s t ω) ^ 2 | past]) ω)
  have e3 : ∑ k : T, ∫ ω, |c * blockPairing E' Φ (Q k.1) s t ω| ^ p ∂P =
      ∑ a ∈ T, ∫ ω, |c * blockPairing E' Φ (Q a) s t ω| ^ p ∂P :=
    Finset.sum_coe_sort T (fun a => ∫ ω, |c * blockPairing E' Φ (Q a) s t ω| ^ p ∂P)
  simp only [e1, e2, e3] at H
  exact H

end MatrixChaos.Noise
