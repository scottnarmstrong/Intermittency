module

public import IntermittentField.Propagation.Step.Final
public import IntermittentField.Propagation.Step.StatHyp
public import IntermittentField.Propagation.Step.Dec
public import IntermittentField.Propagation.Step.Consts
import IntermittentField.Propagation.Step.CoreArith
import IntermittentField.Propagation.Step.Concrete
import IntermittentField.Propagation.Step.Stationary
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Propagation.Step.Rows
import IntermittentField.Propagation.Step.Sizes2
import IntermittentField.Propagation.Step.Step3
import AnomalousScaling.Frozen.tau_properties

/-! # The one-step estimate, core: `pgstep_assemble_ae` with every hypothesis supplied

Proposition 4.5 (`04:105`–`04:141`), `r ≥ 1`, finite structure functions, `N ∈ {1, 2}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- The indices of positive weight. -/
private abbrev PgPos (D : Design d r) (L' L m : ℤ) : Type := {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t}

/-- The remainders `𝐑^v`, `𝐔·Σ` and `𝐙 − 𝐖` are a.e. measurable. -/
private theorem pgstep_aem_misc (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (iy : Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1)
    (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (b b' : ℝ) :
    AEMeasurable (pgstepRv M D m L L' b iy.1.1 iy.2.1 Tq) M.P.toMeasure ∧
    AEMeasurable (pgstepUSig M D m L L' b iy.1.1 iy.2.1 Tq) M.P.toMeasure ∧
    AEMeasurable (fun ω j ↦ pgstepTuple M D m 0 b' iy.2.1 Tq ω j - pgstepW M D m L b iy.1.1 iy.2.1 Tq ω j)
      M.P.toMeasure := by
  obtain ⟨s1, s2, s3⟩ := pgstep_pair_cell_sub hs iy.1 iy.2
  have hX := pgstep_aemeasurable_tuple M D b s1 Tq
  have hU := pgstep_aemeasurable_tuple M D b s2 Tq
  have hZ := pgstep_aemeasurable_tuple M D b' s3 Tq
  have hT := (gndesc_aemeasurable_add_sub (μ := M.P.toMeasure) (U := fun _ ↦ (1 : Mat d))
    aemeasurable_const (bkobj_measurable_T M m L (latticePt D.ambient iy.1.1.1)).aemeasurable).1
  have hP : AEMeasurable (bkobjP M m L L' (latticePt D.ambient iy.1.1.1, latticePt D.ambient iy.1.1.2))
      M.P.toMeasure := (bkobj_measurable_P M m L L' _).aemeasurable
  have hS : AEMeasurable (bkobjSig M m L L' (latticePt D.ambient iy.1.1.1, latticePt D.ambient iy.1.1.2))
      M.P.toMeasure := (bkobj_measurable_Sig M m L L' _).aemeasurable
  have hXT (j : Fin r) := gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable hX) hT
  have hUS (j : Fin r) := gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable hU) hS
  refine ⟨aemeasurable_pi_iff.2 fun j ↦ (gndesc_aemeasurable_add_sub (hXT j)
    (gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable hU) hP)).2, aemeasurable_pi_iff.2 hUS,
    aemeasurable_pi_iff.2 fun j ↦ (gndesc_aemeasurable_add_sub ((measurable_pi_apply j).comp_aemeasurable hZ)
      (hXT j)).2⟩

/-- `hS1`, `hS2` of `pgstep_assemble_ae`: Cauchy–Schwarz and `|U·A| ≤ |U| ε`. -/
private theorem pgstep_S12 {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∑ t, c t = 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Z → Ω → Fin N → Fin r → Mat d}
    {A : Z → Fin N → Mat d} {εA a : ℝ} (hε : 0 ≤ εA) (hA : ∀ t i, MatrixChaos.frobNorm (A t i) ≤ εA)
    (hU1 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (U t ω)) μ)
    (hU2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (U t ω) ^ 2) μ)
    (ha : ∑ t, c t * ∫ ω, pgsemiFrob (U t ω) ^ 2 ∂μ ≤ a) :
    ∑ t, c t * ∫ ω, pgsemiFrob (U t ω) ∂μ ≤ Real.sqrt a ∧
      ∑ t, c t * ∫ ω, pgsemiFrob (pgstepRight (U t ω) (A t)) ∂μ ≤ εA * Real.sqrt a := by
  have h1 := (pgstep_wavg_le_sqrt hc0 hc1 (X := fun t ω ↦ pgsemiFrob (U t ω))
    (fun t ↦ (hU1 t).aestronglyMeasurable) hU2).trans (Real.sqrt_le_sqrt ha)
  refine ⟨h1, ?_⟩
  calc _ ≤ ∑ t, c t * (εA * ∫ ω, pgsemiFrob (U t ω) ∂μ) := by
        refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (hc0 t)
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ pgsemi_frob_nonneg _) ((hU1 t).const_mul _)
          (ae_of_all _ fun ω ↦ ?_)
        beta_reduce
        rw [mul_comm]
        exact pgsemi_frob_mul_right_le _ _ hε (hA t)
    _ = εA * ∑ t, c t * ∫ ω, pgsemiFrob (U t ω) ∂μ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hε

/-- A bounded continuous function of an a.e. measurable tuple is integrable. -/
private theorem pgstep_integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : (Fin N → Fin r → Mat d) → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ V, |G V| ≤ C)
    {F : Ω → Fin N → Fin r → Mat d} (hF : AEMeasurable F μ) : Integrable (fun ω ↦ G (F ω)) μ := by
  exact Integrable.of_bound (hG.measurable.comp_aemeasurable hF).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _)

/-- `hstat` of `pgstep_assemble_ae` (`04:127`–`04:129`), in the form `∑_t c_t ∫`. -/
private theorem pgstep_stat_sum (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (D : Design d r)
    {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ) {f : (Fin N → Fin r → Mat d) → ℝ}
    (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    (hU1 : ∀ t : PgPos D L' L m, Integrable (fun ω ↦ pgsemiFrob (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) b t.1.1.2.1 t.1.2) ω)) (Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) {μ' : ℝ}
    (hmean : (Nat.card (pairIndex d D.ambient L' L m) : ℝ)⁻¹ • ∑ᶠ i : pairIndex d D.ambient L' L m,
      ∫ ω, bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω ∂M.P.toMeasure =
        μ' • (1 : Mat d)) :
    ∑ t : PgPos D L' L m, pgstepWeight D L' L m t.1 * ∫ ω, fderiv ℝ f (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) b t.1.1.2.1 t.1.2) ω) (pgstepRight (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) b t.1.1.2.1 t.1.2) ω) (fun _ ↦ ∫ ω', bkobjSig M m L L'
      (latticePt D.ambient t.1.1.1.1.1, latticePt D.ambient t.1.1.1.1.2) ω' ∂M.P.toMeasure))
      ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) =
    μ' * ∑ t : PgPos D L' L m, pgstepWeight D L' L m t.1 * ∫ ω, fderiv ℝ f (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) b t.1.1.2.1 t.1.2) ω) (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) b t.1.1.2.1 t.1.2) ω) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) := by
  have hae (t : PgIdx D L' L m) : AEMeasurable (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.2) b t.1.2.1 t.2)) (Measure.pi fun _ : Fin N ↦ M.P.toMeasure) :=
    pgcopy_aemeasurable (pgstep_aemeasurable_tuple M D b (pgstep_pair_cell_sub hs t.1.1 t.1.2).2.1 t.2)
  have hone (V : Fin N → Fin r → Mat d) : pgstepRight V (fun _ ↦ 1) = V := by funext ι j; simp
  have h := pgstep_stat_hyp d hd cstar γ hcstar M hM hRot D hs b (N := N)
    (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure) (ωc := fun ι ω ↦ ω ι) (fun ι ↦ measurable_pi_apply ι)
    (fun ι ↦ (measurePreserving_eval (fun _ : Fin N ↦ M.P.toMeasure) ι).map_eq)
    (pgcopy_iIndep (F := id) aemeasurable_id)
    (U := fun i x T ω ↦ pgcopy (pgstepTuple M D L' (latticePt D.ambient i.2) b x T) ω) (fun _ _ _ _ _ ↦ rfl) hf hfn
    (fun i x T hT ↦ hU1 ⟨(⟨i, x⟩, T), (pgstepWeight_pos_iff D hs _).2 hT⟩)
    (fun i ↦ ∫ ω, bkobjSig M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2) ω ∂M.P.toMeasure) hmean
  rw [pgstep_avg_integral_pos D L' L m (fun t ht ↦ pgstep_deriv_integrable hf hfn (hae t)
      (hU1 ⟨t, ht⟩) _),
    pgstep_avg_integral_pos D L' L m (fun t ht ↦ (pgstep_deriv_integrable hf hfn (hae t) (hU1 ⟨t, ht⟩) 1).congr
      (ae_of_all _ fun ω ↦ by beta_reduce; rw [hone]))] at h
  exact h

/-- `Δ = 𝐙 − 𝐖` for `N` copies (`pgstep_Z_eq`). -/
private theorem pgstep_delta_eq {N : ℕ} (M : ABKModel d) (D : Design d r) (m L L' : ℤ) {bL bm : ℝ} (hb : bL ≠ 0)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ) (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient)
    (ω : Fin N → ℤ → ShellField d) :
    (-(1 - bL / bm)) • pgstepRight (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) bL x Tq) ω)
          (fun ι ↦ 1 + pgcopy (bkobjT M m L (latticePt D.ambient i.1)) ω ι) +
        (1 - (1 - bL / bm)) • (pgstepRight (pgcopy (pgstepTuple M D L' (latticePt D.ambient i.2) bL x Tq) ω)
            (pgcopy (bkobjSig M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2)) ω) +
          pgcopy (pgstepRd M D m L L' bL i x Tq) ω) =
      pgcopy (fun ω0 j ↦ pgstepTuple M D m 0 bm x Tq ω0 j - pgstepW M D m L bL i x Tq ω0 j) ω :=
  (eq_sub_of_add_eq' (pgstep_Z_eq M D m L L' hb i x Tq ω).symm).trans (by funext ι j; rfl)

/-- **The one step, core** (`04:105`–`04:141`, Proposition 4.5) for `r ≥ 1`, finite structure functions and
`N ∈ {1, 2}` copies: the design averages of `f(𝐙)`, `f(𝐗)`, `𝓛f(𝐗)` (the `∫ ⟨⟨·⟩⟩` forms of `pgstep_stat_copies`
and `pgstep_avg_const`) satisfy (e.prop.step) with the real structure functions. -/
theorem pgstep_one_step_core (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K → r ≠ 0 →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m →
      ∀ (hL : ∀ j, D.slot j + 2 ≤ L) (hD : ∀ j, D.slot j + 2 ≤ L'),
      (∑ j, structureFn M e' 2 L (D.slot j) (hL j)) ≠ ⊤ → (∑ j, structureFn M e' 2 L' (D.slot j) (hD j)) ≠ ⊤ →
      ∀ {N : ℕ}, (N = 1 ∨ N = 2) → ∀ f : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 f → pgsemiNorm f ≠ ⊤ →
      |∫ ω, pgstepAvg D L' L m (fun _ x T ↦ f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω))
            ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) -
        ∫ ω, pgstepAvg D L' L m (fun i x T ↦
            f (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T) ω))
            ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) -
        Real.log (profile M.nu γ cstar m / profile M.nu γ cstar L) *
          ∫ ω, pgstepAvg D L' L m (fun i x T ↦
            pgsemiL f (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T) ω))
            ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)| ≤
        C * K * (pgsemiNorm f).toReal * γ *
          ((∑ j, structureFn M e' 2 L (D.slot j) (hL j)).toReal +
            (∑ j, structureFn M e' 2 L' (D.slot j) (hD j)).toReal) := by
  obtain ⟨H1, hH1, J1, hdec⟩ := pgstep_dec d hd cstar hcstar κ hκ
  obtain ⟨H2, hH2, J2, hbf⟩ := pgstep_block_facts d hd cstar hcstar κ hκ
  obtain ⟨H3, hH3, J3, hst⟩ := pgstep_step4_data d hd cstar hcstar κ hκ
  obtain ⟨H4, hH4, J4, hsz⟩ := pgstep_sizes d hd cstar hcstar κ hκ
  obtain ⟨H5, hH5, J5, hzw⟩ := pgstep_sizes_W d hd cstar hcstar κ hκ
  obtain ⟨γK, hγK, hKM⟩ := pgstep_KM_lower d hd cstar hcstar κ hκ
  obtain ⟨γR, hγR, hrows⟩ := pgstep_rows d hd cstar hcstar κ hκ
  refine ⟨max (max (max H1 H2) (max H3 H4)) H5, le_max_of_le_left (le_max_of_le_left (le_max_of_le_left hH1)),
    max (max (max J1 J2) (max J3 J4)) J5, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨Cd, γd, hγd, hdec⟩ := hdec J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨Cb, γb, hγb, hbf⟩ := hbf J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨Ct, γt, hγt, hst⟩ := hst J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨Cs, γs, hγs, hsz⟩ := hsz J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨Cw, γw, hγw, hzw⟩ := hzw J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  refine ⟨pgstepQ d (|Cd| + |Cb| + |Ct| + |Cs| + |Cw|), min (min (min γd γb) (min γt γs)) (min (min γw γK) (min γR (1 / 256))),
    lt_min (lt_min (lt_min hγd hγb) (lt_min hγt hγs)) (lt_min (lt_min hγw hγK) (lt_min hγR (by norm_num))), ?_⟩
  intro R hR γ hγ hγle hH M hM hRot nflat hflat m hm
  simp only [le_min_iff] at hγle
  obtain ⟨⟨⟨hγd', hγb'⟩, ⟨hγt', hγs'⟩⟩, ⟨⟨hγw', hγK'⟩, hγR', hγ256⟩⟩ := hγle
  have := neZero_of_model M
  intro h L L' e' he' r D K hK hr hnf hamb hL hD hSL hSL' N hN f hf hfn
  have hHk : ∀ H, H ≤ max (max (max H1 H2) (max H3 H4)) H5 → H * (1 + R) ≤ blockLength κ γ := fun H hH' ↦
    (mul_le_mul_of_nonneg_right hH' (by linarith)).trans hH
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have hnA : nflat ≤ D.ambient := (hnf ⟨0, Nat.pos_of_ne_zero hr⟩).trans (D.slot_le _)
  have hmol : molecularRatio M.nu γ cstar (D.ambient + 2) ≤ R :=
    ((tau_properties cstar hcstar γ ⟨hγ, hγ256⟩ M.nu M.nu_pos).2.2.2 (by omega : nflat + 2 ≤ D.ambient + 2)).trans hflat
  obtain ⟨hh1, hqh, hbm, hδ1, -, μ', hμ', -, hcanc⟩ := hst R hR γ hγ hγt' (hHk H3 (by simp)) M hM hRot
    D.ambient hmol m hamb
  have hhZ : (1 : ℤ) ≤ h := by exact_mod_cast hh1
  have hjh : (0 : ℤ) ≤ j₀ * h := by positivity
  have hj : (j₁ : ℤ) * h = j₀ * h + J * h + h := by rw [hj₁]; push_cast; ring
  have hJh : (0 : ℤ) ≤ J * h := by positivity
  have hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := ⟨by omega, by omega, by omega⟩
  obtain ⟨hδs, hsz⟩ := hsz R hR γ hγ hγs' (hHk H4 (by simp)) M hM hRot nflat hflat m hm
  obtain ⟨-, hszU, hszRd, hszRv⟩ := hsz e' he' r D K hK hnf hamb hL hD
  obtain ⟨-, hszZ⟩ := hzw R hR γ hγ hγw' (hHk H5 (by simp)) M hM hRot nflat hflat m hm e' he' r D K hK hnf hamb hL hD
  have hKM' := hKM γ hγ hγK' M hM hRot r D K hK hr L' hD e' he'
  have hdec' := hdec R hR γ hγ hγd' (hHk H1 (by simp)) M hM hRot nflat hflat m hm e' he' r D K hK hnf hamb hD hN f hf hfn
  have hbf' := hbf R hR γ hγ hγb' (hHk H2 (by simp)) M hM hRot nflat hflat m hm r D hnf hnA hamb N
  set Cm := |Cd| + |Cb| + |Ct| + |Cs| + |Cw| with hCm
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hCm0 : 0 ≤ Cm := by positivity
  have hSL0 := ENNReal.toReal_nonneg (a := ∑ j, structureFn M e' 2 L (D.slot j) (hL j))
  have hSL'0 := ENNReal.toReal_nonneg (a := ∑ j, structureFn M e' 2 L' (D.slot j) (hD j))
  set SL := (∑ j, structureFn M e' 2 L (D.slot j) (hL j)).toReal
  set SL' := (∑ j, structureFn M e' 2 L' (D.slot j) (hD j)).toReal
  have hKS : 9 / 16 ≤ K * SL' := by
    have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSL')).1 hKM'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0] at this
  have hCd' : Cd ≤ Cm := (le_abs_self _).trans (by linarith [abs_nonneg Cb, abs_nonneg Ct, abs_nonneg Cs, abs_nonneg Cw])
  have hCb' : Cb ≤ Cm := (le_abs_self _).trans (by linarith [abs_nonneg Cd, abs_nonneg Ct, abs_nonneg Cs, abs_nonneg Cw])
  have hCt' : Ct ≤ Cm := (le_abs_self _).trans (by linarith [abs_nonneg Cb, abs_nonneg Cd, abs_nonneg Cs, abs_nonneg Cw])
  have hCs' : Cs ≤ Cm := (le_abs_self _).trans (by linarith [abs_nonneg Cb, abs_nonneg Ct, abs_nonneg Cd, abs_nonneg Cw])
  have hCw' : Cw ≤ Cm := (le_abs_self _).trans (by linarith [abs_nonneg Cb, abs_nonneg Ct, abs_nonneg Cs, abs_nonneg Cd])
  have hc0 (t : PgPos D L' L m) : 0 ≤ pgstepWeight D L' L m t.1 := pgstepWeight_nonneg D L' L m t.1
  have hmfr : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sqrt x := fun x _ ↦ Real.sqrt_nonneg x
  -- the sizes of `U`, `R^d`, `R^v, U Σ`, `Z - W` on one copy, as Bochner bounds
  obtain ⟨hIU, hSU⟩ := pgstep_bochner_avg D (P := M.P.toMeasure) (g := fun i x T ω ↦ ∑ j,
      matInner (pgstepTuple M D L' (latticePt D.ambient i.2) (meanFactor M L) x T ω j)
        (pgstepTuple M D L' (latticePt D.ambient i.2) (meanFactor M L) x T ω j))
    (fun i x T ω ↦ Finset.sum_nonneg fun j _ ↦ by rw [pgstep_matInner_self]; positivity)
    (fun t ↦ pgstep_aem_sumsq (pgstep_aemeasurable_tuple M D (meanFactor M L) (pgstep_pair_cell_sub hs t.1.1 t.1.2).2.1 t.2))
    (a := Cs * K) (a' := Cm * K) (mul_le_mul_of_nonneg_right hCs' hK0) (by positivity) hSL' hszU
  obtain ⟨hIR, hSR⟩ := pgstep_bochner_avg D (P := M.P.toMeasure) (g := fun i x T ω ↦ ∑ j,
      matInner (pgstepRd M D m L L' (meanFactor M L) i x T ω j) (pgstepRd M D m L L' (meanFactor M L) i x T ω j))
    (fun i x T ω ↦ Finset.sum_nonneg fun j _ ↦ by rw [pgstep_matInner_self]; positivity)
    (fun t ↦ pgstep_aem_sumsq (pgstep_aemeasurable_objects M D hs t.1 t.2 (meanFactor M L)).2.2)
    (a := Cs * K * γ ^ 2) (a' := Cm * K * γ ^ 2) (by gcongr) (by positivity) hSL' hszRd
  obtain ⟨hIV, hSV⟩ := pgstep_bochner_avg D (P := M.P.toMeasure) (g := fun i x T ω ↦ ∑ j,
      (matInner (pgstepRv M D m L L' (meanFactor M L) i x T ω j) (pgstepRv M D m L L' (meanFactor M L) i x T ω j) +
        matInner (pgstepUSig M D m L L' (meanFactor M L) i x T ω j) (pgstepUSig M D m L L' (meanFactor M L) i x T ω j)))
    (fun i x T ω ↦ Finset.sum_nonneg fun j _ ↦ add_nonneg (by rw [pgstep_matInner_self]; positivity)
      (by rw [pgstep_matInner_self]; positivity))
    (fun t ↦ by
      simp only [Finset.sum_add_distrib]
      exact (pgstep_aem_sumsq (pgstep_aem_misc M D hs t.1 t.2 (meanFactor M L) (meanFactor M m)).1).add
        (pgstep_aem_sumsq (pgstep_aem_misc M D hs t.1 t.2 (meanFactor M L) (meanFactor M m)).2.1))
    (a := Cs * K * γ) (a' := Cm * K * γ) (by gcongr) (by positivity) hSL' hszRv
  obtain ⟨hIZ, hSZ⟩ := pgstep_bochner_avg D (P := M.P.toMeasure) (g := fun i x T ω ↦ ∑ j,
      matInner (pgstepTuple M D m 0 (meanFactor M m) x T ω j - pgstepW M D m L (meanFactor M L) i x T ω j)
        (pgstepTuple M D m 0 (meanFactor M m) x T ω j - pgstepW M D m L (meanFactor M L) i x T ω j))
    (fun i x T ω ↦ Finset.sum_nonneg fun j _ ↦ by rw [pgstep_matInner_self]; positivity)
    (fun t ↦ pgstep_aem_sumsq (pgstep_aem_misc M D hs t.1 t.2 (meanFactor M L) (meanFactor M m)).2.2)
    (a := Cw * K * γ) (a' := Cm * K * γ) (by gcongr) (by positivity)
    (ENNReal.add_ne_top.2 ⟨hSL, hSL'⟩) hszZ
  rw [ENNReal.toReal_add hSL hSL'] at hSZ
  have hbL34 : 3 / 4 ≤ meanFactor M L := (hrows γ hγ hγR' M hM hRot L (D.slot ⟨0, Nat.pos_of_ne_zero hr⟩) 0
    (hL _) e' he').1
  have hbL0 : meanFactor M L ≠ 0 := by linarith
  -- the `N`-copy sizes
  let c : PgPos D L' L m → ℝ := fun t ↦ pgstepWeight D L' L m t.1
  obtain ⟨hIUN, hSUN⟩ := pgstep_lift_sum (c := c) (P := M.P.toMeasure) (N := N)
    (g := fun t ω ↦ ∑ j, matInner (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L)
        t.1.1.2.1 t.1.2 ω j) (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L)
        t.1.1.2.1 t.1.2 ω j))
    (G := fun t ω ↦ pgsemiFrob (pgcopy (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L)
        t.1.1.2.1 t.1.2) ω) ^ 2)
    (fun t ω ↦ by simp only [pgsemi_frob_sq, pgcopy, pgstep_matInner_self]) (fun t ↦ hIU t.1 t.2) hSU
  obtain ⟨hIRN, hSRN⟩ := pgstep_lift_sum (c := c) (P := M.P.toMeasure) (N := N)
    (g := fun t ω ↦ ∑ j, matInner (pgstepRd M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j)
        (pgstepRd M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j))
    (G := fun t ω ↦ pgsemiFrob (pgcopy (pgstepRd M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2) ω) ^ 2)
    (fun t ω ↦ by simp only [pgsemi_frob_sq, pgcopy, pgstep_matInner_self]) (fun t ↦ hIR t.1 t.2) hSR
  obtain ⟨hIVN, hSVN⟩ := pgstep_lift_sum (c := c) (P := M.P.toMeasure) (N := N)
    (g := fun t ω ↦ ∑ j, (matInner (pgstepRv M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j)
        (pgstepRv M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j) +
        matInner (pgstepUSig M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j)
        (pgstepUSig M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j)))
    (G := fun t ω ↦ pgsemiFrob (pgcopy (pgstepRv M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2) ω) ^ 2 +
        pgsemiFrob (pgcopy (pgstepUSig M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2) ω) ^ 2)
    (fun t ω ↦ by simp only [pgsemi_frob_sq, pgcopy, pgstep_matInner_self, Finset.sum_add_distrib]) (fun t ↦ hIV t.1 t.2) hSV
  obtain ⟨hIZN, hSZN⟩ := pgstep_lift_sum (c := c) (P := M.P.toMeasure) (N := N)
    (g := fun t ω ↦ ∑ j, matInner (pgstepTuple M D m 0 (meanFactor M m) t.1.1.2.1 t.1.2 ω j -
          pgstepW M D m L (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j)
        (pgstepTuple M D m 0 (meanFactor M m) t.1.1.2.1 t.1.2 ω j -
          pgstepW M D m L (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω j))
    (G := fun t ω ↦ pgsemiFrob (pgcopy (fun ω0 j ↦ pgstepTuple M D m 0 (meanFactor M m) t.1.1.2.1 t.1.2 ω0 j -
          pgstepW M D m L (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2 ω0 j) ω) ^ 2)
    (fun t ω ↦ by simp only [pgsemi_frob_sq, pgcopy, pgstep_matInner_self]) (fun t ↦ hIZ t.1 t.2) hSZ
  have hF := fun t : PgPos D L' L m ↦ hbf' t.1.1 t.1.2
  dsimp only at hF
  choose hfX hfU hfRd hfT hfP hfind hfcomp hfsym hfm4 hfc4 hfcov hfindP hfP1 hfm2 hfc2 hfSg hfA using hF
  have hUm : ∀ t : PgPos D L' L m, Integrable (fun ω ↦ pgsemiFrob (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L) t.1.1.2.1 t.1.2) ω)) (Measure.pi fun _ : Fin N ↦ M.P.toMeasure) :=
    fun t ↦ pgstep_integrable_of_sq_ae (pgstep_frob_continuous.measurable.comp_aemeasurable (hfU t)) (hIUN t)
  have hUS : ∀ t : PgPos D L' L m, Integrable (fun ω ↦ pgsemiFrob (pgcopy (N := N) (pgstepUSig M D m L L'
      (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2) ω)) (Measure.pi fun _ : Fin N ↦ M.P.toMeasure) := fun t ↦ by
    have hm := pgcopy_aemeasurable (N := N) (pgstep_aem_misc M D hs t.1.1 t.1.2 (meanFactor M L) (meanFactor M m)).2.1
    refine pgstep_integrable_of_sq_ae (pgstep_frob_continuous.measurable.comp_aemeasurable hm) ?_
    refine Integrable.mono (hIVN t) (((pgstep_frob_continuous.measurable.comp_aemeasurable hm).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    linarith [sq_nonneg (pgsemiFrob (pgcopy (N := N) (pgstepRv M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2) ω))]
  have hAeq (t : PgPos D L' L m) (ω : Fin N → ℤ → ShellField d) :
      pgstepRight (pgcopy (N := N) (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L)
        t.1.1.2.1 t.1.2) ω) (pgcopy (bkobjSig M m L L' (latticePt D.ambient t.1.1.1.1.1,
          latticePt D.ambient t.1.1.1.1.2)) ω) =
      pgcopy (pgstepUSig M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2) ω := rfl
  have hB0 : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  have hεA0 : 0 ≤ Real.sqrt d * (Cm * γ * (h : ℝ) ^ 4) := by positivity
  obtain ⟨hS1, hS2⟩ := pgstep_S12 (c := c) (fun t ↦ pgstepWeight_nonneg D L' L m t.1) (pgstep_pos_weights_sum D hs)
    (U := fun t ↦ pgcopy (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L) t.1.1.2.1 t.1.2))
    (A := fun t ι ↦ ∫ ω, bkobjSig M m L L' (latticePt D.ambient t.1.1.1.1.1, latticePt D.ambient t.1.1.1.1.2) ω
      ∂M.P.toMeasure) hεA0 (fun t i ↦ (hfA t).trans (by gcongr)) hUm hIUN hSUN
  have hdec_r := pgstep_real_of_ennreal hSL' (a := Cm * K * γ * (2 * (pgsemiNorm f).toReal)) (n := N)
    (by positivity) (by positivity) (by
      refine (hdec' (fun t ht ↦ hUm ⟨t, ht⟩) (fun t ht ↦ hUS ⟨t, ht⟩)).trans ?_
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by gcongr)) bot_le)
        bot_le)
  have hstat := pgstep_stat_sum d hd cstar γ hcstar M hM hRot D hs (meanFactor M L) hf hfn hUm hμ'
  have hΨ := pgstep_psi_le (c := c) (fun t ↦ pgstepWeight_nonneg D L' L m t.1) (pgstep_pos_weights_sum D hs)
    (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure)
    (g := fun (t : PgPos D L' L m) ω ↦ fderiv ℝ f (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L) t.1.1.2.1 t.1.2) ω) (pgcopy (N := N) (pgstepTuple M D L'
      (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L) t.1.1.2.1 t.1.2) ω))
    (B := (pgsemiNorm f).toReal) (fun t ω ↦ pgstep_phi_le hfn _)
  have hcancel := (hcanc _ _ hΨ _ rfl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCt' hγ.le) hB0)
  refine le_of_eq_of_le ?lhs ((pgstep_assemble_ae (Z := PgPos D L' L m) (c := c)
    (fun t ↦ pgstepWeight_nonneg D L' L m t.1) (pgstep_pos_weights_sum D hs)
    (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure) hf hfn
    (X := fun t ↦ pgcopy (pgstepTuple M D L (latticePt D.ambient t.1.1.1.1.1) (meanFactor M L) t.1.1.2.1 t.1.2))
    (U := fun t ↦ pgcopy (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.1.2) (meanFactor M L) t.1.1.2.1 t.1.2))
    (Rd := fun t ↦ pgcopy (pgstepRd M D m L L' (meanFactor M L) t.1.1.1.1 t.1.1.2.1 t.1.2))
    (T := fun t ↦ pgcopy (bkobjT M m L (latticePt D.ambient t.1.1.1.1.1)))
    (P := fun t ↦ pgcopy (bkobjP M m L L' (latticePt D.ambient t.1.1.1.1.1, latticePt D.ambient t.1.1.1.1.2)))
    (Sg := fun t ↦ pgcopy (bkobjSig M m L L' (latticePt D.ambient t.1.1.1.1.1, latticePt D.ambient t.1.1.1.1.2)))
    (fun t ι ↦ ∫ ω, bkobjSig M m L L' (latticePt D.ambient t.1.1.1.1.1, latticePt D.ambient t.1.1.1.1.2) ω
      ∂M.P.toMeasure)
    (fun t ↦ (hfX t)) (fun t ↦ (hfU t)) (fun t ↦ (hfRd t)) (fun t ↦ (hfT t)) (fun t ↦ (hfP t))
    (fun t ↦ measurable_pi_iff.2 fun ι ↦ (bkobj_measurable_Sig M m L L' _).comp (measurable_pi_apply ι))
    (fun t ↦ (hfind t)) (fun t ↦ (hfcomp t)) (fun t ↦ (hfsym t)) (fun t ↦ (hfm4 t)) (c4 := Real.sqrt d ^ 4 * (Cm * (γ * (h : ℝ)) ^ 2))
    (fun t ι ↦ (((hfc4 t)) ι).trans (by gcongr))
    (ℓ := Real.log (profile M.nu γ cstar m / profile M.nu γ cstar L)) (cc := Cm * γ)
    (fun t ι a b c' e ↦ (((hfcov t)) ι a b c' e).trans (by gcongr))
    (fun t ↦ (hfindP t)) (fun t ↦ (hfP1 t)) (fun t ↦ (hfm2 t)) (c2 := Real.sqrt d ^ 2 * (Cm * γ * (h : ℝ)))
    (fun t ι ↦ (((hfc2 t)) ι).trans (by gcongr))
    (by positivity) (εA := Real.sqrt d * (Cm * γ * (h : ℝ) ^ 4)) (by positivity)
    (fun t i ↦ ((hfA t)).trans (by gcongr))
    (δ := 1 - meanFactor M L / meanFactor M m) (σ := Real.sqrt γ) (ρ := γ) hδ1 (Real.sqrt_pos.2 hγ) hγ
    hUm
    (fun t ↦ (hIZN t).congr (ae_of_all _ fun ω ↦ by
      beta_reduce; rw [pgstep_delta_eq M D m L L' hbL0 t.1.1.1.1 t.1.1.2.1 t.1.2 ω]))
    hIVN
    hUS hIRN
    (SΔ := N * (Cm * K * γ * (SL + SL')))
    (le_of_eq_of_le (Finset.sum_congr rfl fun t _ ↦ by
      congr 1
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        beta_reduce; rw [pgstep_delta_eq M D m L L' hbL0 t.1.1.1.1 t.1.1.2.1 t.1.2 ω])) hSZN)
    hSVN hSRN
    (S1 := Real.sqrt (N * (Cm * K * SL'))) (S2 := Real.sqrt d * (Cm * γ * (h : ℝ) ^ 4) * Real.sqrt (N * (Cm * K * SL')))
    hS1 hS2 (Bd := N * (Cm * K * γ * (2 * (pgsemiNorm f).toReal) * SL')) hdec_r hstat hcancel).trans
    ((pgstep_core_arith (by omega) hN hCm0 hK.1 hB0 hγ hγ1 hh1 hqh hSL0 hSL'0 hKS
      (hδs.trans (by gcongr))).trans_eq (by ring)))
  obtain ⟨CL, -, hCL⟩ := pgsemi_generator_le d
  have hmu := fun (t : PgIdx D L' L m) ↦ pgcopy_aemeasurable (N := N)
    (pgstep_aemeasurable_tuple M D (meanFactor M m) (pgstep_pair_cell_sub hs t.1.1 t.1.2).2.2 t.2)
  have hmx := fun (t : PgIdx D L' L m) ↦ pgcopy_aemeasurable (N := N)
    (pgstep_aemeasurable_tuple M D (meanFactor M L) (pgstep_pair_cell_sub hs t.1.1 t.1.2).1 t.2)
  have e1 := pgstep_avg_integral_pos D L' L m (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure)
    (g := fun _ x T ω ↦ f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω))
    (fun t _ ↦ pgstep_integrable_bdd hf.continuous (pgsemi_abs_le_norm hfn) (hmu t))
  have e2 := pgstep_avg_integral_pos D L' L m (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure)
    (g := fun i x T ω ↦ f (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T) ω))
    (fun t _ ↦ pgstep_integrable_bdd hf.continuous (pgsemi_abs_le_norm hfn) (hmx t))
  have e3 := pgstep_avg_integral_pos D L' L m (μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure)
    (g := fun i x T ω ↦ pgsemiL f (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T) ω))
    (fun t _ ↦ pgstep_integrable_bdd (pgsemiL_continuous hf) (fun V ↦ hCL (by omega) hfn V) (hmx t))
  rw [e1, e2, e3]
  congr 3
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    beta_reduce; rw [pgstep_Z_eq M D m L L' hbL0 t.1.1.1.1 t.1.1.2.1 t.1.2 ω])

end IntermittentField
