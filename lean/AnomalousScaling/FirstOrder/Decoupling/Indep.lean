module

public import AnomalousScaling.Interfaces.Section3
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.completion
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.FirstOrder.Decoupling.Pair
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.FirstOrder.Decoupling.Version
import AnomalousScaling.Root.Defs.Expansion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The decoupling with an independent factor: the Fubini layer

AZ Theorem `t.decoupling`, generalized. A test map `Φ` of one pair which depends on an independent
random element `ω'` of `(Ω', μ')`, measurably for `𝓕_{≤L'}(W'_i) ⊗ 𝓐'`, is handled section by
section: for almost every `ω'` the section `Φ(·, ω')` meets the hypotheses of the one-copy result,
whose `L¹` bound does not depend on `Φ`, so Fubini's theorem gives the integrability and the bound
on the product. `coarse_slope_decoupling_indep_of_if` then proves the generalized Theorem 3.18 from
Proposition 3.16(b) and Theorem 3.17 (as premises) and the Proposition `p.block`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg vecNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- A function of `x` and `g x`, jointly measurable for a σ-algebra whose sets are
null-measurable, is a.e. measurable. -/
private theorem dec_aemeasurable_comp {X E : Type*} {m₀ : MeasurableSpace X}
    [mX : MeasurableSpace X] {μ : Measure X} [MeasurableSpace E]
    (hm₀ : ∀ s, MeasurableSet[m₀] s → NullMeasurableSet s μ) {f : X × E → ℝ}
    (hf : @Measurable _ _ (@Prod.instMeasurableSpace _ _ m₀ _) _ f) {g : X → E}
    (hg : Measurable g) : AEMeasurable (fun x ↦ f (x, g x)) μ := by
  refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  have h1 : @Measurable _ _ (inferInstance : MeasurableSpace (NullMeasurableSpace X μ)) m₀
      fun x : X ↦ x := hm₀
  have h2 : @Measurable _ _ (inferInstance : MeasurableSpace (NullMeasurableSpace X μ)) _ g :=
    fun t ht ↦ (hg ht).nullMeasurableSet
  exact (h1.prodMk h2) (hf hs)

/-- The Fubini layer for one pair: `hmain` is the one-copy result (the `L¹` bound `K'` does not
depend on the test map), `Φ` depends on the independent factor `(Ω', μ')`. -/
theorem dec_indep_pair [NeZero d] (M : ABKModel d) {p : ℝ} (hp : 0 ≤ p)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) {w : (ℤ → ShellField d) → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hPm : Measurable[sigmaIoc M L' m] (laggedFactor M hs i)) {K : ℝ}
    (hmain : ∃ K' : ℝ, ∀ {Φ : (ℤ → ShellField d) → Mat d → Mat d},
      (∀ A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ ω A) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * w ω ∧
        matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') * w ω) →
      Integrable (fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
      |∫ ω, matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure) ∂M.P.toMeasure| ≤ K ∧
      ∫ ω, |matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)| ∂M.P.toMeasure ≤ K')
    {Ω' : Type*} [mΩ : MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Φ : (ℤ → ShellField d) × Ω' → Mat d → Mat d}
    (hΦm : ∀ A, Measurable[(sigmaLE M L' (cube (latticePt n i.1.2) L')).prod mΩ]
      fun z ↦ Φ z A)
    (hΦb : ∀ᵐ z ∂M.P.toMeasure.prod μ', ∀ A A' : Mat d,
      matrixOperatorNorm (Φ z A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * w z.1 ∧
      matrixOperatorNorm (Φ z A - Φ z A') ≤ p * Real.exp ((p - 2) *
        (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
          matrixOperatorNorm (A - A') * w z.1) :
    Integrable (fun z ↦ matInner (Φ z (laggedFactor M hs i z.1))
      (coarseSlope M hs i z.1 - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure))
        (M.P.toMeasure.prod μ') ∧
    |∫ z, matInner (Φ z (laggedFactor M hs i z.1))
      (coarseSlope M hs i z.1 - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)
        ∂M.P.toMeasure.prod μ'| ≤ K := by
  classical
  obtain ⟨K', hK'⟩ := hmain
  set μ := M.P.toMeasure
  set ES : Mat d := ∫ ω', coarseSlope M hs i ω' ∂μ
  set F : (ℤ → ShellField d) × Ω' → ℝ := fun z ↦
    matInner (Φ z (laggedFactor M hs i z.1)) (coarseSlope M hs i z.1 - ES) with hF
  -- the sections
  have hsec : ∀ᵐ ω' ∂μ', Integrable (fun ω ↦ F (ω, ω')) μ ∧ |∫ ω, F (ω, ω') ∂μ| ≤ K ∧
      ∫ ω, |F (ω, ω')| ∂μ ≤ K' := by
    have h := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ') (ν := μ)).quasiMeasurePreserving.ae hΦb)
    filter_upwards [h] with ω' hω'
    exact hK' (Φ := fun ω ↦ Φ (ω, ω'))
      (fun A ↦ (hΦm A).comp (@measurable_prodMk_right _ _
        (sigmaLE M L' (cube (latticePt n i.1.2) L')) _ ω')) hω'
  -- the joint measurability
  have hAE : AEStronglyMeasurable F (μ.prod μ') := by
    obtain ⟨Ψ, hΨe, hΨm, -, -, -⟩ := dec_phi_version (μ := μ.prod μ')
      (m₀ := (sigmaLE M L' (cube (latticePt n i.1.2) L')).prod mΩ)
      (v := fun z ↦ w z.1) hp (fun z ↦ hw z.1) (fun A ↦ (hΦm A).mono le_sup_left le_rfl) hΦb
    have hPae : AEMeasurable (fun ω a b ↦ laggedFactor M hs i ω a b) μ :=
      NullMeasurable.aemeasurable (hPm.mono (AnomalousScaling.Root.completion_le_completedSigma M
        (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl)
    set P₀ := hPae.mk _
    obtain ⟨St, hStm, hSte⟩ := dec_slope_version M hs i
    have hnull : ∀ s, MeasurableSet[completion (μ.prod μ')
        ((sigmaLE M L' (cube (latticePt n i.1.2) L')).prod mΩ)] s →
        NullMeasurableSet s (μ.prod μ') := by
      have h1 : @Measurable _ _ (inferInstance : MeasurableSpace (NullMeasurableSpace
          ((ℤ → ShellField d) × Ω') (μ.prod μ')))
          ((sigmaLE M L' (cube (latticePt n i.1.2) L')).prod mΩ) fun z ↦ z :=
        (show @Measurable _ _ _ (sigmaLE M L' (cube (latticePt n i.1.2) L')) _ from
          fun t ht ↦ (show NullMeasurableSet t μ from
            AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _ t ht).preimage
            Measure.quasiMeasurePreserving_fst).prodMk
          fun t ht ↦ ((measurable_snd ht).nullMeasurableSet)
      intro s hs
      exact (sup_le (fun s hs ↦ h1 hs) (MeasurableSpace.generateFrom_le fun s hs ↦
        NullMeasurableSet.of_null hs) :
          completion (μ.prod μ') ((sigmaLE M L' (cube (latticePt n i.1.2) L')).prod mΩ) ≤
            (inferInstance : MeasurableSpace (NullMeasurableSpace
              ((ℤ → ShellField d) × Ω') (μ.prod μ')))) s hs
    have hP₀m : Measurable P₀ := hPae.measurable_mk
    have hΨP : ∀ a b, AEMeasurable (fun z : (ℤ → ShellField d) × Ω' ↦
        Ψ z (Matrix.of (P₀ z.1)) a b) (μ.prod μ') := fun a b ↦
      dec_aemeasurable_comp hnull (hΨm a b) (g := fun z ↦ P₀ z.1) (hP₀m.comp measurable_fst)
    have hStpi : ∀ a b, Measurable fun ω ↦ St ω a b := fun a b ↦
      ((hStm a b).mono (shellsSigma_le_pi _)).measurable
    refine (AEMeasurable.aestronglyMeasurable (μ := μ.prod μ') (f := fun z ↦ ∑ a, ∑ b,
      Ψ z (Matrix.of (P₀ z.1)) a b * (St z.1 a b - ES a b)) ?_).congr ?_
    · exact Finset.aemeasurable_fun_sum _ fun a _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦
        (hΨP a b).mul (((hStpi a b).comp measurable_fst).aemeasurable.sub_const _)
    filter_upwards [hΨe, Measure.quasiMeasurePreserving_fst.ae hPae.ae_eq_mk,
      Measure.quasiMeasurePreserving_fst.ae hSte] with z h1 h2 h3
    have hL : laggedFactor M hs i z.1 = Matrix.of (P₀ z.1) := by
      have h2' : (fun a b ↦ laggedFactor M hs i z.1 a b) = P₀ z.1 := h2
      rw [← h2']
      rfl
    simp only [hF, dec_matInner_eq, hL, h3, ← h1, Matrix.sub_apply]
  -- integrability and the bound
  have hint : Integrable F (μ.prod μ') := by
    rw [integrable_prod_iff' hAE]
    refine ⟨hsec.mono fun _ h ↦ h.1, ?_⟩
    refine (integrable_const K').mono' hAE.prod_swap.norm.integral_prod_right'
      (hsec.mono fun ω' h ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact h.2.2
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  have h := norm_integral_le_of_norm_le_const (μ := μ') (f := fun ω' ↦ ∫ ω, F (ω, ω') ∂μ) (C := K)
    (hsec.mono fun _ h ↦ h.2.1)
  rwa [probReal_univ, mul_one] at h

/-- The bound `p ≤ c (γh)^{-1/2}` of the admissible range gives `p²γh ≤ c²`. -/
private theorem dec_range_sq {γ h p c : ℝ} (hγh : 0 < γ * h) (hp : 0 ≤ p)
    (hpc : p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ))) : p ^ 2 * (γ * h) ≤ c ^ 2 := by
  have hsq : 0 < Real.sqrt (γ * h) := Real.sqrt_pos.2 hγh
  rw [Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hsq] at hpc
  have h2 := pow_le_pow_left₀ (mul_nonneg hp hsq.le) hpc 2
  rwa [mul_pow, Real.sq_sqrt hγh.le] at h2

/-- The block constants of the decoupling (Proposition `p.block`), on the range of the pressure:
the lagged factor `P_i` is `𝓕_{(L',m]}`-measurable, its increments `Δ_k` are of order `√γ` in `L⁴`,
and `exp(2p(‖P_i - 1‖ + ‖Δ_k‖))` has a bounded mean. -/
theorem exists_dec_block_inputs (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ c₀ A₁ C₃ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ A₁ ∧ 1 ≤ C₃ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m, L' < m ∧ ∀ i : pairIndex d n L' L m,
      Measurable[sigmaIoc M L' m] (laggedFactor M hs i) ∧ ∀ k ∈ Finset.Ioc L' m,
        AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
        eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
          ENNReal.ofReal (C₃ * Real.sqrt γ) ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤ ENNReal.ofReal A₁ := by
  obtain ⟨J₁, hblk⟩ := AnomalousScaling.block_independence d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨hblk1, c₃, γ₃, A₁, C₃, hc₃, -, hγ₃, -, hA₁, hC₃, hblk2⟩ := hblk J j J₀ hJ hj hJ₀
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  refine ⟨min 1 (c₃ / (j + 1)), A₁, C₃, lt_min one_pos (div_pos hc₃ hj1), min_le_left _ _, hA₁, hC₃,
    fun c hc hcle ↦ ?_⟩
  obtain ⟨hc1, hcc₃⟩ := le_min_iff.1 hcle
  obtain ⟨γ₄, hγ₄, -, hthr⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0 (a := 1) one_pos 1
    (div_pos hc₃ hj1)
  refine ⟨min (1 / 256) (min γ₃ γ₄), lt_min (by norm_num) (lt_min hγ₃ hγ₄), min_le_left _ _, ?_⟩
  intro γ p hγp M hM hRot n r b hb m L L' hm hL hL' hs
  obtain ⟨hγ0, hγle, hp, hpc⟩ := hγp
  dsimp only at hγ0 hγle hp hpc
  simp only [le_min_iff] at hγle
  obtain ⟨hγ256, hγle3, hγle4⟩ := hγle
  have hMγ : M.gamma = γ := hM.1
  -- the block length
  have hh : 0 < blockLength κ γ := by
    have h := r.pos
    rw [hMγ] at h
    omega
  have hhR : (0 : ℝ) < (blockLength κ γ : ℝ) := by exact_mod_cast hh
  have hγh : γ * (blockLength κ γ : ℝ) ≤ c₃ / (j + 1) := by
    have h := (hthr γ hγ0 hγle4 (blockLength κ γ).toNat (Int.toNat_of_nonneg hh.le)).2
    have e : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hh.le
    rwa [Real.rpow_one, Real.rpow_one, e] at h
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  set p' : ℝ := max 1 (p / 8) with hp'
  have hp'c : p' ^ 2 * γ * (j + 1) * blockLength κ γ ≤ c₃ := by
    have key : p' ^ 2 * (γ * blockLength κ γ) ≤ c₃ / (j + 1) := by
      rcases le_total (p / 8) 1 with h | h
      · rw [hp', max_eq_left h, one_pow, one_mul]
        exact hγh
      · rw [hp', max_eq_right h]
        have h1 := dec_range_sq (mul_pos hγ0 hhR) hp0 hpc
        have h2 : c ^ 2 ≤ c := by
          rw [sq]
          exact mul_le_of_le_one_left hc.le hc1
        have h3 : 0 ≤ p ^ 2 * (γ * blockLength κ γ) :=
          mul_nonneg (sq_nonneg _) (mul_pos hγ0 hhR).le
        refine le_trans ?_ (h1.trans (h2.trans hcc₃))
        rw [div_pow, div_mul_eq_mul_div]
        exact div_le_self h3 (by norm_num)
    rw [le_div_iff₀ hj1] at key
    refine le_trans (le_of_eq ?_) key
    ring
  -- the scales
  have hL'm : L' < m := by
    have e : m - L' = ((j : ℤ) + 1) * blockLength κ M.gamma := by
      rw [hm, hL']
      simp only [residueScale]
      ring
    have h : 0 < ((j : ℤ) + 1) * blockLength κ M.gamma := mul_pos (by positivity) (hMγ ▸ hh)
    omega
  refine ⟨hL'm, fun i ↦ ⟨((hblk1 γ hγ0 hγ256 M hM hRot n r b hb m L L' hm hL hL' hs i).2).1,
    fun k hk ↦ ?_⟩⟩
  have hk := hblk2 γ hγ0 hγle3 hγ256 p' (le_max_left _ _) hp'c M hM hRot n r b hb m L L' hm hL hL' hs
    i k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2
  refine ⟨hk.2.1, hk.2.2.2.1, (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_)).trans hk.2.2.2.2⟩
  have h8 : 2 * p ≤ 16 * p' := by
    have h := le_max_right 1 (p / 8)
    linarith only [h]
  exact mul_le_mul h8 (add_le_add (le_add_of_nonneg_right (matrixOperatorNorm_nonneg _)) le_rfl)
    (add_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _))
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _)))

/-- **AZ Theorem `t.decoupling`, generalized**, from Proposition `p.oneshell` and Theorem
`t.stability`: the test map of a pair has the averaged weight and may depend on an independent
random element. -/
theorem coarse_slope_decoupling_indep_of_if (h316 : AnomalousScaling.Interfaces.oneShellChangesStmt)
    (h317 : AnomalousScaling.Interfaces.localStabilityStmt) :
    AnomalousScaling.Interfaces.coarseSlopeDecouplingIndepStmt := by
  intro d hd cstar hcstar κ hκ
  have : NeZero d := ⟨by omega⟩
  obtain ⟨J₁a, hA⟩ := h316 d hd cstar hcstar κ hκ
  obtain ⟨J₁b, hB⟩ := h317 d hd cstar hcstar κ hκ
  obtain ⟨J₁c, hblk⟩ := exists_dec_block_inputs d hd cstar hcstar κ hκ
  refine ⟨max J₁a (max J₁b J₁c), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨-, K₁, c₁, hK₁, hc₁, hc₁1, hA⟩ := hA J j J₀ hJ.1 hj hJ₀
  obtain ⟨K₂, c₂, hK₂, hc₂, -, hB⟩ := hB J j J₀ hJ.2.1 hj hJ₀
  obtain ⟨c₃, A₁, C₃, hc₃, hc₃1, hA₁, hC₃, hblk⟩ := hblk J j J₀ hJ.2.2 hj hJ₀
  have hK₁0 : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hK₂0 : 0 ≤ K₂ := zero_le_one.trans hK₂
  have hC₃0 : 0 ≤ C₃ := zero_le_one.trans hC₃
  have hA₁0 : 0 ≤ A₁ := zero_le_one.trans hA₁
  refine ⟨max 1 ((d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂)),
    min c₁ (min c₂ c₃), le_max_left _ _, lt_min hc₁ (lt_min hc₂ hc₃),
    (min_le_right _ _).trans ((min_le_right _ _).trans hc₃1), fun c hc hcle ↦ ?_⟩
  simp only [le_min_iff] at hcle
  obtain ⟨hcc₁, hcc₂, hcc₃⟩ := hcle
  obtain ⟨γ₁, hγ₁, hγ₁256, hA⟩ := hA c hc hcc₁
  obtain ⟨γ₂, hγ₂, -, hB⟩ := hB c hc hcc₂
  obtain ⟨γ₃, hγ₃, -, hblk⟩ := hblk c hc hcc₃
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), (min_le_left _ _).trans hγ₁256, ?_⟩
  intro γ p hγp M hM hRot n e e' he he' r b hb hmono m L L' hm hL hL' hs
  obtain ⟨hγ0, hγle, hp, hpc⟩ := hγp
  dsimp only at hγ0 hγle hp hpc
  simp only [le_min_iff] at hγle
  obtain ⟨hγle1, hγle2, hγle3⟩ := hγle
  have hγ256 : γ ≤ 1 / 256 := hγle1.trans hγ₁256
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  obtain ⟨hL'm, hblk⟩ := hblk γ p ⟨hγ0, hγle3, hp, hpc⟩ M hM hRot n r b hb m L L' hm hL hL' hs
  have hS : 0 < structureFunction M n e e' p L' ∧ structureFunction M n e e' p L' < ⊤ := by
    have h := hmono (b - 1 - j) (b - 1 - j) le_rfl (by omega)
    have e : L' = n + 2 + r + ((b - 1 - j : ℕ) : ℤ) * blockLength κ M.gamma := by
      have e' : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j := by omega
      rw [hL', e']
      rfl
    rw [e]
    exact ⟨h.1, h.2.1⟩
  have hmain : ∀ i : pairIndex d n L' L m, ∃ K' : ℝ, ∀ {Φ : (ℤ → ShellField d) → Mat d → Mat d},
      (∀ A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ ω A) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) *
          ((structureFunction M n e e' p L').toReal +
            cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p) ∧
        matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') *
              ((structureFunction M n e e' p L').toReal +
                cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) →
      Integrable (fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
      |∫ ω, matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure) ∂M.P.toMeasure| ≤
        (d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂) * p * γ *
          (structureFunction M n e e' p L').toReal ∧
      ∫ ω, |matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)| ∂M.P.toMeasure ≤
        K' := by
    intro i
    have hrange : ∀ γ' : ℝ, γ ≤ γ' → (γ, p) ∈ admissibleRange κ c γ' := fun γ' h ↦
      ⟨hγ0, h, hp, hpc⟩
    have hone := hA γ p (hrange _ hγle1) M hM hRot n e e' he he' r b hb hmono m L L' hm hL hL' hs i
    obtain ⟨hSig, Xt, hXtm, hXti, hstab⟩ :=
      hB γ p (hrange _ hγle2) M hM hRot n e e' he he' r b hb hmono m L L' hm hL hL' hs i
    refine dec_pair hcstar ⟨hγ0, hγ256⟩ M hM hRot he he' hp hs hL'm i hS.1 hS.2
      hA₁ hC₃0 hK₁0 hK₂0 (hblk i).1 (fun k h ↦ ((hblk i).2 k h).1)
      (fun k h ↦ ((hblk i).2 k h).2.1) (fun k h ↦ ((hblk i).2 k h).2.2) hSig hone hXtm hXti hstab
  have hpγS : 0 ≤ p * γ * (structureFunction M n e e' p L').toReal :=
    mul_nonneg (mul_nonneg hp0 hγ0.le) ENNReal.toReal_nonneg
  have hK : 0 ≤ (d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂) * p * γ *
      (structureFunction M n e e' p L').toReal := by
    have h : 0 ≤ (d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg hA₁0 hC₃0) hK₁0)
        (mul_nonneg (mul_nonneg (by norm_num) hA₁0) hK₂0))
    exact (mul_nonneg h hpγS).trans_eq (by ring)
  have hs0 : 0 ≤ (structureFunction M n e e' p L').toReal := ENNReal.toReal_nonneg
  intro Ω' _ μ' _ Φ hΦm hΦb
  have hQ := fun i ↦ dec_indep_pair M hp0 hs i (w := fun ω ↦ (structureFunction M n e e' p L').toReal +
    cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)
    (fun ω ↦ add_nonneg hs0 (div_nonneg (finsum_nonneg fun y ↦
      Real.rpow_nonneg (Homogenization.Book.Ch02.vecNorm_nonneg _) _) (Nat.cast_nonneg _)))
    (hblk i).1 (hmain i) (hΦm i) (hΦb i)
  have := AnomalousScaling.Proof.finite_pairIndex d n L' L m
  have := Fintype.ofFinite (pairIndex d n L' L m)
  simp only [finsum_eq_sum_of_fintype]
  have hN : (0 : ℝ) ≤ Nat.card (pairIndex d n L' L m) := Nat.cast_nonneg _
  refine ⟨(integrable_finsetSum _ fun i _ ↦ (hQ i).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun i _ ↦ (hQ i).1, abs_div, abs_of_nonneg hN]
  refine (div_le_of_le_mul₀ hN hK ?_).trans ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hQ i).2).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]
  · have h := mul_le_mul_of_nonneg_right
      (le_max_right 1 ((d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂))) hpγS
    simpa only [mul_assoc] using h

end AnomalousScaling.FirstOrder
