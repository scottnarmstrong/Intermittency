module

public import AnomalousScaling.SecondOrder.Slopes.Conditional
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Common.Range.Arithmetic

/-!
# The inputs of the coarse-slope lemma

The pieces of AZ Lemma `l.so.slopes` (`sections/11-second-order.tex:64-91`) which precede the
construction of `Z`: the completed law, the linear slope as a variable independent of
`𝓕_{≤l}`, the weighted moments of the eighth power of a variable admissible at a root, and the
smallness conditions on `γ` used for the norms of the remainder.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Root.Algebra.Expansion AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

/-! ### The completed law -/

theorem so_ae_completedLaw (M : ABKModel d) {P : (ℤ → ShellField d) → Prop}
    (h : ∀ᵐ ω ∂M.P.toMeasure, P ω) : ∀ᵐ ω ∂completedLaw M, P ω :=
  ae_iff.2 (ae_iff.1 h)

theorem so_lintegral_completedLaw (M : ABKModel d) {f : (ℤ → ShellField d) → ℝ≥0∞}
    (hf : AEMeasurable f M.P.toMeasure) :
    ∫⁻ ω, f ω ∂completedLaw M = ∫⁻ ω, f ω ∂M.P.toMeasure := by
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  rw [lintegral_congr_ae (so_ae_completedLaw M hf.ae_eq_mk), lintegral_congr_ae hf.ae_eq_mk,
    ← lintegral_trim (pi_le_completedSigma M) hf.measurable_mk, htrim]

/-- The integral for the law is at most the integral for its completion, for any integrand. -/
theorem so_lintegral_le_completedLaw (M : ABKModel d)
    (f : (ℤ → ShellField d) → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂M.P.toMeasure ≤ ∫⁻ ω, f ω ∂completedLaw M := by
  obtain ⟨g, hg, hle, he⟩ := exists_measurable_le_lintegral_eq M.P.toMeasure f
  rw [he, ← so_lintegral_completedLaw M hg.aemeasurable]
  exact lintegral_mono hle

theorem so_measurable_completed (M : ABKModel d) {β : Type*} [MeasurableSpace β]
    {f : (ℤ → ShellField d) → β} (hf : AEMeasurable f M.P.toMeasure) :
    Measurable[completedSigma M] f :=
  hf.nullMeasurable

private theorem so_indep_sigmaIoc_aux (M : ABKModel d) (l l' : ℤ) :
    Indep (sigmaLE M l Set.univ) (sigmaIoc M l l') M.P.toMeasure :=
  indep_of_indep_of_le_left
    (Block.blk_indep_shellSigma M (S := Set.Iic l) (T := Set.Ioc l l')
      (Set.Iic_disjoint_Ioc le_rfl))
    (Block.blk_sigmaLE_le_shellSigma M l Set.univ)

/-- `𝓕_{≤l}` is independent of every σ-algebra of shells of scales above `l`. -/
theorem so_indep_sigmaIoc (M : ABKModel d) (l l' : ℤ)
    {A : MeasurableSpace (ℤ → ShellField d)} (hA : A ≤ sigmaIoc M l l') :
    @Indep _ (sigmaLE M l Set.univ) A (completedSigma M) (completedLaw M) :=
  (Indep_iff _ _ _).2 fun s t hs ht ↦
    (Indep_iff _ _ _).1 (so_indep_sigmaIoc_aux M l l') s t hs (hA _ ht)

/-! ### The linear slope -/

/-- The linear slope of Theorem `t.two.level`(b): its norm is a.e. equal to a variable which is
independent of `𝓕_{≤l}`. -/
theorem so_linearSlope (M : ABKModel d) {l L m : ℤ} (hlL : l ≤ L) (hLm : L ≤ m)
    {Θ : ℤ → ShellField d → Mat d} {B : ℤ → ℤ → ShellField d → ShellField d → Mat d}
    (hΘ : ∀ k, AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ Θ k (ω k)) M.P.toMeasure)
    (hB : ∀ k k', AEStronglyMeasurable
      (fun ω : ℤ → ShellField d ↦ B k k' (ω k) (ω k')) M.P.toMeasure)
    {S : (ℤ → ShellField d) → Mat d}
    (hS : ∀ᵐ ω ∂M.P.toMeasure, S ω = (∑ k ∈ Finset.Ioc l m, Θ k (ω k)) +
      ∑ k ∈ Finset.Ioc l L, ∑ k' ∈ Finset.Ioc L m, B k k' (ω k) (ω k')) :
    ∃ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] X ∧
      @Indep _ (sigmaLE M l Set.univ) (MeasurableSpace.comap X inferInstance)
        (completedSigma M) (completedLaw M) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (matrixOperatorNorm (S ω)) = X ω) ∧
      ∀ t : ℝ, 0 < t → eLpNorm X (ENNReal.ofReal t) (completedLaw M) =
        eLpNorm (fun ω ↦ matrixOperatorNorm (S ω)) (ENNReal.ofReal t) M.P.toMeasure := by
  set F : (ℤ → ShellField d) → Mat d := fun ω ↦ (∑ k ∈ Finset.Ioc l m, Θ k (ω k)) +
    ∑ k ∈ Finset.Ioc l L, ∑ k' ∈ Finset.Ioc L m, B k k' (ω k) (ω k') with hF
  have hFm : AEStronglyMeasurable F M.P.toMeasure :=
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hΘ k).add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun k' _ ↦ hB k k')
  have hNm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (F ω)) M.P.toMeasure :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hFm
  obtain ⟨G, hG, hFG⟩ := so_exists_measurable_shellsSigma M (Set.Ioc l m) hNm.aemeasurable
    fun ω η h ↦ by
      refine congrArg matrixOperatorNorm (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_Ioc.1 hk)])
        (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_))
      rw [Finset.mem_Ioc] at hk hk'
      rw [h k ⟨hk.1, hk.2.trans hLm⟩, h k' ⟨hlL.trans_lt hk'.1, hk'.2⟩]
  set X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (G ω) with hX
  have hXs : Measurable[shellsSigma d (Set.Ioc l m)] X := hG.ennreal_ofReal
  have hXm : Measurable X := hXs.mono (shellsSigma_le_pi _) le_rfl
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (matrixOperatorNorm (S ω)) = X ω := by
    filter_upwards [hS, hFG] with ω h1 h2
    rw [h1]
    exact congrArg ENNReal.ofReal h2
  refine ⟨X, hXm.mono (pi_le_completedSigma M) le_rfl,
    so_indep_sigmaIoc M l m (hXs.comap_le.trans le_sup_left), hae, fun t ht ↦ ?_⟩
  have hSm : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (S ω)) M.P.toMeasure :=
    hNm.congr (hS.mono fun ω h ↦ (congrArg matrixOperatorNorm h).symm)
  rw [eLpNorm_completedLaw M hXm.aemeasurable, so_eLpNorm_ofReal hXm.aemeasurable ht,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [ht]) ENNReal.ofReal_ne_top hSm,
    ENNReal.toReal_ofReal ht.le]
  refine congrArg (· ^ (1 / t)) (lintegral_congr_ae (hae.mono fun ω h ↦ ?_))
  change X ω ^ t = ‖matrixOperatorNorm (S ω)‖ₑ ^ t
  rw [← h, Real.enorm_of_nonneg (matrixOperatorNorm_nonneg _)]

/-! ### The eighth power of an admissible variable -/

private def soDiag {ι : Type*} (i : ι) : (n : ℕ) → PowerIndex ι n
  | 0 => i
  | n + 1 => (soDiag i n, i)

private theorem so_index_diag {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι]
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
    {error : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion (m := m) ι μ outside countExp error Y) (i : ι) (n : ℕ) :
    ((E.power n).index (soDiag i n)).factors.length = (n + 1) * (E.index i).factors.length ∧
      ((E.power n).index (soDiag i n)).rate = (n + 1) * (E.index i).rate := by
  induction n with
  | zero => exact ⟨(one_mul _).symm, (one_mul _).symm⟩
  | succ n ih =>
    have h : (E.power (n + 1)).index (soDiag i (n + 1)) =
        ((E.power n).index (soDiag i n)).append (E.index i) := rfl
    rw [h]
    refine ⟨?_, ?_⟩
    · rw [PureIndex.append, List.length_append, ih.1, Nat.succ_mul (n + 1)]
    · rw [PureIndex.append, Nat.succ_mul (n + 1), ← ih.2]

/-- A variable admissible at a root: its eighth power has an admissible expansion, whose norm of
order `q` is bounded by the eighth power of the bound of order `8q` (`11:87`,
Lemma `l.root.calculus`(a)). -/
theorem so_eighth_power [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ}
    {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D a : ℕ} {Y : (ℤ → ShellField d) → ℝ≥0∞}
    {B : ℝ≥0∞ → ℝ≥0∞} (hY : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
        fun ω ↦ Y ω ^ 8),
      (∀ α, (E.index α).Admissible D a) ∧
        E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ B (8 * q) ^ 8 := by
  obtain ⟨-, ι, hι, E, hE, hE16, hn⟩ := hY
  have h16 : ∀ i, (E.index i).Admissible (D / 16) (a / 16) := fun i ↦ by
    obtain ⟨h1, h2, -⟩ := hE16 (soDiag i 15)
    rw [(so_index_diag E i 15).1] at h1
    rw [(so_index_diag E i 15).2] at h2
    exact ⟨by omega, by omega, (hE i).2.2⟩
  refine ⟨PowerIndex ι 7, inferInstance, E.power 7, fun α ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := E.admissible_power h16 7 α
    exact ⟨by omega, by omega, h3⟩
  · have h := E.norm_power_le (outsideSigma_le_completedSigma M V) CX
      (radiusProfile Ct p M.gamma rs) hq hqt 7
    rw [show ((7 : ℕ) : ℝ≥0∞) + 1 = 8 by norm_num] at h
    exact h.trans (pow_le_pow_left₀ zero_le (hn _) 8)

/-! ### Smallness of the norms -/

/-- The conditions on `γ` of `11:16,69-71`. -/
theorem so_threshold {κ cH C : ℝ} (hκ : 2 / 3 < κ) {J J0 : ℕ} (hJ : 1 / 4 < (J : ℝ) * κ * cH) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ h : ℕ,
      (h : ℤ) = blockLength κ γ →
      1 ≤ (h : ℝ) ∧ γ ^ (1 / 2 : ℝ) * (h : ℝ) ^ 4 ≤ 1 / 4 ∧
      γ ^ (15 / 64 : ℝ) * (h : ℝ) ^ C ≤ 1 ∧
      γ ^ ((J : ℝ) * κ * cH - 1 / 4) * (h : ℝ) ≤ (1 + (J0 : ℝ))⁻¹ ∧
      γ ^ (1 / 4 : ℝ) * (h : ℝ) ≤ 1 := by
  have ha : 0 < (J : ℝ) * κ * cH - 1 / 4 := sub_pos.2 hJ
  obtain ⟨g1, g1p, g1l, H1⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 1
    (a := 1 / 2) (by norm_num) 4 (c' := 1 / 4) (by norm_num)
  obtain ⟨g2, g2p, -, H2⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 1
    (a := 15 / 64) (by norm_num) C one_pos
  obtain ⟨g3, g3p, -, H3⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 1 ha 1
    (c' := (1 + (J0 : ℝ))⁻¹) (by positivity)
  obtain ⟨g4, g4p, -, H4⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ 1
    (a := 1 / 4) (by norm_num) 1 one_pos
  refine ⟨min (min g1 g2) (min g3 g4), ⟨lt_min (lt_min g1p g2p) (lt_min g3p g4p),
    (min_le_left _ _).trans ((min_le_left _ _).trans g1l)⟩, fun γ hγ hγ0 h hh ↦ ?_⟩
  have h12 := hγ0.trans (min_le_left _ _)
  have h34 := hγ0.trans (min_le_right _ _)
  have e1 := H1 γ hγ (h12.trans (min_le_left _ _)) h hh
  have e2 := (H2 γ hγ (h12.trans (min_le_right _ _)) h hh).2
  have e3 := (H3 γ hγ (h34.trans (min_le_left _ _)) h hh).2
  have e4 := (H4 γ hγ (h34.trans (min_le_right _ _)) h hh).2
  rw [Real.rpow_one] at e3 e4
  refine ⟨e1.1, ?_, e2, e3, e4⟩
  have h4 := e1.2
  rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4

/-- The norms of the remainder of the coarse slope are bounded (`11:69-71`): with `g` the
difference of the scales of the child and of the grandchild. -/
theorem so_norm_arith {κ cH C γ p g : ℝ} {J J0 h : ℕ} (hγ : 0 < γ)
    (hp : 0 ≤ p) (hpγ : p ≤ γ ^ (-(1 / 2) : ℝ)) (hC : 0 ≤ C) (hcH : 0 ≤ cH)
    (h3 : (3 : ℝ) ^ (-(h : ℝ)) ≤ γ ^ κ) (hh : 1 ≤ (h : ℝ))
    (hg : (J : ℝ) * h ≤ g) (hg' : g ≤ J0 * h)
    (e2 : γ ^ (15 / 64 : ℝ) * (h : ℝ) ^ C ≤ 1)
    (e3 : γ ^ ((J : ℝ) * κ * cH - 1 / 4) * (h : ℝ) ≤ (1 + (J0 : ℝ))⁻¹)
    (e4 : γ ^ (1 / 4 : ℝ) * (h : ℝ) ≤ 1) :
    C * Real.sqrt (p * γ) * (h : ℝ) ^ C * γ ^ (-(1 / 64) : ℝ) ≤ C ∧
      (Real.sqrt γ)⁻¹ * (C * Real.sqrt (p * γ) *
        ((1 + g) * (3 : ℝ) ^ (-(cH * g)) + h * Real.sqrt γ) + C * p * γ) ≤ 3 * C := by
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have hsqrt : Real.sqrt γ = γ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow γ
  have hg0 : 0 ≤ g := (mul_nonneg (Nat.cast_nonneg J) (Nat.cast_nonneg h)).trans hg
  have hsp : Real.sqrt p ≤ γ ^ (-(1 / 4) : ℝ) := by
    refine (Real.sqrt_le_sqrt hpγ).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]
    norm_num
  have hpsγ : p * Real.sqrt γ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hpγ hsγ.le).trans_eq ?_
    rw [hsqrt, ← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero]
  refine ⟨?_, ?_⟩
  · have h1 : Real.sqrt (p * γ) ≤ γ ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_mul hp]
      refine (mul_le_mul_of_nonneg_right hsp hsγ.le).trans_eq ?_
      rw [hsqrt, ← Real.rpow_add hγ]
      norm_num
    have h2 : γ ^ (1 / 4 : ℝ) * γ ^ (-(1 / 64) : ℝ) = γ ^ (15 / 64 : ℝ) := by
      rw [← Real.rpow_add hγ]
      norm_num
    have h3' : Real.sqrt (p * γ) * (h : ℝ) ^ C * γ ^ (-(1 / 64) : ℝ) ≤ 1 := by
      refine le_trans ?_ e2
      rw [← h2, mul_right_comm (γ ^ (1 / 4 : ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
        (by positivity)
    calc C * Real.sqrt (p * γ) * (h : ℝ) ^ C * γ ^ (-(1 / 64) : ℝ)
        = C * (Real.sqrt (p * γ) * (h : ℝ) ^ C * γ ^ (-(1 / 64) : ℝ)) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left h3' hC
      _ = C := mul_one C
  · have hdecay : (3 : ℝ) ^ (-(cH * g)) ≤ γ ^ ((J : ℝ) * κ * cH) := by
      have h1 : (3 : ℝ) ^ (-(cH * g)) ≤ ((3 : ℝ) ^ (-(h : ℝ))) ^ ((J : ℝ) * cH) := by
        rw [← Real.rpow_mul zero_le_three]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith only [mul_le_mul_of_nonneg_left hg hcH]
      refine h1.trans ((Real.rpow_le_rpow (by positivity) h3
        (mul_nonneg (Nat.cast_nonneg J) hcH)).trans_eq ?_)
      rw [← Real.rpow_mul hγ.le]
      ring_nf
    have hA : Real.sqrt p * ((1 + g) * (3 : ℝ) ^ (-(cH * g))) ≤ 1 := by
      have h1 : 1 + g ≤ (1 + (J0 : ℝ)) * h := by nlinarith only [hg', hh]
      have h2 : γ ^ (-(1 / 4) : ℝ) * γ ^ ((J : ℝ) * κ * cH) =
          γ ^ ((J : ℝ) * κ * cH - 1 / 4) := by
        rw [← Real.rpow_add hγ]
        ring_nf
      calc Real.sqrt p * ((1 + g) * (3 : ℝ) ^ (-(cH * g)))
          ≤ γ ^ (-(1 / 4) : ℝ) * (((1 + (J0 : ℝ)) * h) * γ ^ ((J : ℝ) * κ * cH)) := by
            gcongr
        _ = (1 + (J0 : ℝ)) * (γ ^ ((J : ℝ) * κ * cH - 1 / 4) * h) := by
            rw [← h2]
            ring
        _ ≤ (1 + (J0 : ℝ)) * (1 + (J0 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hB : Real.sqrt p * (h * Real.sqrt γ) ≤ 1 := by
      refine le_trans ?_ e4
      have h1 : γ ^ (-(1 / 4) : ℝ) * γ ^ (1 / 2 : ℝ) = γ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hγ]
        norm_num
      calc Real.sqrt p * (h * Real.sqrt γ)
          ≤ γ ^ (-(1 / 4) : ℝ) * (h * Real.sqrt γ) :=
            mul_le_mul_of_nonneg_right hsp (by positivity)
        _ = γ ^ (1 / 4 : ℝ) * h := by
            rw [← h1, hsqrt]
            ring
    have heq : (Real.sqrt γ)⁻¹ * (C * Real.sqrt (p * γ) *
          ((1 + g) * (3 : ℝ) ^ (-(cH * g)) + h * Real.sqrt γ) + C * p * γ) =
        C * (Real.sqrt p * ((1 + g) * (3 : ℝ) ^ (-(cH * g))) +
          Real.sqrt p * (h * Real.sqrt γ) + p * Real.sqrt γ) := by
      have hγγ : γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ.le).symm
      rw [Real.sqrt_mul hp]
      conv_lhs => enter [2, 2]; rw [hγγ]
      field_simp
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hA hB) hpsγ) hC).trans_eq (by ring)

/-! ### Other inputs -/

theorem so_zero_mem_cellIndex (n k : ℤ) : (0 : Fin d → ℤ) ∈ cellIndex d n k := by
  refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_zero]
  constructor <;> linarith only [h3]

/-- A bound of `|A ξ|` by `R |ξ|` in `[0, ∞]` bounds the operator norm. -/
theorem so_ofReal_opNorm_le {A : Mat d} {R : ℝ≥0∞}
    (h : ∀ ξ : Vec d, ENNReal.ofReal (vecNorm (matVecMul A ξ)) ≤
      ENNReal.ofReal (vecNorm ξ) * R) :
    ENNReal.ofReal (matrixOperatorNorm A) ≤ R := by
  rcases eq_or_ne R ⊤ with rfl | hR
  · exact le_top
  refine ENNReal.ofReal_le_of_le_toReal ?_
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x ↦ ?_
  have h' := h x.ofLp
  rw [← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_mul (vecNorm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (vecNorm_nonneg _) ENNReal.toReal_nonneg),
    mul_comm] at h'
  simpa [vecNorm, matVecMul, Matrix.toEuclideanCLM_toLp, Matrix.mulVec] using! h'

theorem so_cell_congr [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l l' : ℤ} (h : l = l')
    (hl : n + 2 ≤ l) (hl' : n + 2 ≤ l') (z : Fin d → ℤ) (e' : Vec d) (p : ℝ)
    (ω : ℤ → ShellField d) :
    windowCellMatrixMoment hν hl z e' p ω = windowCellMatrixMoment hν hl' z e' p ω := by
  subst h
  rfl

/-- The weighted moment of order `8p` of a variable admissible at a root, from the weighted
moment bound of Theorem `t.wt.moments` (`11:87`). -/
theorem so_admissible_moments [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p C : ℝ} {D a : ℕ}
    {Y R : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞} {I : ℝ≥0∞}
    (hY : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) (hp : 1 ≤ p)
    (hW : ∀ (ι : Type) [Countable ι] (Y' : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y'),
      (∀ α, (E.index α).Admissible D a) →
      ∫⁻ ω, Y' ω ^ p * R ω ∂completedLaw M ≤
        (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
          (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p * I) :
    ∫⁻ ω, R ω * Y ω ^ (8 * p) ∂completedLaw M ≤
      (ENNReal.ofReal C * B (ENNReal.ofReal (8 * (16 * ((D : ℝ) + 3) * p))) ^ 8) ^ p * I := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h1 : (1 : ℝ) ≤ 16 * ((D : ℝ) + 3) * p :=
    one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α := ℝ) D]) hp
  obtain ⟨ι, hι, E, hE, hn⟩ := so_eighth_power hY (ENNReal.one_le_ofReal.2 h1)
    ENNReal.ofReal_ne_top
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at hn
  have hpow : (fun ω ↦ R ω * Y ω ^ (8 * p)) = fun ω ↦ (Y ω ^ 8) ^ p * R ω :=
    funext fun ω ↦ by
      rw [mul_comm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
  rw [hpow]
  exact (hW ι _ E hE).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hn) hp0) le_rfl)

end AnomalousScaling.SecondOrder
