module

public import AnomalousScaling.Ext.Increment.Recurrence.ObservedVectors
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.LocalStability.Collar.Insert
import AnomalousScaling.Ext.LocalStab.Main
import AnomalousScaling.FirstOrder.Decoupling.Indep
import AnomalousScaling.FirstOrder.Decoupling.Main
import AnomalousScaling.FirstOrder.Decoupling.Pair
import AnomalousScaling.FirstOrder.OneShell5.Main
import AnomalousScaling.Proof.Recurrence.Cells

/-!
# Decoupling of the coarse slope from observed vectors

AZ, Lemma 14.11 (`sections/14-increments.tex:101-108`): by the one-shell estimate (Lemma 14.9) and
the local stability (Lemma 14.10) for a class of weights of mean one with the moment bounds at the
root and at the children, the coarse slope of a pair decouples from the tests with such a weight,
and the average over the pairs and cells from the tests with the weights of observed families.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm matrixOperatorNorm vecNorm_nonneg matrixOperatorNorm_nonneg)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

/-- **AZ Lemma 14.11 for one pair**: a test map `Φ` of the lagged factor, of weight `s + ζ` with
`ζ / s` in a class `𝒲 t` of a family with the moment bounds at the root and at the children at the
choice `P`, decouples from the coarse slope up to `C p γ s`. Only `C` and `γ₀` depend on `t`. -/
theorem exists_pair_decoupling_of_weight (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
      LocalStability.ChildMomentsAt 𝒲 cstar P →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) res (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) {s : ℝ}, 0 < s →
    ∀ {ζ : (ℤ → ShellField d) → ℝ}, (∀ ω, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] ζ →
      ∫⁻ ω, ENNReal.ofReal (ζ ω) ∂M.P.toMeasure = ENNReal.ofReal s →
      (fun ω ↦ (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (ζ ω)) ∈ 𝒲 t M p n res (b - 1 - j) i.1.2 →
    ∀ Φ : (ℤ → ShellField d) → Mat d → Mat d,
      (∀ A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ ω A) →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ ω A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) *
          (s + ζ ω) ∧
        matrixOperatorNorm (Φ ω A - Φ ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') * (s + ζ ω)) →
      let F := fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)
      Integrable F M.P.toMeasure ∧ |∫ ω, F ω ∂M.P.toMeasure| ≤ C * p * γ * s := by
  obtain ⟨J₂, H₂⟩ := LocalStability.local_stability_of_weight d hd cstar hcstar κ hκ
  obtain ⟨J₃, H₃⟩ := FirstOrder.exists_dec_block_inputs d hd cstar hcstar κ hκ
  refine ⟨max 1 (max J₂ J₃), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  filter_upwards [
    FirstOrder.one_shell_changes_b_of_weight d hd cstar hcstar κ hκ J j J₀ hJ.1 hj hJ₀,
    H₂ J j J₀ hJ.2.1 hj hJ₀] with P H₁ H₂ Λ 𝒲 hroot hchild
  obtain ⟨c₁, hc₁, hc₁1, H₁⟩ := H₁ Λ 𝒲 hroot
  obtain ⟨c₂, hc₂, -, H₂⟩ := H₂ Λ 𝒲 hchild
  obtain ⟨c₃, A₁, C₃, hc₃, -, hA₁, hC₃, H₃⟩ := H₃ J j J₀ hJ.2.2 hj hJ₀
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), (min_le_left _ _).trans hc₁1, fun t ↦ ?_⟩
  obtain ⟨K₁, hK₁, H₁⟩ := H₁ t
  obtain ⟨K₂, hK₂, H₂⟩ := H₂ t
  have hK₁0 : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hK₂0 : 0 ≤ K₂ := zero_le_one.trans hK₂
  refine ⟨max 1 ((d : ℝ) ^ 2 * (A₁ * C₃ * K₁ + 3 * A₁ * K₂)), le_max_left _ _,
    fun c hc hcle ↦ ?_⟩
  simp only [le_min_iff] at hcle
  obtain ⟨γ₁, hγ₁, hγ₁256, H₁⟩ := H₁ c hc hcle.1
  obtain ⟨γ₂, hγ₂, -, H₂⟩ := H₂ c hc hcle.2.1
  obtain ⟨γ₃, hγ₃, -, H₃⟩ := H₃ c hc hcle.2.2
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), (min_le_left _ _).trans hγ₁256, ?_⟩
  intro γ p hγp M hM hR n res b hb m L L' hm hL hL' hs i s hs0 ζ hζ0 hζm hζ hw Φ hΦm hΦb F
  obtain ⟨hγ0, hγle, hp, hpc⟩ := hγp
  dsimp only at hγ0 hγle hp hpc
  simp only [le_min_iff] at hγle
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hS0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs0).ne'
  have hwm : Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))]
      fun ω ↦ (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (ζ ω) := hζm.ennreal_ofReal.const_mul _
  have hw1 : ∫⁻ ω, (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (ζ ω) ∂M.P.toMeasure = 1 := by
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hS0), hζ,
      ENNReal.inv_mul_cancel hS0 ENNReal.ofReal_ne_top]
  -- `(s + ζ) X = s (1 + w) X`
  have hscale (X : (ℤ → ShellField d) → ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K)
      (h : ∫⁻ ω, (1 + (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (ζ ω)) * X ω
        ∂M.P.toMeasure.completion ≤ ENNReal.ofReal K) :
      ∫⁻ ω, ENNReal.ofReal (s + ζ ω) * X ω ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (K * s) := by
    have hpt (ω) : ENNReal.ofReal (s + ζ ω) * X ω =
        ENNReal.ofReal s * ((1 + (ENNReal.ofReal s)⁻¹ * ENNReal.ofReal (ζ ω)) * X ω) := by
      rw [← mul_assoc, mul_add, mul_one, ← mul_assoc,
        ENNReal.mul_inv_cancel hS0 ENNReal.ofReal_ne_top, one_mul,
        ENNReal.ofReal_add hs0.le (hζ0 ω)]
    refine (lintegral_congr hpt).trans_le ?_
    refine (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le
      ((mul_le_mul_right h _).trans_eq ?_)
    rw [mul_comm, ← ENNReal.ofReal_mul hK]
  have hone := H₁ γ p ⟨hγ0, hγle.1, hp1, hpc⟩ M hM hR n res b hb m L L' hm hL hL' hs i _ hw hwm hw1
  obtain ⟨hSig, X, hXm, hXi, -, hstab⟩ :=
    H₂ γ p ⟨hγ0, hγle.2.1, hp1, hpc⟩ M hM hR n res b hb m L L' hm hL hL' hs i
  obtain ⟨hL'm, hblk⟩ :=
    H₃ γ p ⟨hγ0, hγle.2.2, hp, hpc⟩ M hM hR n res b hb m L L' hm hL hL' hs
  obtain ⟨hPm, hk⟩ := hblk i
  obtain ⟨K', H⟩ := FirstOrder.dec_pair_of_weight hγ0 M hM hp hs hL'm i hs0 hζ0 hζm hζ hA₁
    (zero_le_one.trans hC₃) hK₁0 hK₂0 hPm (fun k h ↦ (hk k h).1) (fun k h ↦ (hk k h).2.1)
    (fun k h ↦ (hk k h).2.2) hSig (hscale _ (mul_nonneg hK₁0 hγ0.le) hone) hXm hXi
    (hscale _ (mul_nonneg (mul_nonneg hK₂0 (zero_le_one.trans hp1)) hγ0.le) (hstab _ hw hwm hw1))
  obtain ⟨hint, hbd, -⟩ := H hΦm hΦb
  refine ⟨hint, hbd.trans ?_⟩
  have hp0 := zero_le_one.trans hp1
  gcongr
  exact le_max_right _ _

/-- **AZ, Lemma 14.11** (Theorem 3.18 for observed vectors). Let `𝒲 t` be a family of classes of
weights with the moment bounds at the root and at the children at the choice `P` of the parameters
of Section 8, `0 < s < ∞`, and for every pair `i = (z, z')` let `(η_{i,y})_y` be a family observed
at `(I, z', L')` with mean `s`, for the class `𝒲 t`. Then the coarse slope decouples from the test
maps `Φ` of the lagged factor with the weights `s + |η_{i,y}|^p`, up to `C p γ s`. The number `s`
stands for `𝒟(L')`.

The index `t` has the role of `C₁`. As in the source, only `C` and `γ₀` depend on it; `J₁` and `c₀`
do not. The choice `P` is any one of the filter `choices` with the span `N_* = j + 3J + 3` of the
source, so one choice serves for this lemma and the other ones of Section 14
(`exists_common_choice`). Differences from the source: the hypothesis `𝓗₂(b - 1)` is not needed, and
the vectors need not be bounded. -/
theorem exists_decoupling_of_observed (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
      LocalStability.ChildMomentsAt 𝒲 cstar P →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) res (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {s : ℝ≥0∞}, 0 < s → s < ⊤ →
    ∀ η : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d,
      (∀ i, IsObservedFamily (𝒲 t) M p n res (b - 1 - j) s (η i)) →
    ∀ Φ : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Mat d → Mat d,
      (∀ i y A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ i y ω A) →
      (∀ i y, ∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        matrixOperatorNorm (Φ i y ω A) ≤
          Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * (s.toReal + vecNorm (η i y ω) ^ p) ∧
        matrixOperatorNorm (Φ i y ω A - Φ i y ω A') ≤ p * Real.exp ((p - 2) *
          (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
            matrixOperatorNorm (A - A') * (s.toReal + vecNorm (η i y ω) ^ p)) →
      let F := fun ω ↦ pairCellAvg fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)
      Integrable F M.P.toMeasure ∧ |∫ ω, F ω ∂M.P.toMeasure| ≤ C * p * γ * s.toReal := by
  classical
  refine (exists_pair_decoupling_of_weight d hd cstar hcstar κ hκ).imp
    fun J₁ H J j J₀ hJ hj hJ₀ ↦ (H J j J₀ hJ hj hJ₀).mono fun P H Λ 𝒲 hroot hchild ↦
      (H Λ 𝒲 hroot hchild).imp fun c₀ ⟨hc₀, hc₀1, H⟩ ↦ ⟨hc₀, hc₀1, fun t ↦ (H t).imp ?_⟩
  rintro C ⟨hC, H⟩
  refine ⟨hC, fun c hc hcc ↦ (H c hc hcc).imp fun γ₀ ⟨hγ₀, hγ₀1, H⟩ ↦ ⟨hγ₀, hγ₀1, ?_⟩⟩
  intro γ p hp M hM hR n res b hb m L L' hm hL hL' hs s hs0 hstop η hη Φ hΦm hΦb F
  have hp0 : 0 ≤ p := zero_le_two.trans hp.2.2.1
  have hsr : 0 < s.toReal := ENNReal.toReal_pos hs0.ne' hstop.ne
  have hsof : ENNReal.ofReal s.toReal = s := ENNReal.ofReal_toReal hstop.ne
  let (i : pairIndex d n L' L m) : Fintype (pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
  -- the bound for one pair, with the average of the tests of its cells
  let Ψ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (A : Mat d) : Mat d :=
    (Fintype.card (pairCells d n L' i.1) : ℝ)⁻¹ • ∑ y, Φ i y ω A
  have key (i) := by
    refine H γ p hp M hM hR n res b hb m L L' hm hL hL' hs i hsr
      (ζ := fun ω ↦ cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (η i y ω) ^ p)
      (fun ω ↦ div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
        (Nat.cast_nonneg _))
      ((hη i).measurable_cellAvg hp0) ((hη i).mean.trans hsof.symm)
      (by rw [hsof]; exact (hη i).mem) (Ψ i) (fun A ↦ ?_) ?_
    · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (cube (latticePt n i.1.2) L')
      refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun a' ↦ ?_
      simp only [Ψ, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (Finset.measurable_sum _ fun y _ ↦
        (measurable_pi_apply a').comp ((measurable_pi_apply a).comp (hΦm i y A))).const_mul _
    · filter_upwards [ae_all_iff.2 (hΦb i)] with ω hω A A'
      rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
      refine ⟨FirstOrder.dec_avg_le (Real.exp_nonneg _) hsr.le _ _ fun y ↦ (hω y A A').1, ?_⟩
      simp only [Ψ, ← smul_sub, ← Finset.sum_sub_distrib]
      exact FirstOrder.dec_avg_le (mul_nonneg (mul_nonneg hp0 (Real.exp_nonneg _))
        (matrixOperatorNorm_nonneg _)) hsr.le _ _ fun y ↦ (hω y A A').2
  -- the average over the pairs
  have := @Fintype.ofFinite _ (Proof.finite_pairIndex d n L' L m)
  have hF : F = fun ω ↦ (∑ i, matInner (Ψ i ω (laggedFactor M hs i ω))
      (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) /
        Nat.card (pairIndex d n L' L m) := by
    funext ω
    simp only [F, Proof.pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype]
    refine congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [FirstOrder.dec_matInner_smul_sum, cellAvg, finsum_eq_sum_of_fintype,
      Nat.card_eq_fintype_card, div_eq_inv_mul]
  rw [hF]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ (key i).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun i _ ↦ (key i).1, abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
    (zero_le_one.trans hC) hp0) hp.1.le) hsr.le) ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ (key i).2).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

end AnomalousScaling
