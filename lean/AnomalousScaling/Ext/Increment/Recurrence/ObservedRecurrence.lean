module

public import AnomalousScaling.Ext.Increment.Recurrence.ObservedVectors
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.LocalStability.Collar.Insert
public import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Ext.Increment.Recurrence.Decoupling
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Proof.Recurrence.Family
import AnomalousScaling.Proof.Recurrence.FamilyRange
import AnomalousScaling.Proof.Recurrence.LinearBlock
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Root.Near.Radius

/-!
# The recurrence for observed vectors

AZ, Lemma 14.12 (`sections/14-increments.tex:110-116`): the inequality of Proposition 4.1 for
vectors with the two identities of a residue block, the estimates of Theorem 3.14 and observed
vectors in the grandchildren. The increment vectors (Proposition 14.18) are an instance.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm matrixOperatorNorm vecNorm_nonneg)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

/-- Nonnegative variables over the cells of the pairs, whose average has a finite mean `S`, are
integrable, and the average of their means is `S`. -/
private theorem pairCellAvg_moments {d : ℕ} {n L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ}
    (hf : ∀ i y, AEMeasurable (fun ω ↦ f ω i y) μ) (hn : ∀ ω i y, 0 ≤ f ω i y) {S : ℝ≥0∞}
    (h : ∫⁻ ω, ENNReal.ofReal (pairCellAvg (f ω)) ∂μ = S) (hS : S < ⊤) :
    (∀ i y, Integrable (fun ω ↦ f ω i y) μ) ∧
      pairCellAvg (fun i y ↦ ∫ ω, f ω i y ∂μ) = S.toReal := by
  let : Fintype (pairIndex d n L' L m) := @Fintype.ofFinite _ (Proof.finite_pairIndex d n L' L m)
  have hc (i) : Finite (pairCells d n L' i) := Proof.finite_pairCells i
  have hc0 (ω i) : 0 ≤ cellAvg _ (f ω i) := div_nonneg (finsum_nonneg (hn ω i)) (Nat.cast_nonneg _)
  have hle (ω i) : cellAvg _ (f ω i) ≤ Nat.card (pairIndex d n L' L m) * pairCellAvg (f ω) := by
    have : Nonempty (pairIndex d n L' L m) := ⟨i⟩
    rw [Proof.pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
    exact Finset.single_le_sum (fun i _ ↦ hc0 ω i) (Finset.mem_univ i)
  have hI (i y) : Integrable (fun ω ↦ f ω i y) μ := by
    refine Proof.recurrence_integrable_of_cellAvg (hf i) (fun ω ↦ hn ω i) ?_ y
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle ω i)).trans_lt ?_
    simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS
  refine ⟨hI, ?_⟩
  have h0 (ω) : 0 ≤ pairCellAvg (f ω) := by
    rw [Proof.pairCellAvg_eq_pairAvg]
    exact div_nonneg (finsum_nonneg (hc0 ω)) (Nat.cast_nonneg _)
  rw [← Proof.recurrence_integral_pairCellAvg_sections hI, ← h, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ h0) (Proof.recurrence_integrable_pairCellAvg hI).aestronglyMeasurable]

/-- **AZ, Lemma 14.12** (Proposition 4.1 for other vectors). At a step `b ≥
J₀` of a residue let `D'`, `D₁`, `D₂` be the numbers `𝒟(L')`, `𝒟(L)`, `𝒟(m)`, with `0 < D' ≤ 2
D₁`, and let `f`, `c`, `x`, `v`, `w` be the vectors `𝐡`, `η̃`, `η̃'`, `𝐫̃^v`, `𝐫̃^w` with `𝐡 = (I
+ T_z)ᵗ η̃ + Σ_iᵗ η̃' + 𝐫̃^w` and `(I + T_z)ᵗ η̃ = P_iᵗ η̃' + 𝐫̃^v`. Suppose that `η̃` is
`𝓕_{≤L}`-measurable, that the means of `|𝐡|^p` and `|η̃|^p` are `𝒟(m)` and `𝒟(L)`, that the
vectors `η̃'` of every pair are observed at `(I, z', L')` for a class `𝒲 t` of a family with the
moment bounds at the root and at the children at the choice `P` of the parameters of Section 8, that
the matrix `E ⨍_y |η̃'_y|^{p-2} η̃'_y ⊗ η̃'_y`
does not depend on the pair (it is tested against every matrix `T`), and that the bounds of Theorem
3.14(a), (b) hold with the constant `C₁`. Then the inequality of Proposition 4.1 holds for `𝒟`.

The index `t` of the family of classes has, with `C₁`, the role of the number `C₁` of the source. As
there, only `C` and `γ₀` depend on `t` and `C₁`; `J₁` and `c₀` do not.

The choice `P` is any one of the filter `choices` with the span `N_* = j + 3J + 3` of the source, so
one choice serves for this lemma and the other ones of Section 14 (`exists_common_choice`).
Differences from the source: the hypothesis `𝓗₂(b - 1)` is not needed, and the vectors need not be
bounded. -/
theorem recurrence_of_observed (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
      LocalStability.ChildMomentsAt 𝒲 cstar P →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ (t : Λ) (C₁ : ℝ), 1 ≤ C₁ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) res b →
      L = residueScale n (blockLength κ M.gamma) res (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) res (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {D' D₁ D₂ : ℝ≥0∞}, 0 < D' → D' ≤ 2 * D₁ → D₁ < ⊤ →
    ∀ (f c x v w : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d),
      (∀ i y ω, f i y ω = matVecMul (matTranspose (1 + blockFresh M hs i ω)) (c i y ω) +
        matVecMul (matTranspose (coarseSlope M hs i ω)) (x i y ω) + w i y ω) →
      (∀ i y ω, matVecMul (matTranspose (1 + blockFresh M hs i ω)) (c i y ω) =
        matVecMul (matTranspose (laggedFactor M hs i ω)) (x i y ω) + v i y ω) →
      (∀ i y, AEMeasurable (f i y) M.P.toMeasure) →
      (∀ i y, Measurable[sigmaLE M L Set.univ] (c i y)) →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (f i y ω) ^ p) ∂M.P.toMeasure = D₂ →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (c i y ω) ^ p) ∂M.P.toMeasure = D₁ →
      (∀ i, IsObservedFamily (𝒲 t) M p n res (b - 1 - j) D' (x i)) →
      (∀ i i' (T : Mat d),
        cellAvg _ (fun y ↦ ∫ ω, matInner (Proof.recurrenceTest p (x i y ω) 1) T ∂M.P.toMeasure) =
          cellAvg _ fun y ↦ ∫ ω, matInner (Proof.recurrenceTest p (x i' y ω) 1) T
            ∂M.P.toMeasure) →
      (∀ q : ℝ, 2 ≤ q → q ≤ p →
        (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            vecNorm (x i y ω) ^ (p - q) *
              (vecNorm (v i y ω) + matrixOperatorNorm (coarseSlope M hs i ω) *
                vecNorm (x i y ω)) ^ q) ∂M.P.toMeasure) ≤
          ENNReal.ofReal ((C₁ * Real.sqrt (q * γ)) ^ q) * D') →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (w i y ω) ^ p) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((C₁ * p * γ) ^ p) * D' →
      D₂ < ⊤ ∧ |D₂.toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) * D₁.toReal -
          p * meanSlope M hs * D'.toReal| ≤ C * p ^ 2 * γ * D₁.toReal := by
  obtain ⟨Jf, HF⟩ := fresh_field d hd cstar hcstar κ hκ
  obtain ⟨Ji, HI⟩ := block_independence d hd cstar hcstar κ hκ
  obtain ⟨Jm, HM⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jd, HD⟩ := exists_decoupling_of_observed d hd cstar hcstar κ hκ
  refine ⟨max Jf (max Ji (max Jm Jd)), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJf, hJi, hJm, hJd⟩ := hJ
  obtain ⟨Cf, cf, hCf, hcf, hcf1, HF⟩ := HF J j J₀ hJf hj hJ₀
  obtain ⟨HI, cb, γb, A, B, hcb, _, hγb, _, hA, hB, HB⟩ := HI J j J₀ hJi hj hJ₀
  obtain ⟨Cm, γm, hγm, HM⟩ := HM J j J₀ hJm hj hJ₀
  obtain ⟨cr, hcr, hcr1, HF⟩ := Proof.recurrence_factors_in_range hcstar hκ.1 hJ₀ hCf hcf hcf1 HF HI
    hcb hγb HB hγm HM
  filter_upwards [HD J j J₀ hJd hj hJ₀] with P HD Λ 𝒲 hroot hchild
  obtain ⟨cd, hcd, -, HD⟩ := HD Λ 𝒲 hroot hchild
  refine ⟨min cr cd, lt_min hcr hcd, (min_le_left _ _).trans hcr1, fun t C₁ hC₁ ↦ ?_⟩
  obtain ⟨Cd, hCd, HD⟩ := HD t
  obtain ⟨C, hC, HR⟩ := Proof.recurrence_of_family d j hC₁ hA (zero_le_one.trans hB)
    (zero_le_one.trans hCf) (zero_le_one.trans hCd) (zero_le_one.trans (le_max_left 1 Cm))
  refine ⟨C, hC, fun c hc hcc ↦ ?_⟩
  obtain ⟨gr, hgr, hgrmax, HF⟩ := HF c hc (hcc.trans (min_le_left _ _))
  obtain ⟨gd, hgd, -, HD⟩ := HD c hc (hcc.trans (min_le_right _ _))
  refine ⟨min gr gd, lt_min hgr hgd, (min_le_left _ _).trans hgrmax, ?_⟩
  intro γ p hp M hM hrot n res b hb m L L' hm hL hL' hs D' D₁ D₂ hD0 hD₁ hD₁top f c x v w hf hc hfm
    hcm hfD hcD hx hstat hMix hW
  have hp2 : 2 ≤ p := hp.2.2.1
  have hp0 : 0 ≤ p := zero_le_two.trans hp2
  have hD'top : D' < ⊤ := hD₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hD₁top)
  have hpow {l : ℤ} {U : Set (Vec d)} {g : (ℤ → ShellField d) → Vec d}
      (hg : Measurable[sigmaLE M l U] g) : AEMeasurable (fun ω ↦ vecNorm (g ω) ^ p) M.P.toMeasure :=
    (Root.rootNear_continuous_vecNorm.measurable.comp_aemeasurable (NullMeasurable.aemeasurable
      (hg.mono (Root.sigmaLE_le_completedSigma M _ _) le_rfl))).pow_const p
  have hcI := pairCellAvg_moments (fun i y ↦ hpow (hcm i y))
    (fun ω i y ↦ Real.rpow_nonneg (vecNorm_nonneg _) p) hcD hD₁top
  have hcells (i : pairIndex d n L' L m) : Finite (pairCells d n L' i.1) :=
    Proof.finite_pairCells i.1
  have hxI (i : pairIndex d n L' L m) := Proof.recurrence_integrable_of_cellAvg
    (fun y ↦ hpow ((hx i).measurable y)) (fun ω y ↦ Real.rpow_nonneg (vecNorm_nonneg _) p)
    ((hx i).mean.trans_lt hD'top)
  have hDec := HD γ p ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩ M hM hrot n res b hb m L L' hm
    hL hL' hs hD0 hD'top x hx (fun i y ω A ↦ Proof.recurrenceTest p (x i y ω) A)
    (fun i y A ↦ ((Proof.continuous_recurrenceTest hp2).comp
      (continuous_id.prodMk (continuous_const (y := A)))).measurable.comp ((hx i).measurable y))
    (fun i y ↦ ae_of_all _ fun ω A A' ↦
      Proof.recurrence_linear_test_bounds hp2 (x i y ω) ENNReal.toReal_nonneg A A')
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, HF⟩ := HF γ p ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp.2.2⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ :=
    HF M hM hrot n res b hb m L L' hm hL hL' hs
  refine HR M hp.1 hp2 h1 h2 h3 (Nat.cast_nonneg _) h4 h5 hs k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11
    x c f v w hc hf (fun i y ↦ (hx i).measurable y) hcm hfm hD'top ?_ hxI (fun i ↦ ?_) hstat
    hcI.1 hcI.2 hfD.symm hMix hW hDec.1 hDec.2
  · simpa using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hD₁top.ne) hD₁
  · rw [← Proof.recurrence_integral_cellAvg (hxI i), ← (hx i).mean,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ ?_)
        (Proof.recurrence_integrable_cellAvg (hxI i)).aestronglyMeasurable]
    exact div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) p)
      (Nat.cast_nonneg _)

end AnomalousScaling
