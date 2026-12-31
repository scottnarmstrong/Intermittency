module

public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
import AnomalousScaling.SecondOrder.Slopes.Lemma
import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# The moments of the coarse slope in a block

(e.so.sigma), `sections/11-second-order.tex:95-111`: for a block `(L', L, m)` of the scales
`(m_{b-1-j}, m_{b-1}, m_b)` and `q ∈ [1, p]`,
`E ⨍_{i,y} e^{2p|𝐏_i - I|} |η'_y|^p |Σ_i|^q ≤ (C √(qγ))^q 𝒮_p(L')`.

`so_sigma_of_order` has the premise of `so_slopes_of_order` at the order `a ≥ 1`; `so_sigma_of_if` is
the case `a = 2`, for `q ∈ [2, p]`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted AnomalousScaling.FirstOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

/-- The bound for one pair (`11:99-110`): conditional Cauchy–Schwarz for an independent factor
`E`, then Hölder's inequality with the exponents `2p/q`, `2p/(2p-q)`. -/
private theorem so_weighted_pair {Ω : Type*} {G mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] (hG : G ≤ mΩ) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ 2 * p)
    {Q E S Z : Ω → ℝ≥0∞} (hQ : Measurable[G] Q) (hE : Measurable E)
    (hEi : Indep G (MeasurableSpace.comap E inferInstance) μ) (hS : Measurable S)
    (hZ : Measurable[G] Z) {A a c N : ℝ≥0∞} (hA : eLpNorm E (ENNReal.ofReal 2) μ ≤ A)
    (hc : ∀ᵐ ω ∂μ, @foCondNorm Ω mΩ G μ (2 * q) S ω ≤ a * Z ω)
    (hw : ∫⁻ ω, Z ω ^ (2 * p) * Q ω ∂μ ≤ c ^ (2 * p) * N) (hN : ∫⁻ ω, Q ω ∂μ = N) :
    ∫⁻ ω, Q ω * (E ω * S ω ^ q) ∂μ ≤ A * a ^ q * (c ^ q * N) := by
  have hp : 0 < 2 * p := hq.trans_le hqp
  have hX : AEMeasurable (fun ω ↦ E ω * S ω ^ q) μ := (hE.mul (hS.pow_const q)).aemeasurable
  have hQm : Measurable Q := hQ.mono hG le_rfl
  have hZm : Measurable Z := hZ.mono hG le_rfl
  have hcond : ∀ᵐ ω ∂μ, μ⁻[fun x ↦ E x * S x ^ q | G] ω ≤ A * (a ^ q * Z ω ^ q) := by
    filter_upwards [so_condNorm_mul_le (μ := μ) hG hE.aemeasurable
        (hS.pow_const q).aemeasurable one_pos,
      so_condNorm_indep (μ := μ) hG hE hEi two_pos, hc] with ω h1 h2 h3
    have e1 : @foCondNorm Ω mΩ G μ 1 (fun x ↦ E x * S x ^ q) ω =
        μ⁻[fun x ↦ E x * S x ^ q | G] ω := by
      simp only [foCondNorm, ENNReal.rpow_one, div_one]
    have e2 : @foCondNorm Ω mΩ G μ 2 (fun x ↦ S x ^ q) ω =
        @foCondNorm Ω mΩ G μ (2 * q) S ω ^ q := by
      have hf : (fun x ↦ (S x ^ q) ^ (2 : ℝ)) = fun x ↦ S x ^ (2 * q) := funext fun x ↦ by
        rw [← ENNReal.rpow_mul, mul_comm]
      have he : 1 / (2 * q) * q = 1 / 2 := by field_simp
      rw [foCondNorm, foCondNorm, hf, ← ENNReal.rpow_mul, he]
    rw [e1, mul_one, h2, e2] at h1
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    exact h1.trans (mul_le_mul' hA (ENNReal.rpow_le_rpow h3 hq.le))
  have hholder : ∫⁻ ω, Q ω * Z ω ^ q ∂μ ≤ c ^ q * N := by
    set t := q / (2 * p) with ht
    have ht0 : 0 ≤ t := div_nonneg hq.le hp.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ((div_le_one hp).2 hqp)
    have h2t : 2 * p * t = q := mul_div_cancel₀ _ hp.ne'
    have hsum : t + (1 - t) = 1 := add_sub_cancel _ _
    have hsplit : ∀ x : ℝ≥0∞, x ^ t * x ^ (1 - t) = x := fun x ↦ by
      rw [← ENNReal.rpow_add_of_nonneg _ _ ht0 ht1, hsum, ENNReal.rpow_one]
    have hpt : (fun ω ↦ Q ω * Z ω ^ q) =
        fun ω ↦ (Z ω ^ (2 * p) * Q ω) ^ t * Q ω ^ (1 - t) := funext fun ω ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht0, ← ENNReal.rpow_mul, h2t, mul_assoc, hsplit,
        mul_comm]
    rw [hpt]
    refine (ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun ω ↦ Z ω ^ (2 * p) * Q ω)
      (g := Q) ((hZm.pow_const _).mul hQm).aemeasurable hQm.aemeasurable ht0 ht1 hsum).trans ?_
    rw [hN]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hw ht0) le_rfl).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht0, ← ENNReal.rpow_mul, h2t, mul_assoc, hsplit]
  rw [← so_lintegral_mul_condLExp (μ := μ) hG hQ hX]
  refine (lintegral_mono_ae (g := fun ω ↦ A * a ^ q * (Q ω * Z ω ^ q))
    (hcond.mono fun ω h ↦ (mul_le_mul' le_rfl h).trans_eq (by ring))).trans ?_
  exact (lintegral_const_mul _ (hQm.mul (hZm.pow_const q))).trans_le (mul_le_mul' le_rfl hholder)

/-- **The moment of a slope against a weight**: a weight `E` of the shells of `(L', m]` with second
moment at most `A`, a variable `S` whose conditional norms are bounded by the majorant `Z`, and
`Q` of the shells up to `L'` with mean `P` satisfy `E[Q E S^q] ≤ (A C² √(qγ))^q P`. -/
theorem so_weighted_slope_le {d : ℕ} (M : ABKModel d) {L' m : ℤ} {γ p A C : ℝ} (hγ : 0 < γ)
    (hp : 1 ≤ p) (hA : 1 ≤ A) (hC : 1 ≤ C) {E Q S Z : (ℤ → ShellField d) → ℝ≥0∞} {P : ℝ≥0∞}
    (hE : Measurable[sigmaIoc M L' m] E)
    (hE2 : ∫⁻ ω, E ω ^ (2 : ℝ) ∂completedLaw M ≤ ENNReal.ofReal A)
    (hQ : Measurable[sigmaLE M L' Set.univ] Q) (hP : ∫⁻ ω, Q ω ∂completedLaw M = P)
    (hS : Measurable[completedSigma M] S) (hZ : Measurable[sigmaLE M L' Set.univ] Z)
    (hZc : ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
      @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q) S ω ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z ω)
    (hZw : ∫⁻ ω, Z ω ^ (2 * p) * Q ω ∂completedLaw M ≤ ENNReal.ofReal (C ^ (2 * p)) * P)
    {q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∫⁻ ω, Q ω * (E ω * S ω ^ q) ∂completedLaw M ≤
      ENNReal.ofReal ((A * C ^ 2 * Real.sqrt (q * γ)) ^ q) * P := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hG := sigmaLE_le_completedSigma M L' Set.univ
  have hEm : Measurable[completedSigma M] E := hE.mono (completion_le_completedSigma M
    (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl
  have hcond := hZc (max (q / 2) 1) (le_max_right _ _) (max_le (by linarith only [hqp, hq0]) hp)
  replace hcond := (so_condNorm_mono_exponent hG
    (show 0 < 2 * q by linarith only [hq0]) (show 2 * q ≤ 4 * max (q / 2) 1 by
      linarith only [le_max_left (q / 2) 1]) hS.aemeasurable).trans hcond
  have hE2' : eLpNorm (fun ω ↦ E ω) (ENNReal.ofReal 2) (completedLaw M) ≤
      ENNReal.ofReal A := by
    rw [so_eLpNorm_ofReal hEm.aemeasurable two_pos]
    refine (ENNReal.rpow_le_rpow hE2 (by norm_num)).trans ?_
    exact (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hA)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (ENNReal.rpow_one _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hZw' := hZw
  rw [← ENNReal.ofReal_rpow_of_nonneg hC0 (by positivity)] at hZw'
  have h := so_weighted_pair (mΩ := completedSigma M) (μ := completedLaw M) hG (p := p) hq0
    (by linarith only [hqp, hp0]) hQ hEm
    (so_indep_sigmaIoc M L' m hE.comap_le) hS hZ hE2' hcond hZw' hP
  refine h.trans ?_
  rw [← mul_assoc, mul_assoc (ENNReal.ofReal A)]
  refine mul_le_mul' ?_ le_rfl
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.ofReal_mul hA0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc A, Real.mul_rpow hA0 (by positivity)]
  refine mul_le_mul (Real.self_le_rpow_of_one_le hA hq)
    (Real.rpow_le_rpow (by positivity) ?_ hq0.le) (by positivity) (by positivity)
  have h1 : Real.sqrt (max (q / 2) 1 * γ) ≤ Real.sqrt (q * γ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (max_le (half_le_self hq0.le) hq) hγ.le)
  refine le_of_eq_of_le (by ring : _ = C ^ 2 * Real.sqrt (max (q / 2) 1 * γ)) ?_
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The residue block with gaps `j * h` and `h` forms a two-level configuration
with the grandchild as its root. -/
theorem so_isTwoScales {n L' L m : ℤ} {h j J : ℕ} (hh : 0 < h) (hj : 1 ≤ j)
    (hLL' : L - L' = j * h) (hmL : m - L = h) (hn : n + 2 ≤ L') :
    IsTwoScales n h (j + J + 1) (j + 3 * J + 3) 0 L' L m := by
  have h0 : (0 : ℤ) < h := Nat.cast_pos.2 hh
  have h1 : (h : ℤ) ≤ j * h := le_mul_of_one_le_left h0.le (Nat.one_le_cast.2 hj)
  have h2 : (h : ℤ) ≤ ((j + J + 1 : ℕ) : ℤ) * h :=
    le_mul_of_one_le_left h0.le (Nat.one_le_cast.2 (by omega))
  have h3 : (j : ℤ) * h ≤ ((j + J + 1 : ℕ) : ℤ) * h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) h0.le
  have h4 : ((j : ℤ) + 1) * h ≤ ((j + 3 * J + 3 : ℕ) : ℤ) * h :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith only [Int.natCast_nonneg J]) h0.le
  rw [add_mul, one_mul] at h4
  refine ⟨by linarith only [h0, h1, hLL'], by linarith only [h0, hmL], hmL.ge, ?_, ?_, ?_,
    Or.inl rfl, by rwa [Nat.cast_zero, sub_zero], ?_⟩
  · push_cast at h2 ⊢
    linarith only [h2, hmL]
  · linarith only [h1, hLL']
  · push_cast at h3 ⊢
    linarith only [h3, hLL']
  · rw [Nat.cast_zero, sub_zero]
    push_cast at h4 ⊢
    linarith only [h4, hLL', hmL]

/-- **(e.so.sigma) for vectors**: vectors `v` of the shells up to `L'` whose window means of the
`p`-th powers have mean `P`, and at most `C^{2p} P` against the slope majorants `Z i`, satisfy
`E ⨍_{i,y} E_i |v_y|^p |Σ_i|^q ≤ (A C² √(qγ))^q P` for every weight `E_i` of the shells of
`(L', m]` with second moment at most `A`. -/
theorem so_sigma_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {p A C : ℝ} (hγ : 0 < γ) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (hC : 1 ≤ C) {E : pairIndex d n L' L m → (ℤ → ShellField d) → ℝ} (hE0 : ∀ i ω, 0 ≤ E i ω)
    (hEs : ∀ i, Measurable[sigmaIoc M L' m] fun ω ↦ ENNReal.ofReal (E i ω))
    (hE2 : ∀ i, ∫⁻ ω, ENNReal.ofReal (E i ω) ^ (2 : ℝ) ∂completedLaw M ≤ ENNReal.ofReal A)
    {v : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d}
    (hv : ∀ i y, Measurable[sigmaLE M L' Set.univ] fun ω ↦ vecNorm (v i y ω)) {P : ℝ≥0∞}
    (hP : ∀ i : pairIndex d n L' L m, ∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
      vecNorm (v i y ω) ^ p) ∂completedLaw M = P)
    {Z : pairIndex d n L' L m → (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : ∀ i, Measurable[sigmaLE M L' Set.univ] (Z i))
    (hZc : ∀ i, ∀ q : ℝ, 1 ≤ q → q ≤ p → ∀ᵐ ω ∂completedLaw M,
      @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * q)
          (fun η ↦ ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i η))) ω ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) * Z i ω)
    (hZw : ∀ i : pairIndex d n L' L m, ∫⁻ ω, Z i ω ^ (2 * p) *
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (v i y ω) ^ p) ∂completedLaw M ≤ ENNReal.ofReal (C ^ (2 * p)) * P)
    {q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        E i ω * vecNorm (v i y ω) ^ p * matrixOperatorNorm (coarseSlope M hs i ω) ^ q)
          ∂completedLaw M ≤
      ENNReal.ofReal ((A * C ^ 2 * Real.sqrt (q * γ)) ^ q) * P := by
  classical
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hG := sigmaLE_le_completedSigma M L' Set.univ
  let S (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i ω))
  let Q (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (v i y ω) ^ p)
  have hEm : ∀ i, Measurable[completedSigma M] fun ω ↦ ENNReal.ofReal (E i ω) := fun i ↦
    (hEs i).mono (completion_le_completedSigma M
      (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)) le_rfl
  have hSr : ∀ i, Measurable[completedSigma M]
      fun ω ↦ matrixOperatorNorm (coarseSlope M hs i ω) := fun i ↦ by
    have h := so_measurable_windowSlope M hM hrot hs i 0
    have he : (fun ω ↦ matrixOperatorNorm (windowSlope M hs 1 0 i ω)) =
        fun ω ↦ matrixOperatorNorm (coarseSlope M hs i ω) := funext fun ω ↦ by
      have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      rw [windowSlope, so_envPull_one_zero, h1, Matrix.one_mul, Matrix.mul_one]
    rwa [he] at h
  have hSm : ∀ i, Measurable[completedSigma M] (S i) := fun i ↦ (hSr i).ennreal_ofReal
  have hQG : ∀ i, Measurable[sigmaLE M L' Set.univ] (Q i) := fun i ↦ by
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' Set.univ
    let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (Proof.finite_pairCells i.1)
    simp only [Q, cellAvg, finsum_eq_sum_of_fintype, div_eq_mul_inv]
    exact ((Finset.univ.measurable_fun_sum fun y _ ↦ (hv i y).pow_const p).mul_const
      _).ennreal_ofReal
  -- the bound for each pair
  have hpair : ∀ i, ∫⁻ ω, Q i ω * (ENNReal.ofReal (E i ω) * S i ω ^ q) ∂completedLaw M ≤
      ENNReal.ofReal ((A * C ^ 2 * Real.sqrt (q * γ)) ^ q) * P := fun i ↦
    so_weighted_slope_le M hγ hp hA hC (hEs i) (hE2 i) (hQG i) (hP i) (hSm i) (hZ i) (hZc i)
      (hZw i) hq hqp
  -- the average over the pairs and the cells
  have hvc i y : Measurable[completedSigma M] fun ω ↦ vecNorm (v i y ω) :=
    (hv i y).mono hG le_rfl
  have hEr i : Measurable[completedSigma M] (E i) := by
    simpa only [ENNReal.toReal_ofReal (hE0 i _)] using (hEm i).ennreal_toReal
  refine so_lintegral_pair_le (fun ω (i : pairIndex d n L' L m) y ↦
      E i ω * vecNorm (v i y ω) ^ p * matrixOperatorNorm (coarseSlope M hs i ω) ^ q)
    (fun i y ↦ (((hEr i).mul ((hvc i y).pow_const p)).mul ((hSr i).pow_const q)).aemeasurable)
    (fun ω i y ↦ mul_nonneg (mul_nonneg (hE0 i ω) (Real.rpow_nonneg (vecNorm_nonneg _) _))
      (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _))
    fun i ↦ (le_of_eq (lintegral_congr fun ω ↦ ?_)).trans (hpair i)
  have he : (fun y : pairCells d n L' i.1 ↦
      E i ω * vecNorm (v i y ω) ^ p * matrixOperatorNorm (coarseSlope M hs i ω) ^ q) = fun y ↦
        (E i ω * matrixOperatorNorm (coarseSlope M hs i ω) ^ q) * vecNorm (v i y ω) ^ p :=
    funext fun y ↦ mul_right_comm _ _ _
  rw [he, so_cellAvg_mul, ENNReal.ofReal_mul (mul_nonneg (hE0 i ω)
      (Real.rpow_nonneg (matrixOperatorNorm_nonneg _) _)), ENNReal.ofReal_mul (hE0 i ω),
    ← ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hq0.le, mul_comm]

/-- **(e.so.sigma)** (`11:95-97`): the blocks of scales `(m_{b-1-j}, m_{b-1}, m_b)`. -/
theorem so_sigma_of_order (a : ℝ) (ha : 1 ≤ a) (hB : AnomalousScaling.Interfaces.TwoLevelBFrom a) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (q : ℝ), 1 ≤ q → q ≤ p →
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
          vecNorm (obsGrand M hs e' y ω) ^ p *
          matrixOperatorNorm (coarseSlope M hs i ω) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p L' := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨J₁b, hblk⟩ := AnomalousScaling.block_independence d hd cstar ⟨hcstar.1, hcstar.2⟩ κ ⟨hκ.1, hκ.2⟩
  obtain ⟨J₁s, hsl⟩ := so_slopes_of_order a ha hB d hd cstar κ hcstar hκ
  refine ⟨max J₁b J₁s, fun J j J₀ hJ hj hJ0 ↦ ?_⟩
  obtain ⟨hmeas, c₀b, γb, A₁, _Cb, hc₀b, -, hγb, -, hA₁, -, hexp⟩ :=
    hblk J j J₀ ((le_max_left _ _).trans hJ) hj hJ0
  obtain ⟨Cs, c₀s, hCs, hc₀s, hsl1⟩ := hsl J j J₀ ((le_max_right _ _).trans hJ) hj hJ0
  have hj1 : (0 : ℝ) < j + 1 := by positivity
  refine ⟨A₁ * Cs ^ 2, min c₀s (Real.sqrt (c₀b / (j + 1))),
    one_le_mul_of_one_le_of_one_le hA₁ (one_le_pow₀ hCs),
    ⟨lt_min hc₀s.1 (Real.sqrt_pos.2 (div_pos hc₀b hj1)), (min_le_left _ _).trans hc₀s.2⟩,
    fun c hc ↦ ?_⟩
  obtain ⟨γs, hγs, hsl2⟩ := hsl1 c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  refine ⟨min γs γb, ⟨lt_min hγs.1 hγb, (min_le_left _ _).trans hγs.2⟩,
    fun γ p hp M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs q hq hqp ↦ ?_⟩
  have hγ : 0 < γ := hp.1
  have hγ256 : γ ≤ 1 / 256 := hp.2.1.trans ((min_le_left _ _).trans hγs.2)
  have hp2 : 1 ≤ p := ha.trans hp.2.2.1
  have hp0 : 0 ≤ p := zero_le_one.trans hp2
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hMγ : M.gamma = γ := hM.1
  have hbl : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (le_trans (by norm_num) hκ.1.le)
      (abs_nonneg _)))
  have h4 : 4 ≤ (blockLength κ M.gamma).toNat :=
    AnomalousScaling.Range.four_le_block_length hγ hγ256 hκ.1 (hbl.trans (by rw [hMγ]; rfl))
  -- the smallness condition of Proposition `p.block`
  have hsmall : p ^ 2 * γ * (j + 1) * blockLength κ γ ≤ c₀b := by
    have hH : (0 : ℝ) < blockLength κ γ := by
      have h1 : (0 : ℤ) < blockLength κ γ := by
        rw [← hMγ, ← hbl]
        exact Nat.cast_pos.2 (by omega)
      exact_mod_cast h1
    have hx : 0 < γ * blockLength κ γ := mul_pos hγ hH
    have h1 : p ^ 2 ≤ c ^ 2 * (γ * blockLength κ γ)⁻¹ := by
      refine (pow_le_pow_left₀ hp0 hp.2.2.2 2).trans_eq ?_
      change (c * (γ * blockLength κ γ) ^ (-(1 / 2) : ℝ)) ^ 2 = _
      rw [mul_pow, ← Real.rpow_natCast ((γ * blockLength κ γ) ^ (-(1 / 2) : ℝ)),
        ← Real.rpow_mul hx.le, ← Real.rpow_neg_one]
      norm_num
    have h2 : p ^ 2 * (γ * blockLength κ γ) ≤ c₀b / (j + 1) := by
      refine (mul_le_mul_of_nonneg_right h1 hx.le).trans ?_
      rw [inv_mul_cancel_right₀ hx.ne', ← Real.sq_sqrt (div_pos hc₀b hj1).le]
      exact pow_le_pow_left₀ hc.1.le (hc.2.trans (min_le_right _ _)) 2
    rw [le_div_iff₀ hj1] at h2
    exact le_of_eq_of_le (by ring) h2
  -- the block as a two-level configuration
  have hjb : j + 1 ≤ b := by omega
  have hLL' : L - L' = j * (blockLength κ M.gamma).toNat := by
    rw [hbl, hL, hL']
    simp only [residueScale]
    ring
  have hmL : m - L = (blockLength κ M.gamma).toNat := by
    rw [hbl, hm, hL]
    simp only [residueScale]
    ring
  have hts : IsTwoScales n (blockLength κ M.gamma).toNat J₀ (j + 3 * J + 3) 0 L' L m := by
    rw [hJ0]
    exact so_isTwoScales (by omega) (by omega) hLL' hmL hs.1
  have hL'res : L' = residueScale n (blockLength κ M.gamma) r ((b - 1 - j : ℕ) : ℤ) := by
    rw [hL']
    exact congrArg _ (by omega)
  have hJL : L' + J * blockLength κ M.gamma ≤ L := by
    have h1 : (J : ℤ) * (blockLength κ M.gamma).toNat ≤ j * (blockLength κ M.gamma).toNat :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (Int.natCast_nonneg _)
    rw [← hLL', hbl] at h1
    linarith only [h1]
  have hmono' : AlmostMonotone M n e e' p κ r 2 (b - 1 - j) := fun a a' haa' ha' ↦
    hmono a a' haa' (ha'.trans (Nat.sub_le _ _))
  have hLm : L' < m := by
    have h1 := hts.1
    have h2 := hts.2.1
    exact h1.trans h2
  have hZ := fun i : pairIndex d n L' L m ↦ hsl2 γ p ⟨hγ, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ M hM
    hrot n e e' he he' r (b - 1 - j) hmono' L' L m hts hL'res hJL i 0
  choose Z hZm _ _ hZc hZw using hZ
  have hS0 i : (fun η ↦ ENNReal.ofReal
      (matrixOperatorNorm (windowSlope M hts.order 1 (latticePt n 0) i η))) =
        fun η ↦ ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i η)) := funext fun η ↦ by
    have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    rw [windowSlope, latticePt_zero, so_envPull_one_zero, h1, Matrix.one_mul, Matrix.mul_one]
  simp only [hS0, zero_add] at hZc hZw
  have hwin (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :
      (cellAvg (pairCells d n L' i.1) fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p) =
        windowCellMatrixMoment M.nu_pos hs.1 i.1.2 e' p ω := by
    rw [cellAvg, windowCellMatrixMoment, Nat.card_congr (Proof.pairCellOffsetEquiv i.1),
      Nat.card_coe_set_eq]
    rfl
  have hEs (i : pairIndex d n L' L m) : Measurable[sigmaIoc M L' m] fun ω ↦
      ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1))) := by
    have hf : Measurable fun A : Mat d ↦
        ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (A - 1))) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (ShellField.continuous_matrixOperatorNorm.comp
          (continuous_id.sub continuous_const)))).measurable.ennreal_ofReal
    exact hf.comp (hmeas γ hγ hγ256 M hM hrot n r b hb m L L' hm hL hL' hs i).2.1
  refine (so_lintegral_le_completedLaw M _).trans (so_sigma_of_vectors M hM hrot hs hγ hp2 hA₁ hCs
    (fun i ω ↦ Real.exp_nonneg _) hEs (fun i ↦ ?_) (fun i y ↦ ?_) (fun i ↦ ?_) hZm hZc
    (fun i ↦ ?_) hq hqp)
  · rw [so_lintegral_completedLaw M (NullMeasurable.aemeasurable (((hEs i).mono
      (completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le))
        le_rfl).pow_const _))]
    have h := (hexp γ hγ (hp.2.1.trans (min_le_right _ _)) hγ256 p
      hp2 hsmall M hM hrot n r b hb m L L' hm hL hL' hs i m hLm
      le_rfl).2.2.2.2
    refine (lintegral_mono fun ω ↦ ?_).trans h
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) zero_le_two, ← Real.exp_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := matrixOperatorNorm_nonneg (laggedFactor M hs i ω - 1)
    have h2 := matrixOperatorNorm_nonneg (blockFresh M hs i ω)
    have h3 := matrixOperatorNorm_nonneg (laggedDelta M hs i m ω)
    nlinarith only [mul_nonneg hp0 h1, mul_nonneg hp0 h2, mul_nonneg hp0 h3]
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' Set.univ
    refine rootNear_continuous_vecNorm.measurable.comp (Measurable.of_eval fun j ↦ ?_)
    change Measurable fun ω ↦ ∑ k, cellMatrix M.nu_pos hs.1 y.2 ω k j * e' k
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul_const ?_ _
    exact (measurable_cellMatrix_sigmaLE M M.nu_pos hs.1 y.2 k j).mono
      (sup_le_sup_right (iSup₂_mono fun _ _ ↦ biSup_mono fun _ _ ↦ Set.mem_univ _) _) le_rfl
  · simp only [hwin]
    rw [so_lintegral_completedLaw M (NullMeasurable.aemeasurable
      ((so_measurable_cellMoment M hs.1 i.1.2 e' hp0).mono
        (sigmaLE_le_completedSigma M _ _) le_rfl))]
    exact lintegral_windowCellMatrixMoment_of_pos hd hcstar ⟨hγ, hγ256⟩ M hM hrot hs.1 i.1.2 he he'
      (zero_lt_one.trans_le hp2)
  · simpa only [hwin] using hZw i

/-- **(e.so.sigma)** (`11:95-97`): the blocks of scales `(m_{b-1-j}, m_{b-1}, m_b)`. -/
theorem so_sigma_of_if (hB : AnomalousScaling.Interfaces.TwoLevelBStmt)
    (hMb : AnomalousScaling.Interfaces.WeightedMomentsBStmt) (hMc : AnomalousScaling.Interfaces.WeightedMomentsCStmt) :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (q : ℝ), 2 ≤ q → q ≤ p →
    ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
          vecNorm (obsGrand M hs e' y ω) ^ p *
          matrixOperatorNorm (coarseSlope M hs i ω) ^ q) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p L' := by
  have _ := And.intro hMb hMc
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨J₁, H⟩ := so_sigma_of_order 2 (by norm_num) hB d hd cstar κ hcstar hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, H⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun γ p hr M hM hrot n e e' he he' r b hb hmo m L L' hm hL hL' hs q hq hqp ↦
    H γ p hr M hM hrot n e e' he he' r b hb hmo m L L' hm hL hL' hs q (one_le_two.trans hq) hqp⟩


end AnomalousScaling.SecondOrder
