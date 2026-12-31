module

public import MatrixChaos.Spectra.Moments.Mass
import MatrixChaos.Spectra.Moments.Ball
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Energy.Pair.Near
import MatrixChaos.Energy.Bands.Norms
import MatrixChaos.Kernel.K2

/-! The restart weight of a ball and the recursion for the moments of the finite-time mass of a
unit cube (`12-spectra.tex:107`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- The factor `e^{-(B+d)n} sup |Γ_n|²` over a ball of radius `lam e^{-n}`. -/
@[expose] noncomputable def restartWeight {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((spectraB d (energyExponent d σS2 β) + d) * (n : ℝ≥0)))) *
    ⨆ y ∈ Metric.ball c (lam * Real.exp (-(n : ℝ))),
      ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E n ω y) ^ 2)

theorem measurable_restartWeight {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    (hk0 : k₀ 0 = 1) {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsSmoothContVersion hX β E) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) :
    Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) n]
      (restartWeight σS2 σΩ2 β E lam n c) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let f (A : Matrix (Fin d) (Fin d) ℝ) := ENNReal.ofReal
    (matrixOpNorm (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (n : ℝ≥0) / 2) • A) ^ 2)
  have hf : Continuous f := ENNReal.continuous_ofReal.comp
    ((Energy.continuous_energyPair_matrixOpNorm.comp (continuous_const_smul _)).pow 2)
  have hm (y : EuclideanSpace ℝ (Fin d)) :=
    (Separable.stronglyMeasurable_sepChaos_filtration hX hk0 β hE.1.2.2 n y).measurable
  have hcont (ω : Ω) : Continuous (E n ω) :=
    continuous_matrix fun i j => (hE.2.1 n ω i j).continuous
  let _ : MeasurableSpace Ω :=
    augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) n
  exact (energyLimit_ballSup_measurable (F := fun ω y => f (E n ω y))
    (fun y => hf.measurable.comp (hm y)) (fun ω => hf.comp (hcont ω)) c
      (mul_pos hlam (Real.exp_pos _))).const_mul _

/-- `Λ(2p) - B p = K_e(p)`. -/
private theorem momentRate_two_mul [NeZero d] (hd : 2 ≤ d) (v p : ℝ) :
    momentRate d hd v (2 * p) - spectraB d v * p = energyK v p := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [momentRate, qrDrift, spectraK, spectraB, energyK, Fin.val_zero, Nat.cast_zero]
  field_simp
  ring

/-- Moments of the restart weight, from Lemma 12.6(i). -/
theorem lintegral_restartWeight_rpow_le (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {p lam : ℝ} (hp : 0 < p) (hlam : 1 ≤ lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) E, IsSmoothContVersion hX β E →
      ∀ (n : ℕ) c, ∫⁻ ω, restartWeight σS2 σΩ2 β E lam n c ω ^ p ∂P ≤
        ENNReal.ofReal (C * Real.exp ((energyK (energyExponent d σS2 β) p - d * p) * n)) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := energyLimit_ball_moments (β := β) hd hS hΩ k₀ (2 * p) (by positivity) lam hlam
  refine ⟨C, hC, fun φ hφ Ω _ P _ X hX E hE n c => ?_⟩
  have h := (h φ hφ P X hX E hE.1.2.2 (fun t ω =>
    continuous_matrix fun i j => (hE.2.1 t ω i j).continuous) n c).2
  let v := energyExponent d σS2 β
  let e := Real.exp (-((spectraB d v + d) * n))
  have hpow (ω : Ω) : restartWeight σS2 σΩ2 β E lam n c ω ^ p = ENNReal.ofReal (e ^ p) *
      ⨆ y ∈ Metric.ball c (lam * Real.exp (-(n : ℝ))),
        ENNReal.ofReal (matrixOpNorm (detOneFlow σS2 σΩ2 β E n ω y) ^ (2 * p)) := by
    rw [restartWeight, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le, Energy.bands_iSup_rpow _ hp]
    congr 1
    refine iSup_congr fun y => ?_
    by_cases hy : y ∈ Metric.ball c (lam * Real.exp (-(n : ℝ)))
    swap
    · simp [hy, hp]
    rw [iSup_pos hy, iSup_pos hy]
    have hn : 0 ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E n ω y) := norm_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.rpow_mul hn, Real.rpow_two]
  simp_rw [hpow]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_left_comm, ← Real.exp_mul, ← Real.exp_add, ← momentRate_two_mul hd v p]
  congr 2
  ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 β : ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- The mass of a cube of side at most two is controlled by the masses of unit cubes. -/
theorem lintegral_traceMass_cube_le {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsJointVersion hX β E) (t : ℝ≥0) {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞}
    (hC : ∀ b, ∫⁻ ω, traceMass σS2 σΩ2 β E t ω (closedCube b 1 one_pos) ^ q ∂P ≤ C)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    ∫⁻ ω, traceMass σS2 σΩ2 β E t ω (closedCube a r hr) ^ q ∂P ≤
      ((2 ^ d : ℕ) : ℝ≥0∞) ^ q * (((2 ^ d : ℕ) : ℝ≥0∞) * C) := by
  have hcard : (Finset.univ : Finset (Fin d → Fin 2)).card = 2 ^ d := by simp
  let Z (l : Fin d → Fin 2) (ω : Ω) :=
    traceMass σS2 σΩ2 β E t ω (closedCube (cellCorner a 1 l) 1 one_pos)
  calc
    _ ≤ ∫⁻ ω, ((2 ^ d : ℕ) : ℝ≥0∞) ^ q * ∑ l, Z l ω ^ q ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [← hcard]
      refine le_trans ?_ (sum_rpow_le_card_rpow_mul _ _ hq)
      gcongr
      refine (measure_mono (closedCube_subset_iUnion_cells a hr one_pos two_pos
        (by simpa using hr2))).trans ?_
      exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ fun l _ =>
        (measurable_traceMass_apply hE t (measurableSet_tiltCube _ _)).pow_const q]
      gcongr
      refine (Finset.sum_le_card_nsmul _ _ C fun l _ => hC _).trans_eq ?_
      rw [hcard, nsmul_eq_mul]

/-- The recursion for the moments of the mass of a unit cube. The diagonal terms carry the
moment of the same order of the restarted noise, the mixed terms only lower orders. -/
theorem lintegral_traceMass_recursion (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK2 k₀ 1 φ) {E ER : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE : IsSmoothContVersion hX β E) (j m : ℕ)
    (hER : IsJointVersion (Separable.isSepNoise_restart hX (j : ℝ≥0) (hk.satisfiesK1 hd).1) β ER)
    {p : ℝ} (hp : 1 < p) {w M C₁ C₂ : ℝ≥0∞}
    (hw : ∀ c, ∫⁻ ω, restartWeight σS2 σΩ2 β E (2 * Real.sqrt d + 1) j c ω ^ p ∂P ≤ w)
    (hM : ∀ b, ∫⁻ ω, traceMass σS2 σΩ2 β ER m ω (closedCube b 1 one_pos) ^ p ∂P ≤ M)
    (h₁ : ∀ b, ∫⁻ ω, traceMass σS2 σΩ2 β ER m ω (closedCube b 1 one_pos) ^ (1 : ℝ) ∂P ≤ C₁)
    (h₂ : ∀ b, ∫⁻ ω, traceMass σS2 σΩ2 β ER m ω (closedCube b 1 one_pos) ^ (p - 1) ∂P ≤ C₂)
    (a : EuclideanSpace ℝ (Fin d)) :
    let N : ℝ≥0∞ := (2 ^ d : ℕ)
    let K : ℝ≥0∞ := (⌊Real.exp (j : ℝ)⌋₊ ^ d : ℕ)
    ∫⁻ ω, traceMass σS2 σΩ2 β E (j + m) ω (closedCube a 1 one_pos) ^ p ∂P ≤
      N ^ p * 2 ^ (p - 1) * (K * (w * (N ^ p * (N * M))) +
        K ^ (p - 1) * (K * (K * (2 * w * ((N ^ (1 : ℝ) * (N * C₁)) * (N ^ (p - 1) * (N * C₂))))))) := by
  classical
  intro N K
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  let L := ⌊Real.exp (j : ℝ)⌋₊
  let I := Fin d → Fin L
  have hL : 1 ≤ L := Nat.le_floor (by simp)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLe : (L : ℝ) ≤ Real.exp j := Nat.floor_le (Real.exp_nonneg _)
  have hLe' : Real.exp j ≤ 2 * L := by
    have h := (Nat.lt_floor_add_one (Real.exp (j : ℝ))).le
    have h' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  let t : ℝ := (L : ℝ)⁻¹
  have ht : 0 < t := inv_pos.2 hL0
  have hte : Real.exp (-(j : ℝ)) ≤ t := by
    rw [Real.exp_neg]
    exact inv_anti₀ hL0 hLe
  have ht2 : Real.exp (j : ℝ) * t ≤ 2 := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hL0]
  have hte2 : t ≤ 2 * Real.exp (-(j : ℝ)) := by
    have := mul_le_mul_of_nonneg_left ht2 (Real.exp_nonneg (-(j : ℝ)))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_comm _ (2 : ℝ)]
      at this
  let lam := 2 * Real.sqrt d + 1
  have hlam : 0 < lam := by positivity
  let Q (k : I) := closedCube (cellCorner a t k) t ht
  let W (k : I) (ω : Ω) := restartWeight σS2 σΩ2 β E lam j (cellCorner a t k) ω
  let Z (k : I) (ω : Ω) := traceMass σS2 σΩ2 β ER m ω (dilate (j : ℝ≥0) (Q k))
  have hQ (k : I) : MeasurableSet (Q k) := measurableSet_tiltCube _ ht
  have hQb (k : I) : Bornology.IsBounded (Q k) := isBounded_tiltCube _ ht
  have hball (k : I) : Q k ⊆ Metric.ball (cellCorner a t k) (lam * Real.exp (-(j : ℝ))) := by
    refine tiltCube_subset_ball _ ht ?_
    have h := mul_le_mul_of_nonneg_left hte2 (Real.sqrt_nonneg (d : ℝ))
    have h' := Real.exp_pos (-(j : ℝ))
    simp only [lam]
    linarith
  have hWm (k : I) := measurable_restartWeight (Kernel.k2_apply_zero hk) hE hlam j (cellCorner a t k)
  have hle := (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))).le
    (j : ℝ≥0)
  have hWm' (k : I) : Measurable (W k) := (hWm k).mono hle le_rfl
  have hZm (k : I) : Measurable (Z k) :=
    measurable_traceMass_apply hER m ((hQ k).preimage (measurable_const_smul _))
  have hZ {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞}
      (hC : ∀ b, ∫⁻ ω, traceMass σS2 σΩ2 β ER m ω (closedCube b 1 one_pos) ^ q ∂P ≤ C) (k : I) :
      ∫⁻ ω, Z k ω ^ q ∂P ≤ N ^ q * (N * C) := by
    simp only [Z, Q, dilate_closedCube]
    exact lintegral_traceMass_cube_le hER m hq hC _ _ ht2
  have hae : ∀ᵐ ω ∂P, traceMass σS2 σΩ2 β E (j + m) ω (closedCube a 1 one_pos) ≤
      ∑ k, W k ω * Z k ω := by
    filter_upwards [ae_all_iff.2 fun k => traceMass_restart_le (hk.satisfiesK1 hd)
      (Kernel.k2_apply_zero hk) j hE.1.2.2 hER m (hQ k) (hball k)] with ω hω
    refine (measure_mono (closedCube_subset_iUnion_cells a one_pos ht hL
      (mul_inv_cancel₀ hL0.ne').ge)).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun k _ => hω k
  have hdiag (k : I) : ∫⁻ ω, (W k ω * Z k ω) ^ p ∂P ≤ w * (N ^ p * (N * M)) := by
    have h := lintegral_past_mul_prod_traceMass (hX := hX) (ι := Unit) hd hS hΩ hk j hER m
      (Q := fun _ => Q k) (fun _ => hQ k) (fun _ => hQb k) (fun i j hij => (hij rfl).elim)
      ((hWm k).pow_const p) (fun _ => p)
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact h.trans_le (mul_le_mul' (hw _) (hZ hp0 hM k))
  let c (k : I) (i : Fin d) : Fin 2 := ⟨(k i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
  have hcross (k l : I) (hlk : l ≠ k) (hc : c l = c k) :
      ∫⁻ ω, (W k ω * Z k ω) * (W l ω * Z l ω) ^ (p - 1) ∂P ≤
        2 * w * ((N ^ (1 : ℝ) * (N * C₁)) * (N ^ (p - 1) * (N * C₂))) := by
    have hpar (i : Fin d) : (k i : ℕ) % 2 = (l i : ℕ) % 2 :=
      (congrArg Fin.val (congrFun hc i)).symm
    have h := lintegral_past_mul_prod_traceMass (hX := hX) (ι := Bool) hd hS hΩ hk j hER m
      (Q := fun b => if b then Q k else Q l) (fun b => by cases b <;> simp [hQ])
      (fun b => by cases b <;> simp [hQb]) (by
        intro b b' hbb x hx y hy
        refine hte.trans ?_
        cases b <;> cases b' <;> simp only [reduceCtorEq, ne_eq, not_true_eq_false,
          Bool.false_eq_true, ite_true, ite_false] at hbb hx hy
        · exact le_norm_sub_of_cells a ht hlk (fun i => (hpar i).symm) hx hy
        · exact le_norm_sub_of_cells a ht hlk.symm hpar hx hy)
      ((hWm k).mul ((hWm l).pow_const (p - 1))) (fun b => if b then 1 else p - 1)
    simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h
    have hyoung (x y : ℝ≥0∞) : x * y ^ (p - 1) ≤ x ^ p + y ^ p := by
      have hs (z : ℝ≥0∞) : z ^ p = z * z ^ (p - 1) := by
        conv_rhs => rw [← ENNReal.rpow_one z, ← ENNReal.rpow_mul, one_mul,
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp1.le]
        rw [add_sub_cancel]
      rcases le_total x y with hxy | hxy
      · refine le_add_left ?_
        rw [hs]
        gcongr
      · refine le_add_right ?_
        rw [hs]
        gcongr
    calc
      _ = ∫⁻ ω, (W k ω * W l ω ^ (p - 1)) * (Z k ω ^ (1 : ℝ) * Z l ω ^ (p - 1)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ENNReal.rpow_one]
        ring
      _ = _ := h
      _ ≤ _ := by
        refine mul_le_mul' ?_ (mul_le_mul' (hZ one_pos h₁ k) (hZ hp1 h₂ l))
        refine (lintegral_mono fun ω => hyoung _ _).trans ?_
        rw [lintegral_add_left ((hWm' k).pow_const p), two_mul]
        exact add_le_add (hw _) (hw _)
  have hcardI : (Fintype.card I : ℝ≥0∞) = K := by simp [I, K, L]
  have hcardC : (Fintype.card (Fin d → Fin 2) : ℝ≥0∞) = N := by simp [N]
  calc
    _ ≤ ∫⁻ ω, N ^ p * 2 ^ (p - 1) * (∑ k, (W k ω * Z k ω) ^ p + K ^ (p - 1) *
        ∑ k, ∑ l ∈ Finset.univ.filter (fun l => l ≠ k ∧ c l = c k),
          (W k ω * Z k ω) * (W l ω * Z l ω) ^ (p - 1)) ∂P := by
      refine lintegral_mono_ae (hae.mono fun ω hω => ?_)
      rw [← hcardI, ← hcardC]
      exact (ENNReal.rpow_le_rpow hω hp0.le).trans (sum_rpow_le_coloured c _ hp)
    _ ≤ _ := by
      have hm (k : I) : Measurable fun ω => W k ω * Z k ω := (hWm' k).mul (hZm k)
      have hm' (k l : I) : Measurable fun ω => W k ω * Z k ω * (W l ω * Z l ω) ^ (p - 1) :=
        (hm k).mul ((hm l).pow_const _)
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left
        (Finset.measurable_fun_sum _ fun k _ => (hm k).pow_const p),
        lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ fun k _ => (hm k).pow_const p,
        lintegral_finsetSum _ fun k _ => Finset.measurable_fun_sum _ fun l _ => hm' k l]
      gcongr
      · refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hdiag k).trans_eq ?_
        rw [Finset.card_univ, nsmul_eq_mul, hcardI]
      · refine (Finset.sum_le_card_nsmul _ _ (K * (2 * w *
          ((N ^ (1 : ℝ) * (N * C₁)) * (N ^ (p - 1) * (N * C₂))))) fun k _ => ?_).trans_eq ?_
        · rw [lintegral_finsetSum _ fun l _ => hm' k l]
          refine (Finset.sum_le_card_nsmul _ _ _ fun l hl =>
            hcross k l (Finset.mem_filter.1 hl).2.1 (Finset.mem_filter.1 hl).2.2).trans ?_
          rw [nsmul_eq_mul, ← hcardI]
          gcongr
          exact Finset.card_le_univ _
        · rw [Finset.card_univ, nsmul_eq_mul, hcardI]

end MatrixChaos.Spectra
