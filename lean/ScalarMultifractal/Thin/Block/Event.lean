module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import IntermittentField.Variance.Main.Cells
public import ScalarMultifractal.Thin.Block.CellTests
public import ScalarMultifractal.Thin.Block.TileProb
import AnomalousScaling.Root.Defs.Expansion
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Exponents.Quenched.Cells
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.Thin.Block.Geometry
import ScalarMultifractal.Thin.Block.Locality

/-! # The event of one block (Lemma 9.6)

Source: `sections/09-thin.tex:78`. The event `𝖡(I)` of the block `I = x + □_r` with the cells of
scale `s`: (i) the averages over the tiles of the cutoffs to the two bands are at least `q`, for all
slope families of a finite net; (ii) for at most `βn'` cells the energy tensor is not close to that of
the tile; (iii) at most `βn'` cells fail the tests with the cutoff `r + 2`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The energy tensor `𝕐^{(W_I)}` of the cell `y` of scale `n` of the block `I = x + □_r`. -/
@[expose] noncomputable def cellTensor (M : ABKModel d) (x : Vec d) (r n : ℤ) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Mat d :=
  windowEnergyTensor M x (r + 2) (cube (x + latticePt n y) n) ω

/-- The energy tensor of the tile of scale `s + b + 3` which contains the cell `y` of scale `s`. -/
@[expose] noncomputable def tileTensor (M : ABKModel d) (x : Vec d) (r s : ℤ) (b : ℕ)
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) : Mat d :=
  windowEnergyTensor M x (r + 2) (cube (x + latticePt s
    (SecondOrder.soCentre s (s + (b + 3 : ℕ) + 2) y)) (s + (b + 3 : ℕ))) ω

open Classical in
/-- **The event `𝖡(I)`** of the block `I = x + □_r`. -/
@[expose] def blockEvent (M : ABKModel d) (γ : ℝ) (b : ℕ) (t θ L B q w β : ℝ) (X : Finset ℝ)
    (N : Finset (ι → Vec d)) (x : Vec d) (r s : ℤ) : Set (ℤ → ShellField d) :=
  {ω | (∀ S ∈ N, ∀ σ ∈ X, q * (cellFin d (s + (b + 3 : ℕ)) r).card ≤
      ∑ c ∈ cellFin d (s + (b + 3 : ℕ)) r,
        bandCut σ θ L B S (cellTensor M x r (s + (b + 3 : ℕ)) c ω)) ∧
    (((cellFin d s r).filter fun y ↦ w < MatrixChaos.frobNorm
      (cellTensor M x r s y ω - tileTensor M x r s b y ω)).card : ℝ) ≤ β * (cellFin d s r).card ∧
    (((cellFin d s r).filter fun y ↦
      ¬CellTests γ M b t (x + latticePt s y) s (r + 2) ω).card : ℝ) ≤ β * (cellFin d s r).card}

/-- A count of events is measurable. -/
theorem measurableSet_card_filter_le {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {A : α → Set Ω} [∀ ω, DecidablePred fun y ↦ ω ∈ A y] (hA : ∀ y ∈ s, MeasurableSet (A y)) (c : ℝ) :
    MeasurableSet {ω | ((s.filter fun y ↦ ω ∈ A y).card : ℝ) ≤ c} :=
  measurableSet_le (measurable_from_nat.comp (One.measurable_card_filter s hA)) measurable_const

private theorem continuous_frobNorm : Continuous fun Y : Mat d ↦ MatrixChaos.frobNorm Y := by
  simpa only [Real.rpow_one] using MatrixChaos.continuous_frobNorm_rpow (d := d) zero_le_one

/-- The tile of a cell of the block is a cell of the block. -/
theorem tileTensor_eq (M : ABKModel d) (x : Vec d) {r s : ℤ} {b : ℕ} {c a : Fin d → ℤ}
    (ha : a ∈ cellIndex d s (s + (b + 3 : ℕ))) (ω : ℤ → ShellField d) :
    tileTensor M x r s b (crvar2Fine s (s + (b + 3 : ℕ)) c a) ω =
      cellTensor M x r (s + (b + 3 : ℕ)) c ω := by
  rw [tileTensor, latticePt_soCentre_fine (by omega) c ha, cellTensor]

/-- **Locality of `𝖡(I)`.** The event depends on the shells of the scales at most `r + 2` on the
closure of `W_I = x + □_{r+2}`. -/
theorem measurableSet_blockEvent (M : ABKModel d) (γ : ℝ) (b : ℕ) (t θ L B q w β : ℝ)
    (X : Finset ℝ) (N : Finset (ι → Vec d)) (x : Vec d) {r s : ℤ} (hs : s + (b + 3 : ℕ) ≤ r)
    {U : Set (Vec d)} (hU : closure (cube x (r + 2)) ⊆ U) :
    MeasurableSet[sigmaLE M (r + 2) U] (blockEvent M γ b t θ L B q w β X N x r s) := by
  classical
  have hcell {n : ℤ} (hn : n ≤ r) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n r) :
      Measurable[sigmaLE M (r + 2) U] fun ω ↦ cellTensor M x r n y ω :=
    measurable_windowEnergyTensor_sigmaLE M x (r + 2)
      (cube_cell_subset x (by omega) (IntermittentField.quenched_cellIndex_mono (by omega) hy)) hU
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (r + 2) U
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · have h : {ω : ℤ → ShellField d | ∀ S ∈ N, ∀ σ ∈ X, q * (cellFin d (s + (b + 3 : ℕ)) r).card ≤
        ∑ c ∈ cellFin d (s + (b + 3 : ℕ)) r,
          bandCut σ θ L B S (cellTensor M x r (s + (b + 3 : ℕ)) c ω)} =
        ⋂ S ∈ N, ⋂ σ ∈ X, {ω | q * (cellFin d (s + (b + 3 : ℕ)) r).card ≤
          ∑ c ∈ cellFin d (s + (b + 3 : ℕ)) r,
            bandCut σ θ L B S (cellTensor M x r (s + (b + 3 : ℕ)) c ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change MeasurableSet {ω : ℤ → ShellField d | _}
    rw [h]
    refine Finset.measurableSet_biInter _ fun S _ ↦ Finset.measurableSet_biInter _ fun σ _ ↦
      measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun c hc ↦ ?_)
    exact (continuous_bandCut σ θ L B S).measurable.comp (hcell hs (mem_cellFin.1 hc))
  · refine measurableSet_card_filter_le _ (A := fun y ↦ {ω : ℤ → ShellField d |
      w < MatrixChaos.frobNorm (cellTensor M x r s y ω - tileTensor M x r s b y ω)}) (fun y hy ↦ ?_) _
    obtain ⟨c, hc, a, ha, rfl⟩ := exists_fine (k := s + (b + 3 : ℕ)) (by omega) hs (mem_cellFin.1 hy)
    simp only [tileTensor_eq M x ha]
    refine measurableSet_lt measurable_const (continuous_frobNorm.measurable.comp ?_)
    exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((hcell (by omega) (mem_cellFin.1 hy)).eval.eval).sub ((hcell hs hc).eval.eval)
  · refine measurableSet_card_filter_le _ (A := fun y ↦ {ω : ℤ → ShellField d |
      ¬CellTests γ M b t (x + latticePt s y) s (r + 2) ω}) (fun y hy ↦ ?_) _
    exact (measurableSet_cellTests γ M b t (x + latticePt s y) (by omega)
      ((closure_mono (cube_middle_subset x (m := r) (by omega) (by omega)
        (mem_cellFin.1 hy))).trans hU)).compl

/-- A bound for each of finitely many indices gives a common bound. -/
theorem exists_common_pos {α : Type*} (s : Finset α) {p : α → ℝ → Prop}
    (h : ∀ a ∈ s, ∃ δ : ℝ, 0 < δ ∧ ∀ δ', 0 < δ' → δ' ≤ δ → p a δ') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ δ', 0 < δ' → δ' ≤ δ → p a δ' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih fun a ha ↦ h a (Finset.mem_insert_of_mem ha)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a' ha' δ' h0 h' ↦ ?_⟩
    rcases Finset.mem_insert.1 ha' with rfl | ha'
    · exact h₁ δ' h0 (h'.trans (min_le_left _ _))
    · exact h₂ a' ha' δ' h0 (h'.trans (min_le_right _ _))

/-- The bound (i) for all slope families of the net and both bands. -/
private theorem exists_tile_averages (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    {L : ℝ} (hL : 0 ≤ L) {θ B q : ℝ} (hθL : 0 < θ * L) (hB : 0 < B) (hq : 0 < q) (X : Finset ℝ)
    (N : Finset (ι → Vec d))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : haveI : NeZero d := ⟨by omega⟩
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S ∈ N, ∀ σ ∈ X, ENNReal.ofReal (2 * q) ≤
        P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
          quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ) (M : ABKModel d) (x : Vec d) (n r : ℤ), 0 < γ → γ ≤ δ →
      IsShellModel M γ cstar → IsRotationInvariant M → n ≤ r →
      molecularRatio M.nu γ cstar (n + 2) ≤ δ → |γ * ((r : ℝ) - n) * Real.log 3 - L| ≤ δ →
      M.P.toMeasure {ω | ¬∀ S ∈ N, ∀ σ ∈ X, q * (cellFin d n r).card ≤
        ∑ c ∈ cellFin d n r, bandCut σ θ L B S (cellTensor M x r n c ω)} ≤ ENNReal.ofReal ε := by
  classical
  let n₀ : ℝ := (N ×ˢ X).card + 1
  have hn₀ : 0 < n₀ := by positivity
  have h := exists_common_pos (N ×ˢ X) (p := fun a δ ↦ ∀ (γ : ℝ) (M : ABKModel d) (x : Vec d)
      (n r : ℤ), 0 < γ → γ ≤ δ → IsShellModel M γ cstar → IsRotationInvariant M → n ≤ r →
      molecularRatio M.nu γ cstar (n + 2) ≤ δ → |γ * ((r : ℝ) - n) * Real.log 3 - L| ≤ δ →
      M.P.toMeasure {ω | ∑ y ∈ cellFin d n r, bandCut a.2 θ L B a.1
        (windowEnergyTensor M x (r + 2) (cube (x + latticePt n y) n) ω) <
          2 * q / 2 * (cellFin d n r).card} ≤ ENNReal.ofReal (ε / n₀)) fun a ha ↦ by
    obtain ⟨hS, hσ⟩ := Finset.mem_product.1 ha
    obtain ⟨δ, hδ, H⟩ := exists_tile_average hd hc hL hθL hB a.1 (by positivity : 0 < 2 * q) hG₀
      (hband a.1 hS a.2 hσ) (div_pos hε hn₀)
    exact ⟨δ, hδ, fun δ' _ hδ' γ M x n r h₁ h₂ h₃ h₄ h₅ h₆ h₇ ↦
      H γ M x n r h₁ (h₂.trans hδ') h₃ h₄ h₅ (h₆.trans hδ') (h₇.trans hδ')⟩
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨δ, hδ, fun γ M x n r h₁ h₂ h₃ h₄ h₅ h₆ h₇ ↦ ?_⟩
  refine (measure_mono (t := ⋃ a ∈ N ×ˢ X, {ω | ∑ y ∈ cellFin d n r, bandCut a.2 θ L B a.1
        (windowEnergyTensor M x (r + 2) (cube (x + latticePt n y) n) ω) <
          2 * q / 2 * (cellFin d n r).card}) fun ω hω ↦ ?_).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun a ha ↦
      H a ha δ hδ le_rfl γ M x n r h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans ?_))
  · simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨S, hS, σ, hσ, hω⟩ := hω
    refine Set.mem_iUnion₂.2 ⟨(S, σ), Finset.mem_product.2 ⟨hS, hσ⟩, ?_⟩
    change _ < _
    rwa [mul_div_cancel_left₀ q two_ne_zero]
  · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hn₀, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le

/-- **The probability of `𝖡(I)`.** If each band has probability at least `2q` for the matrix Brownian
motion at height `L`, then `P[𝖡(I)ᶜ] ≤ ε`, uniformly in the law, the block and the viscosity. -/
theorem exists_measure_blockEvent_compl_le (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    {L : ℝ} (hL : 0 < L) {θ B q w β t : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hq : 0 < q) (hw : 0 < w)
    (hβ : 0 < β) (ht : 0 < t) (b : ℕ) (X : Finset ℝ) (N : Finset (ι → Vec d))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : haveI : NeZero d := ⟨by omega⟩
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S ∈ N, ∀ σ ∈ X, ENNReal.ofReal (2 * q) ≤
        P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
          quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ : ℝ) (M : ABKModel d) (x : Vec d) (r : ℤ) (M' : ℕ), 0 < γ → γ ≤ δ →
      IsShellModel M γ cstar → IsRotationInvariant M → |γ * M' * Real.log 3 - L| ≤ δ →
      molecularRatio M.nu γ cstar (r - M' + 2) ≤ δ →
      b + 3 ≤ M' ∧
      M.P.toMeasure (blockEvent M γ b t θ L B q w β X N x r (r - M'))ᶜ ≤ ENNReal.ofReal ε := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_tile_averages hd hc hL.le (mul_pos hθ hL) hB hq X N hG₀ hband
    (by positivity : 0 < ε / 3)
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_tile_comparison hd hc hL.le (b + 3) hw hβ (by positivity : 0 < ε / 3)
  obtain ⟨δ₃, hδ₃, H₃⟩ := exists_measure_not_cellTests_le d hd cstar hc.1 b ht
    (by positivity : 0 < ε / 3 * β)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let κ : ℝ := ((b + 3 : ℕ) : ℝ) * Real.log 3
  have hκ : 0 < κ := by positivity
  let δ : ℝ := min (min (δ₁ / 2) (min δ₂ δ₃)) (min (L / 2) (min (δ₁ / 2 / κ) (L / 2 / κ)))
  have e₁ : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : δ ≤ δ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₃ : δ ≤ δ₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e₄ : δ ≤ L / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e₅ : δ ≤ δ₁ / 2 / κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₆ : δ ≤ L / 2 / κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, by positivity, fun γ M x r M' hγ hγδ hM hR hH hρ ↦ ?_⟩
  have hM' : b + 3 ≤ M' := by
    have h₁ := (le_div_iff₀ hκ).1 (hγδ.trans e₆)
    have h₂ := (abs_le.1 (hH.trans e₄)).1
    have h₃ : ((b + 3 : ℕ) : ℝ) * (γ * Real.log 3) ≤ M' * (γ * Real.log 3) := by
      have : γ * κ = ((b + 3 : ℕ) : ℝ) * (γ * Real.log 3) := by ring
      linarith only [h₁, h₂, this]
    exact_mod_cast le_of_mul_le_mul_right h₃ (by positivity)
  refine ⟨hM', ?_⟩
  have hs : r - M' + (b + 3 : ℕ) ≤ r := by omega
  have p₁ := H₁ γ M x (r - M' + (b + 3 : ℕ)) r hγ (hγδ.trans (e₁.trans (half_le_self hδ₁.le))) hM hR hs
    ((Corollaries.LLN.molecularRatio_anti hγ hc.1 (by omega)).trans
      (hρ.trans (e₁.trans (half_le_self hδ₁.le)))) (by
      have h₁ := (le_div_iff₀ hκ).1 (hγδ.trans e₅)
      have h₂ : γ * ((r : ℝ) - ((r - M' + (b + 3 : ℕ) : ℤ) : ℝ)) * Real.log 3 - L =
          (γ * M' * Real.log 3 - L) - γ * κ := by
        simp only [κ]; push_cast; ring
      rw [h₂]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (mul_pos hγ hκ)]
      linarith only [hH.trans e₁, h₁])
  have p₂ := H₂ γ M x (r - M') r hγ (hγδ.trans e₂) hM hR hs (hρ.trans e₂) (by
    push_cast; rw [sub_sub_cancel]; exact hH.trans e₂)
  have hn' : ∀ y ∈ cellFin d (r - M') r, NullMeasurableSet
      {ω | ¬CellTests γ M b t (x + latticePt (r - M') y) (r - M') (r + 2) ω} M.P.toMeasure :=
    fun y _ ↦ nullMeasurableSet_of_sigmaLE M (measurableSet_cellTests γ M b t
      (x + latticePt (r - M') y) (by omega) (Set.subset_univ _)).compl
  have p₃ := measure_card_filter_gt_le (cellFin d (r - M') r) hn' hβ fun y _ ↦
    H₃ γ M hM hR (hγδ.trans e₃) (x + latticePt (r - M') y) (r - M') (r + 2) (by omega)
  rw [mul_div_cancel_right₀ _ hβ.ne'] at p₃
  have hsplit : ENNReal.ofReal ε =
      ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hsplit]
  refine le_trans (measure_mono fun ω hω ↦ ?_) ((measure_union_le _ _).trans (add_le_add p₁
    ((measure_union_le _ _).trans (add_le_add p₂ p₃))))
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  exact hω ⟨not_not.1 hcon.1, not_lt.1 hcon.2.1, not_lt.1 hcon.2.2⟩

end ScalarMultifractal.Thin.Block
