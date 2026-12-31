module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.hausdorffDim
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.Addresses.Measure
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Oscillation.Window.Geometry

/-! # The dimension of the points of a homogeneous tree of cells (Lemma 9.11, (a))

Source: `sections/09-thin.tex:129`. Let `𝒯_g` be finite sets of cells of scale `r - gM` such that each
cell of `𝒯_g` contains exactly `B` cells of `𝒯_{g+1}`, and each cell of `𝒯_{g+1}` lies in a cell of
`𝒯_g`. The address measure which gives the mass `B^{-g}` to each cell of `𝒯_g` satisfies
`π(B(x, ρ)) ≤ C ρ^s`, `s = log B/(M log 3)`, and the mass distribution principle gives the lower bound
`s` for the Hausdorff dimension of the set of the points which lie in the closed cells of all
generations. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling IntermittentField MatrixChaos MatrixChaos.Spectra.Addresses
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- The closed set of the points of a tree. -/
@[expose] def treeSet (r : ℤ) (M : ℕ) (Tr : ℕ → Finset (Fin d → ℤ)) : Set (Vec d) :=
  ⋂ g : ℕ, ⋃ y ∈ Tr g, closure (cube (latticePt (r - g * M) y) (r - g * M))

theorem isClosed_treeSet (r : ℤ) (M : ℕ) (Tr : ℕ → Finset (Fin d → ℤ)) : IsClosed (treeSet r M Tr) :=
  isClosed_iInter fun g ↦ (Tr g).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure

/-- Two cells of one scale which contain a common cell are the same. -/
theorem parent_unique {n m : ℤ} {y y' v : Fin d → ℤ} (h : cube (latticePt n v) n ⊆ cube (latticePt m y) m)
    (h' : cube (latticePt n v) n ⊆ cube (latticePt m y') m) : y = y' :=
  Cells.index_eq_of_mem_closure (subset_closure (h (Cells.latticePt_mem_cube n v)))
    (h' (Cells.latticePt_mem_cube n v))

/-- The enumeration of the children. -/
theorem exists_children {r : ℤ} {M B : ℕ} {Tr : ℕ → Finset (Fin d → ℤ)} (g : ℕ)
    (hchild : ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧ cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
      cube (latticePt (r - g * M) y) (r - g * M)}.ncard = B)
    (hpar : ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g, cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
      cube (latticePt (r - g * M) y) (r - g * M)) :
    ∃ e : {y // y ∈ Tr g} × Fin B ≃ {y // y ∈ Tr (g + 1)}, ∀ i j,
      cube (latticePt (r - (g + 1) * M) (e (i, j)).1) (r - (g + 1) * M) ⊆
        cube (latticePt (r - g * M) i.1) (r - g * M) := by
  classical
  choose p hp hsub using hpar
  let P (y' : {y // y ∈ Tr (g + 1)}) : {y // y ∈ Tr g} := ⟨p y'.1 y'.2, hp y'.1 y'.2⟩
  have hc (i : {y // y ∈ Tr g}) : Fintype.card {y' // P y' = i} = B := by
    rw [← hchild i.1 i.2, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun y' ↦ ⟨y'.1.1, y'.1.2, ?_⟩, fun y' ↦ ⟨⟨y'.1, y'.2.1⟩, Subtype.ext ?_⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have h := hsub y'.1.1 y'.1.2
      rwa [show p y'.1.1 y'.1.2 = i.1 from congrArg Subtype.val y'.2] at h
    · exact parent_unique (hsub y'.1 y'.2.1) y'.2.2
  let e : {y // y ∈ Tr g} × Fin B ≃ {y // y ∈ Tr (g + 1)} :=
    (Equiv.sigmaEquivProd _ _).symm.trans ((Equiv.sigmaCongrRight fun i ↦
      (Fintype.equivFinOfCardEq (hc i)).symm).trans (Equiv.sigmaFiberEquiv P))
  refine ⟨e, fun i j ↦ ?_⟩
  have h : P (e (i, j)) = i := ((Fintype.equivFinOfCardEq (hc i)).symm j).2
  have h' := hsub (e (i, j)).1 (e (i, j)).2
  rwa [show p (e (i, j)).1 (e (i, j)).2 = i.1 from congrArg Subtype.val h] at h'

/-- The exponent `log B / (M log 3)` of a tree with `B` children `M` scales below. -/
theorem branching_exponent {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B) :
    0 ≤ Real.log B / (M * Real.log 3) ∧ (3 : ℝ) ^ (M * (Real.log B / (M * Real.log 3))) = B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hB)) (by positivity), ?_⟩
  rw [← Real.exp_log hB0, Real.rpow_def_of_pos (by norm_num), Real.log_exp]
  congr 1
  field_simp

/-- **The mass distribution on a tree.** -/
theorem le_hausdorffDim_treeSet {r : ℤ} {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B) {zR : Fin d → ℤ}
    {Tr : ℕ → Finset (Fin d → ℤ)} (h0 : Tr 0 = {zR})
    (hchild : ∀ g : ℕ, ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆
        cube (latticePt (r - g * M) y) (r - g * M)}.ncard = B)
    (hpar : ∀ g : ℕ, ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
      cube (latticePt (r - (g + 1) * M) y') (r - (g + 1) * M) ⊆ cube (latticePt (r - g * M) y) (r - g * M)) :
    ((Real.log B / (M * Real.log 3) : ℝ) : EReal) ≤ hausdorffDim (treeSet r M Tr) := by
  classical
  have : NeZero B := ⟨by omega⟩
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨hs0, hBs⟩ := branching_exponent hM hB
  set s := Real.log B / (M * Real.log 3) with hs
  let ι (g : ℕ) := {y // y ∈ Tr g}
  let : Unique (ι 0) := ⟨⟨⟨zR, by simp [h0]⟩⟩, fun y ↦ Subtype.ext (by simpa [h0] using y.2)⟩
  choose e he using fun g ↦ exists_children (r := r) (M := M) g (hchild g) (hpar g)
  let mass (g : ℕ) (_ : ι g) : ℝ≥0 := ((B : ℝ≥0)⁻¹) ^ g
  have hBn : (B : ℝ≥0) ≠ 0 := by exact_mod_cast hB0.ne'
  have hcons (g : ℕ) (i : ι g) : ∑ j : Fin B, mass (g + 1) (e g (i, j)) = mass g i := by
    simp only [mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']
    rw [mul_inv_cancel_left₀ hBn]
  let n (g : ℕ) : ℤ := r - g * M
  let c (g : ℕ) (y : ι g) : Vec d := latticePt (n g) y.1
  let cell (g : ℕ) (y : ι g) : Set (Vec d) := closure (cube (latticePt (n g) y.1) (n g))
  have hn (g : ℕ) : (3 : ℝ) ^ n g = 3 ^ r * ((3 : ℝ)⁻¹ ^ M) ^ g := by
    rw [zpow_sub₀ (by norm_num), ← pow_mul, inv_pow, div_eq_mul_inv, mul_comm M g, ← zpow_natCast]
    push_cast
    rfl
  have hq0 : (0 : ℝ) < (3 : ℝ)⁻¹ ^ M := by positivity
  have hq1 : (3 : ℝ)⁻¹ ^ M < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hspec := tendsto_addressPoint_and_mem (consistent := hcons) (center := c) (cell := cell)
    (diam := fun g ↦ (3 : ℝ) ^ n g) (fun _ _ ↦ isClosed_closure)
    (fun g i j ↦ closure_mono (by simpa only [n, Nat.cast_add, Nat.cast_one] using he g i j))
    (fun g i ↦ subset_closure (Cells.latticePt_mem_cube _ _))
    (fun g i x hx y hy ↦ Metric.mem_closedBall.1 (Cells.closure_cube_subset_closedBall hy hx))
    (by
      simp only [hn]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul ((3 : ℝ) ^ r))
  have hmeas := measurable_addressPoint (consistent := hcons) (center := c) fun t ↦ (hspec t).1
  set π := addressMeasure hcons c with hπ
  -- the mass of a ball
  have hball (g : ℕ) (x : Vec d) : π (cube x (n g)) ≤ 2 ^ d * ((B : ℝ≥0)⁻¹ ^ g : ℝ≥0) := by
    let J : Finset (ι g) := Finset.univ.filter fun y ↦ (cube (latticePt (n g) y.1) (n g) ∩ cube x (n g)).Nonempty
    have h1 := addressMeasure_le_sum hmeas (S := cube x (n g)) (cube_isDomain x _).1.measurableSet J fun t ht ↦ by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 ((hspec t).2 g) _ (cube_isDomain x _).1 ht
      exact ⟨y, hy', hy⟩
    refine h1.trans ?_
    simp only [mass, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul' ?_ le_rfl
    have h2 : J.card ≤ 2 ^ d := by
      have hf := Oscillation.Window.finite_neighbours x (n g)
      rw [← Finset.card_image_of_injective J Subtype.val_injective, ← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard (fun y hy ↦ ?_) hf.1).trans hf.2
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact (Finset.mem_filter.1 hz).2
    exact_mod_cast h2
  -- the measure with the constant one
  let C : ℝ := 2 ^ d * (3 : ℝ) ^ ((M - r : ℝ) * s) * 2 ^ s
  have hC : 0 < C := by positivity
  have hpow (g : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (h : (3 : ℝ) ^ n (g + 1) ≤ 2 * ρ) :
      (2 : ℝ) ^ d * ((B : ℝ)⁻¹) ^ g ≤ C * ρ ^ s := by
    have h1 : ((B : ℝ)⁻¹) ^ g = (3 : ℝ) ^ ((M - r : ℝ) * s) * ((3 : ℝ) ^ n (g + 1)) ^ s := by
      rw [← hBs, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      simp only [n]
      push_cast
      ring
    have h2 := Real.rpow_le_rpow (by positivity) h hs0
    rw [Real.mul_rpow zero_le_two hρ.le] at h2
    rw [h1, show C * ρ ^ s = 2 ^ d * ((3 : ℝ) ^ ((M - r : ℝ) * s) * (2 ^ s * ρ ^ s)) by simp only [C]; ring]
    gcongr
  have hpos : 0 < ((ENNReal.ofReal C)⁻¹ • π) (treeSet r M Tr) := by
    have h1 : π (treeSet r M Tr) = 1 := by
      rw [hπ, addressMeasure_apply hmeas (isClosed_treeSet r M Tr).measurableSet]
      have h2 : addressPoint hcons c ⁻¹' treeSet r M Tr = Set.univ := Set.eq_univ_of_forall fun t ↦
        Set.mem_iInter.2 fun g ↦ Set.mem_biUnion (Finset.mem_coe.2 (addressIndex hcons g t).2) ((hspec t).2 g)
      rw [h2, addressVolume_univ]
      simp [mass]
    rw [Measure.smul_apply, h1, smul_eq_mul, mul_one]
    exact ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
  refine le_hausdorffDim_of_ballMass_le (isClosed_treeSet r M Tr).measurableSet hpos hs0
    (ρ := 3 ^ r / 2) (by positivity) fun x _ ρ hρ ↦ ?_
  obtain ⟨g, h1, h2⟩ := exists_nat_pow_near_of_lt_one (x := 2 * ρ / 3 ^ r) (by have := hρ.1; positivity)
    (by rw [div_le_one (by positivity)]; linarith [hρ.2]) hq0 hq1
  rw [lt_div_iff₀ (by positivity), mul_comm, ← hn] at h1
  rw [div_le_iff₀ (by positivity), mul_comm (((3 : ℝ)⁻¹ ^ M) ^ g), ← hn] at h2
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_rpow_of_pos hρ.1, ← ENNReal.ofReal_mul hC.le]
  have hsub : Metric.ball x ρ ⊆ cube x (n g) := by
    rw [Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball (by linarith)
  refine (measure_mono hsub).trans ((hball g x).trans ((le_of_eq ?_).trans
    (ENNReal.ofReal_le_ofReal (hpow g hρ.1 h1.le))))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_coe_nnreal]
  push_cast
  rfl

end ScalarMultifractal.Thin.Trees
