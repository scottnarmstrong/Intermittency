module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Genealogy.Descent.Average
import MatrixChaos.Noise.Moments3.Step
import QuenchedIntermittency.Lower.Ninth.Real
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Pressure.Almost.CellFamily
import ScalarMultifractal.Pressure.Almost.PowerAverage
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Moment

/-!
# The limits of Theorem 3.6(b) for one realization

Step 3 of the proof of Theorem 3.6(b) of *The multifractal structure* (`sections/06-pressure.tex:168`), for one
realization: `B n c` stands for the cell matrix `𝔹_Q` of the cell `Q = c + □_n`, and `A` for the energy measure
`M_γ(ω)`. The premises are the bounds of Steps 1 and 2 at a dense set of orders, for `A_*` (upper bounds) and for the
cube `U` (lower bound), and the inequality (e.pr.energy); the conclusions are the limits on `U` at all orders.
-/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Almost

variable {d : ℕ}

/-- A constant factor is absorbed by an exponential. -/
private theorem eventually_const_mul_rpow_le {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (C y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, C * (3 : ℝ) ^ ((y + ε / 2) * N i) ≤ (3 : ℝ) ^ ((y + ε) * N i) := by
  have h : Tendsto (fun i ↦ (3 : ℝ) ^ (ε / 2 * N i)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp (hN.const_mul_atTop (half_pos hε))
  filter_upwards [h.eventually_ge_atTop C] with i hi
  calc _ ≤ (3 : ℝ) ^ (ε / 2 * N i) * (3 : ℝ) ^ ((y + ε / 2) * N i) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- The polynomial factor of (e.pr.energy) is absorbed by an exponential. -/
theorem eventually_poly_mul_rpow_le (C γ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * N) ≤ (3 : ℝ) ^ ((γ + β) * N) := by
  have h := ((Ninth.tendsto_poly_mul_rpow hβ).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds one_pos)] with N hN
  have h3 : (0 : ℝ) < 3 ^ (β * N) := by positivity
  rw [Function.comp_apply, Real.rpow_neg (by norm_num), ← mul_assoc, ← div_eq_mul_inv, div_le_one h3] at hN
  calc _ ≤ (3 : ℝ) ^ (β * N) * (3 : ℝ) ^ (γ * N) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- A set charged by `τ` is charged by `μ_{e_a}` for some coordinate direction, and `μ_ξ ≤ τ`. -/
private theorem exists_direction {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) {U : Set (Vec d)} (hU : MeasurableSet U)
    (hpos : 0 < energyMeasureOf s A hA U) :
    ∃ ξ : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, 0 < vecDot ξ.1 (matVecMul (A U) ξ.1) ∧
      ∀ E, MeasurableSet E → energyCellMass (some ξ) A E ≤ energyCellMass s A E := by
  rw [energyMeasureOf_apply s hA hU] at hpos
  cases s with
  | some ξ => exact ⟨ξ, ENNReal.ofReal_pos.1 hpos, fun _ _ ↦ le_rfl⟩
  | none =>
    have h := Energy.energyCellMass_none_div_rpow_le A U 1 one_pos
    simp only [div_one, ENNReal.rpow_one] at h
    have h2 : ∑ a : Fin d, energyCellMass (some ⟨Pi.single a 1, IntermittentField.bkrem_vecNorm_single a⟩) A U ≠ 0 :=
      fun h0 ↦ hpos.not_ge (h.trans_eq (by rw [h0, mul_zero]))
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    exact ⟨_, ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 ha), fun E hE ↦
      ENNReal.ofReal_le_ofReal (Zero.qizero_quad_bounds (hA E hE) (IntermittentField.bkrem_vecNorm_single a)).2⟩

/-- **The limits on one cube `U ⊆ A_*` for one realization** (Theorem 3.6(b), Step 3). `x` is the exponent, continuous on
the interval `(a, b)` of orders, and `D` a dense set of orders. The cells of `U` have the scales `-N i → -∞`. -/
theorem tendsto_on_cube {A : VectorMeasure (Vec d) (Mat d)} {B : ℤ → Vec d → Mat d} {x : ℝ → ℝ} {D : Set ℝ} {γ a b : ℝ}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hD : Dense D) (ha : 0 < a) (hx : ContinuousOn x (Set.Ioo a b))
    -- Step 2 on `A_*`, for the Frobenius norm and for the trace
    (hupB : ∀ r ∈ D ∩ Set.Ioo a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
        frobNorm (B (-(N : ℤ)) (latticePt (-(N : ℤ)) y)) ^ r) ≤ ENNReal.ofReal ((3 : ℝ) ^ ((x r + ε) * N)))
    (hupY : ∀ r ∈ D ∩ Set.Ioo a b, ∀ hr : 0 < r / 2, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : -(N : ℤ) ≤ -2,
      cellDensityAvg (energyCellMass none A) (r / 2) hr 0 (-2) (-(N : ℤ)) h ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((x r - γ * (r / 2) + ε) * N)))
    -- (e.pr.energy)
    (hen : ∀ β : ℝ, 0 < β → ∀ᶠ N : ℕ in atTop, ∀ y ∈ cellIndex d (-(N : ℤ)) (-2), ∀ ξ : Vec d,
      Book.Ch02.vecNorm ξ = 1 → vecNormSq (matVecMul (B (-(N : ℤ)) (latticePt (-(N : ℤ)) y)) ξ) ≤ (3 : ℝ) ^ ((γ + β) * N) *
        ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ *
          vecDot ξ (matVecMul (A (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ)))
    {k : ℤ} {z : Fin d → ℤ} (hk : k ≤ -2) (hU : cube (latticePt k z) k ⊆ cube 0 (-2))
    -- Step 1 on `U`
    (hlow : ∀ r ∈ D ∩ Set.Ioo a b, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      0 < vecDot ξ (matVecMul (A (cube (latticePt k z) k)) ξ) → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (3 : ℝ) ^ ((x r - ε) * N) ≤ cellAvg (lowCellsOf (-(N : ℤ)) k z) fun y ↦
          Book.Ch02.vecNorm (matVecMul (B (-(N : ℤ)) (latticePt (-(N : ℤ)) y)) ξ) ^ r)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hNk : ∀ i, -(N i : ℤ) ≤ k) {p : ℝ} (hp : p ∈ Set.Ioo a b) :
    (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → 0 < vecDot ξ (matVecMul (A (cube (latticePt k z) k)) ξ) →
      Tendsto (fun i ↦ ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-(N i : ℤ)) k) fun y ↦
        Book.Ch02.vecNorm (matVecMul (B (-(N i : ℤ)) (latticePt k z + latticePt (-(N i : ℤ)) y)) ξ) ^ p)) *
          (((N i * Real.log 3)⁻¹ : ℝ) : EReal)) atTop (𝓝 (x p : EReal))) ∧
    ∀ (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (hq : 0 < p / 2) (h0 : ∀ i, 0 < N i),
      0 < energyMeasureOf s A hA (cube (latticePt k z) k) →
      Tendsto (fun i ↦ partitionExponent (energyMeasureOf s A hA) (p / 2) (cubeCells z k (-(N i : ℤ)) (hNk i)) (N i)
        (h0 i) hq.ne' (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
        (𝓝 (((d : ℝ) * (p / 2 - 1) - (x p - γ * (p / 2)) : ℝ) : EReal)) := by
  have hNr : Tendsto (fun i ↦ (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hz : cube (latticePt k z) k ⊆ cube (latticePt (-2) 0) (-2) := by rwa [TwoLevel.latticePt_zero]
  have hzero (n : ℤ) (y : Fin d → ℤ) : latticePt (-2) 0 + latticePt n y = latticePt n y := by
    rw [TwoLevel.latticePt_zero, zero_add]
  set K : ℝ := 3 ^ (d * (-2 - k).toNat) with hK
  let G (ξ : Vec d) (n : ℤ) (c : Vec d) : ℝ := Book.Ch02.vecNorm (matVecMul (B n c) ξ)
  have hG (ξ : Vec d) (n : ℤ) (c : Vec d) : 0 ≤ G ξ n c := Book.Ch02.vecNorm_nonneg _
  have hcell {n : ℤ} (hn : n ≤ k) {Q : Set (Vec d)} (hQ : Q ∈ cubeCells z k n hn) :
      ∃ y ∈ cellIndex d n (-2), cube (latticePt n y) n = Q := by
    obtain ⟨y, hy, rfl⟩ := Cells.mem_cubeCells.1 (Cells.cubeCells_subset hk hn hz hQ)
    exact ⟨y, hy, by rw [hzero]⟩
  -- the bounds of Step 1 and Step 2 for the gradients
  have hlowB (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (hpos : 0 < vecDot ξ (matVecMul (A (cube (latticePt k z) k)) ξ))
      (r) (hr : r ∈ D ∩ Set.Ioo a b) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ ((x r - ε) * N i)) ≤
        powerAvg (cubeCells z k (-(N i : ℤ)) (hNk i)) (cellFun (-(N i : ℤ)) (G ξ (-(N i : ℤ)))) r := by
    filter_upwards [hN.eventually (hlow r hr ξ hξ hpos ε hε)] with i hi
    rw [powerAvg_cellFun_lowCellsOf z k _ (hNk i) (hG ξ _) (ha.trans hr.2.1).le]
    exact ENNReal.ofReal_le_ofReal hi
  have hupB' (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (r) (hr : r ∈ D ∩ Set.Ioo a b) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, powerAvg (cubeCells z k (-(N i : ℤ)) (hNk i)) (cellFun (-(N i : ℤ)) (G ξ (-(N i : ℤ)))) r ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((x r + ε) * N i)) := by
    have hr0 : 0 ≤ r := (ha.trans hr.2.1).le
    filter_upwards [hN.eventually (hupB r hr (ε / 2) (half_pos hε)), eventually_const_mul_rpow_le hNr K (x r) hε] with i h1 h2
    refine (powerAvg_cubeCells_le hk (hNk i) hz _ r).trans
      (le_trans (mul_le_mul' le_rfl ?_) ((ENNReal.ofReal_mul (by positivity)).symm.trans_le (ENNReal.ofReal_le_ofReal h2)))
    rw [powerAvg_cellFun 0 (-2) _ ((hNk i).trans hk) (hG ξ _) hr0]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
    simp only [hzero]
    refine IntermittentField.gndesc_cellAvg_mono (finite_cellIndex d _ _) fun y ↦
      Real.rpow_le_rpow (hG _ _ _) ?_ hr0
    simpa only [matTranspose, Matrix.transpose_transpose, Noise.noise_frobNorm_transpose] using
      IntermittentField.exconv_vecNorm_transpose_le_frobNorm
        (matTranspose (B (-(N i : ℤ)) (latticePt (-(N i : ℤ)) y))) hξ
  refine ⟨fun ξ hξ hpos ↦ ?_, fun s hq h0 hpos ↦ tendsto_partitionExponent hq z k hN h0 hNk ?_⟩
  · refine (tendsto_log_powerAvg_of_dense hNr (fun i Q hQ ↦ ?_) hD ha.le hx (hupB' ξ hξ) (hlowB ξ hξ hpos) hp).congr
      fun i ↦ ?_
    · obtain ⟨y, -, rfl⟩ := hcell (hNk i) hQ
      rw [cellFun_cube]
      exact ENNReal.ofReal_lt_top
    · rw [powerAvg_cellFun z k _ (hNk i) (hG ξ _) (ha.trans hp.1).le]
  · -- the energy, in the order `q = p / 2`
    obtain ⟨ξ, hξpos, hξle⟩ := exists_direction hA s (measurableSet_cube _ _) hpos
    simp only [Cells.cellDensityAvg_energyMeasureOf]
    have hdouble {q : ℝ} (hq : q ∈ {q | 2 * q ∈ D} ∩ Set.Ioo (a / 2) (b / 2)) : 2 * q ∈ D ∩ Set.Ioo a b :=
      ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hlim := tendsto_log_powerAvg_of_dense (N := fun i ↦ (N i : ℝ)) (g := fun q ↦ x (2 * q) - γ * q)
      (D := {q | 2 * q ∈ D}) (a := a / 2) (b := b / 2) (p := p / 2)
      (s := fun i ↦ cubeCells z k (-(N i : ℤ)) (hNk i)) (f := fun _ Q ↦ energyCellMass s A Q / volume Q)
      hNr (fun i Q hQ ↦ ?_) ?_ (half_pos ha).le ?_ (fun q hq ε hε ↦ ?_) (fun q hq ε hε ↦ ?_)
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · rw [mul_div_cancel₀ p two_ne_zero] at hlim
      exact hlim
    · obtain ⟨y, -, rfl⟩ := hcell (hNk i) hQ
      refine ENNReal.div_lt_top ?_ (volume_cube_pos _ _).ne'
      cases s <;> exact ENNReal.ofReal_ne_top
    · exact hD.preimage (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap
    · refine (hx.comp (by fun_prop) fun q hq ↦ ?_).sub (by fun_prop)
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    · have hq0 : 0 < q := (half_pos ha).trans hq.2.1
      have h2q : 2 * q / 2 = q := by ring
      filter_upwards [hN.eventually (hupY _ (hdouble hq) (by linarith) (ε / 2) (half_pos hε)),
        eventually_const_mul_rpow_le hNr K (x (2 * q) - γ * q) hε] with i h1 h2
      have h1 := h1 ((hNk i).trans hk)
      simp only [h2q] at h1
      refine (powerAvg_mono (g := fun Q ↦ energyCellMass none A Q / volume Q) (fun Q hQ ↦ ?_) hq0.le).trans
        ((powerAvg_cubeCells_le hk (hNk i) hz _ q).trans ((mul_le_mul' le_rfl h1).trans
          ((ENNReal.ofReal_mul (by positivity)).symm.trans_le (ENNReal.ofReal_le_ofReal h2))))
      refine ENNReal.div_le_div_right ?_ _
      cases s with
      | none => exact le_rfl
      | some ξ' =>
        exact ENNReal.ofReal_le_ofReal
          (Zero.qizero_quad_bounds (hA Q (cubeCells_measurableSet _ _ _ _ Q hQ)) ξ'.2).2
    · have hq0 : 0 < q := (half_pos ha).trans hq.2.1
      have hβ : 0 < ε / (2 * q) := by positivity
      filter_upwards [hN.eventually (hen _ hβ), hlowB ξ.1 ξ.2 hξpos _ (hdouble hq) (ε / 2) (half_pos hε)] with i h1 h2
      have h3 := rpow_mul_powerAvg_two_mul_le (s := cubeCells z k (-(N i : ℤ)) (hNk i))
        (f := cellFun (-(N i : ℤ)) (G ξ.1 (-(N i : ℤ)))) (g := fun Q ↦ energyCellMass s A Q / volume Q)
        (c := ENNReal.ofReal ((3 : ℝ) ^ (-((γ + ε / (2 * q)) * N i)))) hq0.le fun Q hQ ↦ ?_
      · refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)) h3
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        field_simp
        ring
      · refine le_trans ?_ (ENNReal.div_le_div_right (hξle Q (cubeCells_measurableSet _ _ _ _ Q hQ)) _)
        obtain ⟨y, hy, rfl⟩ := hcell (hNk i) hQ
        rw [cellFun_cube, Energy.energyCellMass_div_volume, ENNReal.ofReal_rpow_of_nonneg (hG _ _ _) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity), Real.rpow_two]
        exact (Book.Ch02.vecNorm_sq_eq_vecNormSq _).trans_le (h1 y hy ξ.1 ξ.2)

end ScalarMultifractal.Pressure.Almost
