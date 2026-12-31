module

public import IntermittentField.Exponents.Second.Cell
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Zero.Comparison.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Conventions.Ratio
import IntermittentField.Exponents.Projections.Tail
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Zero.Comparison.Energy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.BorelCantelli

/-!
# Step 2: first line of (e.ex.as), deterministic, probabilistic and almost sure forms (08:296-299).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 2: the first inequality of (e.ex.as) at positive viscosity (08:297) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

variable {d : ℕ} [NeZero d]

theorem quenched_det_B (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ω : ℤ → ShellField d) (ξ : Vec d) (c : Vec d) (l : ℤ), l ≤ 0 → cube c l ⊆ cube 0 0 → ∀ K : ℝ,
      exjZ M (N := 0) (fun _ ↦ c) l ω ≤ K →
      vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c l) ω) ξ) ≤
        4 * (3 : ℝ) ^ (-(γ * l)) * K ^ 2 * vecDot ξ (matVecMul (energyTensor M 0 (cube c l) ω) ξ) := by
  obtain ⟨γ₁, hγ₁, HR⟩ := exconv_ratio d hd cstar hc
  refine ⟨γ₁, hγ₁, fun γ hγ hle M hM hrot ω ξ c l hl hQD K hZ ↦ ?_⟩
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  have hrat := (HR γ hγ hle M hM hrot 0 l hl).1
  have hγN : (3 : ℝ) ^ (γ * (((0 : ℤ) : ℝ) - (l : ℝ))) = (3 : ℝ) ^ (-(γ * l)) := by
    congr 2; push_cast; ring
  rw [hγN] at hrat
  have hmean := extwo_mean_det M ω ξ hQD (exjZ_ge M (N := 0) (fun _ ↦ c) l ω 0)
  have hy0 := equi_energy_nonneg M 0 l c ξ hQD ω
  have hZ1 := extwo_one_le_exjZ M ω c l
  have hZK : exjZ M (N := 0) (fun _ ↦ c) l ω ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) hZ 2
  have h1 : sigmaBar M l * vecNormSq (matVecMul (cubeMatrix M.nu_pos 0 0 (cube c l) ω) ξ) ≤
      sigmaBar M l * (4 * (3 : ℝ) ^ (-(γ * l)) * K ^ 2 *
        vecDot ξ (matVecMul (energyTensor M 0 (cube c l) ω) ξ)) := by
    refine hmean.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hrat (by positivity :
      0 ≤ 2 * exjZ M (N := 0) (fun _ ↦ c) l ω ^ 2 * vecDot ξ (matVecMul (energyTensor M 0 (cube c l) ω) ξ))
    have h3 : 0 ≤ (3 : ℝ) ^ (-(γ * l)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hZK (mul_nonneg h3 hy0), hσ l, hσ 0]
  exact le_of_mul_le_mul_left h1 (hσ l)

end

section
/-! ### Quenched exponents, Step 2: the first inequality of (e.ex.as) at viscosity `0` (08:296-299) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_tendsto_of_opNorm {ι : Type*} {l : Filter ι} {d : ℕ} {A : ι → Mat d} {A' : Mat d}
    (h : Tendsto (fun i ↦ matrixOperatorNorm (A i - A')) l (𝓝 0)) : Tendsto A l (𝓝 A') := by
  refine tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun i ↦ dist_nonneg) (fun i ↦ ?_) h)
  rw [Real.dist_eq]
  exact abs_entry_le_matrixOperatorNorm (A i - A') a b

theorem quenched_cell_sub {d : ℕ} [NeZero d] (j : ℕ) {y : Fin d → ℤ} (hy : y ∈ cellIndex d (-(j : ℤ)) 0) :
    cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ⊆ cube 0 0 := by
  have := (cube_cellPartition (n := -(j : ℤ)) (k := 0) (by omega) (0 : Vec d)).2.1 y hy
  simpa [latticePt] using this

/-- A sequence `ν_i ↓ 0` along which the energy tensors of all cells `Q ∈ 𝒞_{-j}(D)` converge a.s. to the cell
averages of the energy measure, from their convergence in `L¹`. -/
theorem quenched_cells_seq {d : ℕ} [NeZero d] (M : ABKModel d) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hμ : IsEnergyMeasure M 0 μ) (j : ℕ)
    (H : ∀ y : Fin d → ℤ, cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ⊆ cube 0 0 →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
        (zcomp_errY M 0 μ (-(j : ℤ), y) ν ω ^ (1 : ℝ)) ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) :
    ∃ ν : ℕ → {v : ℝ // 0 < v}, Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ y : cellIndex d (-(j : ℤ)) 0,
        Tendsto (fun i ↦ energyTensor { M with nu := (ν i).1, nu_pos := (ν i).2 } 0
          (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ))) ω) atTop
          (𝓝 ((volume (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ))))) := by
  classical
  set S := cellIndex d (-(j : ℤ)) 0 with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  have hseq : Tendsto (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1), by positivity⟩ : {v : ℝ // 0 < v})) atTop
      (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  set ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩ with hν
  obtain ⟨ns, hns, hY⟩ := quenched_seq_ae (P := M.P.toMeasure) hSf.toFinset
    (e := fun k y ω ↦ if y ∈ S then zcomp_errY M 0 μ (-(j : ℤ), y) (ν k) ω else 0)
    (fun k y ω ↦ by split_ifs; exacts [zcomp_errY_nonneg M 0 μ _ _ ω, le_rfl])
    (fun k y ↦ by
      split_ifs with h
      exacts [zcomp_measurable_errY M 0 μ hμ.2.1 (-(j : ℤ), y) (quenched_cell_sub j h) (ν k), measurable_const])
    (fun y hy ↦ by
      have hyS := hSf.mem_toFinset.1 hy
      have := (H y (quenched_cell_sub j hyS)).comp hseq
      simpa [hyS, Function.comp_def] using this)
  refine ⟨fun i ↦ ν (ns i), hseq.comp hns.tendsto_atTop, hY.mono fun ω hω y ↦ quenched_tendsto_of_opNorm ?_⟩
  have := hω y (hSf.mem_toFinset.2 y.2)
  simpa [y.2, zcomp_errY] using this

/-- Union bound over the cells: a property implied by `Z ≤ K` on all cells of `𝒞_{-j}(D)` fails with probability at
most `|𝒞_{-j}(D)| p`. -/
theorem quenched_union_cells {d : ℕ} [NeZero d] (M : ABKModel d) (j : ℕ) (l : ℤ) {K : ℝ} {p : ℝ≥0∞}
    (hp : ∀ y : Fin d → ℤ, M.P.toMeasure {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-(j : ℤ)) y) l ω} ≤ p)
    {G : (ℤ → ShellField d) → Prop} (hG : ∀ ω, (∀ y : cellIndex d (-(j : ℤ)) 0,
      exjZ M (N := 0) (fun _ ↦ latticePt (-(j : ℤ)) (y : Fin d → ℤ)) l ω ≤ K) → G ω) :
    M.P.toMeasure {ω | ¬ G ω} ≤ ((cellIndex d (-(j : ℤ)) 0).ncard : ℝ≥0∞) * p := by
  have hSf : (cellIndex d (-(j : ℤ)) 0).Finite := finite_cellIndex d _ _
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le hSf.toFinset (fun y ↦
    {ω | K < exjZ M (N := 0) (fun _ ↦ latticePt (-(j : ℤ)) y) l ω})).trans ?_)
  · intro ω hω
    simp only [Set.mem_iUnion]
    by_contra hcon
    push Not at hcon
    exact hω (hG ω fun y ↦ not_lt.1 (hcon y (hSf.mem_toFinset.2 y.2)))
  · refine (Finset.sum_le_card_nsmul _ _ p fun y _ ↦ hp y).trans ?_
    rw [nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hSf]

theorem quenched_prob_B (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (j : ℕ) (t : ℝ), 1 ≤ t →
      M.P.toMeasure {ω | ∃ y ∈ cellIndex d (-(j : ℤ)) 0, ∃ ξ : Vec d,
        4 * (3 : ℝ) ^ (γ * j) * (C * (1 + t) ^ 6) ^ 2 * vecDot ξ (matVecMul
          ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) <
          vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) ξ)} ≤
        ((cellIndex d (-(j : ℤ)) 0).ncard : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-t)) := by
  obtain ⟨C, γt, hC, hγt, HT⟩ := extwo_tail d hd hc.1
  obtain ⟨γ₁, hγ₁, H1⟩ := quenched_det_B d hd cstar hc
  obtain ⟨γ₂, hγ₂, H2⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hc
  obtain ⟨γ₃, hγ₃, H3⟩ := zcomp_tendsto_errY d hd cstar hc
  refine ⟨C, min (min γt γ₁) (min γ₂ γ₃), hC, lt_min (lt_min hγt hγ₁) (lt_min hγ₂ hγ₃),
    fun γ hγ hle M hM hrot μ hμ j t ht ↦ ?_⟩
  classical
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  set P := M.P.toMeasure with hP
  set S := cellIndex d (-(j : ℤ)) 0 with hS
  have hSf : S.Finite := finite_cellIndex d _ _
  obtain ⟨ν, hν, hY⟩ := quenched_cells_seq M μ hμ j fun y hQ ↦
    H3 γ hγ hle4 M hM hrot 0 μ hμ (-(j : ℤ)) y hQ 1 one_pos
  have hB : ∀ᵐ ω ∂P, ∀ y ∈ S, Tendsto (fun i ↦ cubeMatrix (ν i).2 0 0 (cube (latticePt (-(j : ℤ)) y)
      (-(j : ℤ))) ω) atTop (𝓝 (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω)) := by
    rw [ae_ball_iff hSf.countable]
    intro y hy
    exact ((H2 γ hγ hle3 M hM hrot 0 (-(j : ℤ)) y (quenched_cell_sub j hy)).1).mono fun ω h ↦ h.comp hν
  set Mi : ℕ → ABKModel d := fun i ↦ { M with nu := (ν i).1, nu_pos := (ν i).2 } with hMi
  set Kc : ℝ := 4 * (3 : ℝ) ^ (γ * j) * (C * (1 + t) ^ 6) ^ 2 with hKc
  set F : Set (S → Mat d × Mat d) := {x | ∀ (y : S) (ξ : Vec d),
    vecNormSq (matVecMul (x y).1 ξ) ≤ Kc * vecDot ξ (matVecMul (x y).2 ξ)} with hFdef
  have hF : IsClosed F := by
    have : F = ⋂ (y : S) (ξ : Vec d), {x : S → Mat d × Mat d |
        vecNormSq (matVecMul (x y).1 ξ) ≤ Kc * vecDot ξ (matVecMul (x y).2 ξ)} := by
      ext x; simp [hFdef]
    rw [this]
    refine isClosed_iInter fun y ↦ isClosed_iInter fun ξ ↦ isClosed_le ?_ ?_ <;>
      (simp only [vecNormSq, vecDot, matVecMul]; fun_prop)
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun i ↦ (fun y : S ↦ (cubeMatrix (ν i).2 0 0
      (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ))) ω, energyTensor (Mi i) 0 (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ))) ω))) atTop
      (𝓝 (fun y : S ↦ (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ)) ω,
        (volume (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ)))).toReal⁻¹ •
          μ ω (cube (latticePt (-(j : ℤ)) (y : Fin d → ℤ)) (-(j : ℤ)))))) := by
    filter_upwards [hB, hY] with ω hBω hYω
    exact tendsto_pi_nhds.2 fun y ↦ (hBω y y.2).prodMk_nhds (hYω y)
  have key := quenched_closed_limit P hF hconv (δ := ((cellIndex d (-(j : ℤ)) 0).ncard : ℝ≥0∞) *
    ENNReal.ofReal (C * Real.exp (-t))) (Eventually.of_forall fun i ↦
    quenched_union_cells (Mi i) j (-(j : ℤ)) (K := C * (1 + t) ^ 6)
      (fun y ↦ HT γ (Mi i) hM hrot hle1 _ _ (by omega) t ht) fun ω hω y ξ ↦ by
      have := H1 γ hγ hle2 (Mi i) hM hrot ω ξ (latticePt (-(j : ℤ)) y) (-(j : ℤ)) (by omega)
        (quenched_cell_sub j y.2) (C * (1 + t) ^ 6) (hω y)
      convert this using 3
      push_cast
      ring_nf)
  refine le_trans (measure_mono ?_) key
  rintro ω ⟨y, hy, ξ, h⟩ hω
  exact absurd (hω ⟨y, hy⟩ ξ) (not_le.2 h)

end

section
/-! ### Quenched exponents, Step 2: (e.ex.as), first line, almost surely for large `j` (08:296-299) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

/-- Borel–Cantelli over the scales: if `P(E_j(t)) ≤ |𝒞_{-j}(D)| C e^{-t}` for `j ≥ j₀` and `t ≥ 1`, then
almost surely `E_j(t_j)` fails for all large `j`, `t_j = (d log 3 + 1)(j+2)`. -/
theorem quenched_bc_cells {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (d : ℕ) [NeZero d] {C L : ℝ}
    (hC : 0 < C) (hL : L = d * Real.log 3 + 1) {E : ℕ → ℝ → Set Ω} (j₀ : ℕ)
    (hE : ∀ j : ℕ, j₀ ≤ j → ∀ t : ℝ, 1 ≤ t → P (E j t) ≤
      ((cellIndex d (-(j : ℤ)) 0).ncard : ℝ≥0∞) * ENNReal.ofReal (C * Real.exp (-t))) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ω ∉ E j (L * ((j : ℝ) + 2)) := by
  subst hL
  have hdl : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Set Ω, ∀ j, F j = if j₀ ≤ j then
      E j ((d * Real.log 3 + 1) * ((j : ℝ) + 2)) else ∅ := ⟨_, fun _ ↦ rfl⟩
  have hbound : ∀ j : ℕ, P (F j) ≤ ENNReal.ofReal (C * Real.exp (-(j : ℝ))) := fun j ↦ by
    rw [hF]
    split_ifs with hj
    swap
    · simp
    refine (hE j hj _ (by nlinarith [Nat.cast_nonneg (α := ℝ) j])).trans ?_
    have hn : (cellIndex d (-(j : ℤ)) 0).ncard = 3 ^ (d * j) := by
      rw [TwoLevel.ncard_cellIndex_eq_pow (by omega)]; congr 2; omega
    rw [hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ((3 ^ (d * j) : ℕ) : ℝ) = Real.exp ((d * j : ℕ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; push_cast; ring
    have h4 : ((3 ^ (d * j) : ℕ) : ℝ) * Real.exp (-((d * Real.log 3 + 1) * ((j : ℝ) + 2))) ≤
        Real.exp (-(j : ℝ)) := by
      rw [h3, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) j, mul_nonneg hdl (Nat.cast_nonneg (α := ℝ) j)]
    calc _ = C * (((3 ^ (d * j) : ℕ) : ℝ) * Real.exp (-((d * Real.log 3 + 1) * ((j : ℝ) + 2)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hC.le
  have hsum : ∑' j, P (F j) ≠ ∞ := by
    have hs : Summable fun j : ℕ ↦ C * Real.exp (-(j : ℝ)) := by
      have : (fun j : ℕ ↦ C * Real.exp (-(j : ℝ))) = fun j ↦ C * (Real.exp (-1)) ^ j := by
        funext j; rw [← Real.exp_nat_mul]; congr 2; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (by rw [Real.exp_lt_one_iff]; norm_num)).mul_left C
    refine ne_top_of_le_ne_top (b := ∑' j : ℕ, ENNReal.ofReal (C * Real.exp (-(j : ℝ)))) ?_
      (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop j₀] with j hj hj0 h
  exact hj (by simpa [hF, hj0] using h)

theorem quenched_as_B (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ j : ℕ in atTop, ∀ y ∈ cellIndex d (-(j : ℤ)) 0, ∀ ξ : Vec d,
        vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) ξ) ≤
          C * ((j : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (γ * j) * vecDot ξ (matVecMul
            ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
              μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) := by
  obtain ⟨C₀, γ₀, hC₀, hγ₀, H⟩ := quenched_prob_B d hd cstar hc
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = d * Real.log 3 + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  refine ⟨4 * C₀ ^ 2 * (2 * L + 1) ^ 12, γ₀, by positivity, hγ₀, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  filter_upwards [quenched_bc_cells (P := M.P.toMeasure) d hC₀ hL 0 (E := fun j t ↦
    {ω | ∃ y ∈ cellIndex d (-(j : ℤ)) 0, ∃ ξ : Vec d,
        4 * (3 : ℝ) ^ (γ * j) * (C₀ * (1 + t) ^ 6) ^ 2 * vecDot ξ (matVecMul
          ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) <
          vecNormSq (matVecMul (inviscidCellMatrix 0 (latticePt (-(j : ℤ)) y) (-(j : ℤ)) ω) ξ)})
    fun j _ t ht ↦ H γ hγ hle M hM hrot μ hμ j t ht] with ω hω
  filter_upwards [hω] with j hj y hy ξ
  have hj' := not_lt.1 fun h ↦ hj ⟨y, hy, ξ, h⟩
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set Y := vecDot ξ (matVecMul ((volume (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(j : ℤ)) y) (-(j : ℤ)))) ξ) with hY
  have hKpos : 0 < 4 * (3 : ℝ) ^ (γ * j) * (C₀ * (1 + L * ((j : ℝ) + 2)) ^ 6) ^ 2 := by positivity
  have hY0 : 0 ≤ Y := (mul_nonneg_iff_of_pos_left hKpos).1 ((vecNormSq_nonneg _).trans hj')
  refine hj'.trans (mul_le_mul_of_nonneg_right ?_ hY0)
  have h1 : 1 + L * ((j : ℝ) + 2) ≤ (2 * L + 1) * ((j : ℝ) + 3) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ L) hj0
    linarith
  have h2 : (1 + L * ((j : ℝ) + 2)) ^ 12 ≤ ((2 * L + 1) * ((j : ℝ) + 3)) ^ 12 :=
    pow_le_pow_left₀ (by positivity) h1 12
  rw [mul_pow] at h2
  calc 4 * (3 : ℝ) ^ (γ * j) * (C₀ * (1 + L * ((j : ℝ) + 2)) ^ 6) ^ 2
      = 4 * C₀ ^ 2 * (1 + L * ((j : ℝ) + 2)) ^ 12 * (3 : ℝ) ^ (γ * j) := by ring
    _ ≤ 4 * C₀ ^ 2 * ((2 * L + 1) ^ 12 * ((j : ℝ) + 3) ^ 12) * (3 : ℝ) ^ (γ * j) := by gcongr
    _ = _ := by ring

end

end IntermittentField
