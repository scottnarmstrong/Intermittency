module

public import IntermittentField.Inviscid.Cells.Scaling
public import IntermittentField.Inviscid.Cells.Struct
public import IntermittentField.Inviscid.Cells.Bound
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import AnomalousScaling.Frozen.Defs.cellIndex
public import SpontaneousStochasticity.Shell.Actions
import IntermittentField.Inviscid.Limit.Solution
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The inviscid structure function (07:302-307, Definition 3.2)

By the exact scaling `𝔹^{(m,0)}_{Q}(ω) = 𝔹^{(0,0)}_{3^{-m}Q}(T_m ω)` (`ivcells_cellMatrix_scale`), the cells of scale `n` in
`□_{m-2}` correspond to the cells of scale `n - m` in `□_{-2}` (`ivcells_cellIndex_shift`), and `T_m` preserves the law:
the moment of the cell average of `|(𝔹^{(m,0)}_Q)^T e'|^p` is `𝒮⁰_p(m - n)`. It is finite since the maximum principle
bounds `|(𝔹^{(0,0)}_Q)^T e'|` deterministically (`ivcells_vec_bound`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem ivcells_mem_cellIndex {z : Fin d → ℤ} {n k : ℤ} : z ∈ cellIndex d n k ↔ latticePt n z ∈ cube (0 : Vec d) k := by
  rw [cube, zero_vadd]
  rfl

omit [NeZero d] in
theorem ivcells_cellIndex_shift (n m k : ℤ) : cellIndex d n (k + m) = cellIndex d (n - m) k := by
  ext z
  rw [ivcells_mem_cellIndex, ivcells_mem_cellIndex]
  have h1 : latticePt n z = (3 : ℝ) ^ m • latticePt (n - m) z := by
    unfold latticePt
    rw [smul_smul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 2
    ring
  have h2 : cube (0 : Vec d) (k + m) = (3 : ℝ) ^ m • cube (0 : Vec d) k := by
    rw [ivcells_smul_cube, smul_zero]
  rw [h1, h2, smul_mem_smul_set_iff₀ (zpow_ne_zero _ (by norm_num))]

omit [NeZero d] in
theorem ivcells_cell_subset {z : Fin d → ℤ} {n : ℤ} (hn : n ≤ -2) (hz : z ∈ cellIndex d n (-2)) :
    cube (latticePt n z) n ⊆ cube (0 : Vec d) 0 := by
  rw [ivcells_mem_cellIndex, TwoLevel.chain_cube_eq_pi] at hz
  rw [TwoLevel.chain_cube_eq_pi, TwoLevel.chain_cube_eq_pi]
  intro x hx i _
  have h1 := hx i (mem_univ i)
  have h2 := hz i (mem_univ i)
  have h3 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn
  have h4 : (3 : ℝ) ^ (-2 : ℤ) = 1 / 9 := by norm_num
  simp only [zpow_zero, mem_Ioo] at h2 ⊢
  rw [h4] at h2 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [NeZero d] in
theorem ivcells_cellAvg_congr {s s' : Set (Fin d → ℤ)} (h : s = s') {f : s → ℝ} {g : s' → ℝ}
    (hfg : ∀ y : s, f y = g ⟨y.1, h ▸ y.2⟩) : cellAvg s f = cellAvg s' g := by
  subst h
  exact congrArg (cellAvg s) (funext hfg)

omit [NeZero d] in
theorem ivcells_measurableEmbedding_dilate (γ : ℝ) (m : ℤ) :
    MeasurableEmbedding (Shell.dilate (d := d) γ m) :=
  MeasurableEmbedding.of_measurable_inverse (Shell.measurable_dilate γ m)
    ((Shell.bijective_dilate γ m).2.range_eq ▸ MeasurableSet.univ) (Shell.measurable_dilate γ (-m))
    fun j ↦ by rw [Shell.dilate_dilate, neg_add_cancel, Shell.dilate_zero]

/-- The inviscid structure function of the cells of scale `n` in `□_m` is `𝒮⁰_p(m - n)`, and it is finite. -/
theorem ivcells_structure_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix m (latticePt n y) n ω)) e') ^ p) ∂M.P.toMeasure =
          inviscidStructureFn M e' p (m - n) (by omega) ∧
        inviscidStructureFn M e' p (m - n) (by omega) < ⊤ := by
  obtain ⟨γ1, hγ1, hsc⟩ := ivcells_scaling d hd cstar hcstar
  obtain ⟨γ2, hγ2, hinvs⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle M hM hrot e' he p hp m n hl ↦ ?_⟩
  obtain ⟨hmp, hae⟩ := hsc γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  obtain ⟨α, -, hα⟩ := hinvs γ hγ (hle.trans (min_le_right _ _))
  have hinv0 := (hα M hM hrot).1
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  simp only [inviscidStructureFn]
  set G : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-(m - n)) (-2)) fun y ↦
    Book.Ch02.vecNorm (matVecMul (matTranspose
      (inviscidCellMatrix 0 (latticePt (-(m - n)) y) (-(m - n)) ω)) e') ^ p) with hG
  have hset : cellIndex d n (m - 2) = cellIndex d (-(m - n)) (-2) := by
    rw [neg_sub, show m - 2 = -2 + m by ring, ivcells_cellIndex_shift]
  have hn : -(m - n) ≤ -2 := by omega
  refine ⟨?_, ?_⟩
  · calc _ = ∫⁻ ω, G (Shell.dilate M.gamma m ω) ∂M.P.toMeasure := by
          refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
          refine congrArg ENNReal.ofReal (ivcells_cellAvg_congr hset fun y ↦ ?_)
          have hy' : y.1 ∈ cellIndex d (-(m - n)) (-2) := hset ▸ y.2
          have hQ := ivcells_cell_subset hn hy'
          have E := ivcells_cellMatrix_scale (m := 0) (k := m) (n := -(m - n))
            (c := latticePt (-(m - n)) y.1) (ω := ω) (ω' := Shell.dilate M.gamma m ω)
            (fun ξ y' hy ↦ hω 0 m ξ y' hy) hQ
          have e1 : -(m - n) + m = n := by ring
          have e2 : (3 : ℝ) ^ m • latticePt (-(m - n)) y.1 = latticePt n y.1 := by
            unfold latticePt
            rw [smul_smul, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
            congr 2
            ring
          rw [zero_add, e1, e2] at E
          show _ ^ p = _ ^ p
          rw [E]
      _ = ∫⁻ ω, G ω ∂M.P.toMeasure := (hmp m).lintegral_comp_emb (ivcells_measurableEmbedding_dilate _ m) G
  · set E' : ℝ := ((3 : ℝ) ^ (-(m - n)))⁻¹ * Real.sqrt d with hE'
    calc ∫⁻ ω, G ω ∂M.P.toMeasure ≤ ∫⁻ _ω, ENNReal.ofReal ((d * d * E') ^ p) ∂M.P.toMeasure := by
          refine lintegral_mono_ae (hinv0.mono fun ω hω ↦ ?_)
          refine ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦ ?_)
          exact Real.rpow_le_rpow (vecNorm_nonneg _)
            (ivcells_vec_bound (fun ξ ↦ (hω 0 ξ).1) (ivcells_cell_subset hn y.2) he) (by linarith)
      _ < ⊤ := by
          rw [lintegral_const, measure_univ, mul_one]
          exact ENNReal.ofReal_lt_top

/-- The inviscid structure function of the cells of scale `n` in `□_m` is `𝒮⁰_p(m - n)`, and it is finite. -/
theorem ivcells_structure (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix m (latticePt n y) n ω)) e') ^ p) ∂M.P.toMeasure =
          inviscidStructureFn M e' p (m - n) (by omega) ∧
        inviscidStructureFn M e' p (m - n) (by omega) < ⊤ := by
  obtain ⟨γA, hγA, H⟩ := ivcells_structure_of_one_le d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp ↦ H γ hγ hle M hM hrot e' he p (by linarith)⟩

end IntermittentField
