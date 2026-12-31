module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Root.Moments.Centre
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Frozen.chainOscillation_moment_le
import IntermittentField.Frozen.cubeError_moment_le
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Propagation.Law.Scales
import LagrangianIntermittency.Affine.Bind.Cells
import LagrangianIntermittency.Affine.Bind.Moments
import LagrangianIntermittency.Affine.Bind.Pointwise
import LagrangianIntermittency.Affine.Bind.Scales
import LagrangianIntermittency.Affine.Bind.Sup
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import LagrangianIntermittency.Paths.Measurable.Solution

/-! # Proof of `affine_approximation_cell` (Proposition 4.7, `11-law.tex:3-25`)

Step 3 of the proof: the deterministic estimate (e.law.remainder) (`Affine/Harmonic/`), Hölder's
inequality over the cells and the sample (`Affine/Bind/`), and the moments of *The intermittent
field*'s (8.3) and Proposition 4.6 and of the Hölder estimate of SS (`liholder_main`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Provider

noncomputable section

theorem affine_approximation_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (q : ℝ) (hq : 1 ≤ q) :
    ∃ γ₃ C : ℝ → ℝ, (∀ R, 0 < γ₃ R) ∧
    ∀ R Λ γ : ℝ, 0 < γ → γ ≤ γ₃ R →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 32 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      height M.nu γ cstar m n ≤ Λ →
      haveI : NeZero d := ⟨by omega⟩
      let K' : ℤ := min ⌊|Real.logb 3 γ| / (16 * (d + 1))⌋ (⌊((m - n : ℤ) : ℝ) / 4⌋ - 4)
      let S : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ≥0∞ := fun y ω ↦
        ⨆ x ∈ cube (latticePt n y) (n + K'), ⨆ x' ∈ cube (latticePt n y) (n + K'),
          ENNReal.ofReal |continuousSolution M m ξ ω x - continuousSolution M m ξ ω x' -
            vecDot (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) (x - x')|
      let X : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦ (3 : ℝ) ^ (-n) * (S y ω).toReal
      (∀ y ∈ cellIndex d n (m - 2), ∀ ω, S y ω < ⊤) ∧
      (∀ y ∈ cellIndex d n (m - 2), AEMeasurable (X y) M.P.toMeasure) ∧
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦ X y ω ^ q)
          ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C Λ * (γ ^ (1 / (4 * ((d : ℝ) + 1))) + (3 : ℝ) ^ (-K'))) :=
  by
  have : NeZero d := ⟨by omega⟩
  have hκ : (2 : ℝ) / 3 < 3 / 4 ∧ (3 : ℝ) / 4 < 1 := by norm_num
  obtain ⟨C₂, γA, Creg, hC₂, hγA, hCreg, hpt⟩ := Affine.affBind_pointwise d hd cstar hcstar.1
  obtain ⟨CE, cE, γE, hCE, hcE, hγE, hE⟩ :=
    IntermittentField.cubeError_moment_le d hd cstar hcstar (3 / 4) hκ
  obtain ⟨Hs, hHs, hchain⟩ :=
    IntermittentField.chainOscillation_moment_le d hd cstar hcstar (3 / 4) hκ
  obtain ⟨γq, hγq, hchainq⟩ := hchain (8 * q) (by linarith)
  choose Cq hCq using hchainq
  have hq0 : 0 < q := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hCreg0 : 0 < Creg := by linarith
  have hCE0 : 0 ≤ CE := by linarith
  set θ : ℝ := 1 / ((d : ℝ) + 1) with hθdef
  have hθ : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθdef, div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set kr : ℝ := ((⌈Creg⌉₊ + 1 : ℕ) : ℝ) with hkr
  set Hb : ℝ := Creg * (1 + Creg) * (3 : ℝ) ^ (kr / 4) with hHb
  set nb : ℝ → ℝ := fun T ↦ (3 : ℝ) ^ (((d : ℝ) + 2) / 2) * max (Cq T) 0 ^ (1 / (8 * q))
    with hnb
  set A₀ : ℝ → ℝ := fun T ↦ C₂ * (CE * Real.sqrt (4 * q)) * (1 + CE) ^ 2 * nb T with hA₀
  have hnb0 (T : ℝ) : 0 ≤ nb T := by positivity
  have hA00 (T : ℝ) : 0 ≤ A₀ T := by
    have := hnb0 T
    positivity
  have hHb0 : 0 ≤ Hb := by positivity
  refine ⟨fun R ↦ min γA (min γE (min γq (min (cE / (16 * q)) (min (1 / (16 * q))
      (min (1 / (4 * q * Creg * Real.log 3)) (min ((3 : ℝ) ^ (-(2 * Hs * (1 + max R 0))))
      ((3 : ℝ) ^ (-(16 * ((d : ℝ) + 1)))))))))),
    fun T ↦ C₂ * (A₀ T ^ θ * (A₀ T + Hb * (nb T + A₀ T)) ^ (1 - θ) + nb T + A₀ T),
    fun R ↦ ?_, ?_⟩
  · refine lt_min hγA (lt_min hγE (lt_min hγq (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min ?_ ?_))))))
    all_goals exact Real.rpow_pos_of_pos (by norm_num) _
  intro R Λ γ hγ hγ3 M hM hRot ξ hξ n m hnm hϱ hH
  simp only [le_min_iff] at hγ3
  obtain ⟨hγA', hγE', hγq', hγcE, hγ16, hγlog, hγH, hγd⟩ := hγ3
  intro K S X
  -- the smallness of `γ`
  have h16c : 16 * q * γ ≤ cE := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hγcE
  have h16 : 16 * q * γ ≤ 1 := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hγ16
  have h4log : 4 * q * Creg * Real.log 3 * γ ≤ 1 := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hγlog
  have hγ1 : γ ≤ 1 := by nlinarith only [h16, hq, hγ]
  have hR : 0 ≤ R := by
    refine le_trans ?_ hϱ
    unfold molecularRatio
    have := hcstar.1
    positivity
  have hblock : Hs * (1 + R) ≤ blockLength (3 / 4) γ := by
    rw [max_eq_left hR] at hγH
    have h1 : 2 * Hs * (1 + R) ≤ |Real.logb 3 γ| := by
      have h := (Real.logb_le_iff_le_rpow (by norm_num) hγ).2 hγH
      exact (le_neg_of_le_neg h).trans (neg_le_abs _)
    have h2 : (3 : ℝ) / 4 * |Real.logb 3 γ| ≤ (blockLength (3 / 4) γ : ℝ) := Int.le_ceil _
    have h3 : 0 ≤ Hs * (1 + R) := mul_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨hK1, hK4, h3K⟩ := Affine.affBind_depth hγ hγ1 hγd hnm
  change 1 ≤ K at hK1
  change 4 * K ≤ m - n - 16 at hK4
  change (3 : ℝ) ^ (4 * K) ≤ γ ^ (-(θ / 4)) at h3K
  have hjm : n + 3 * K + 3 ≤ m - 2 := by omega
  have hu (ω : ℤ → ShellField d) : Continuous (continuousSolution M m ξ ω) :=
    (Paths.isContinuousRep_continuousSolution M m ξ ω).1
  refine ⟨fun y _ ω ↦ Affine.affBind_sup_lt_top (hu ω)
      (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) (latticePt n y) (n + K),
    fun y hy ↦ ?_, ?_⟩
  · have hum (x : Vec d) : Measurable fun ω ↦ continuousSolution M m ξ ω x :=
      Measurable.comp (g := fun p : (ℤ → ShellField d) × Vec d × Vec d ↦
        continuousSolution M m p.2.1 p.1 p.2.2) (f := fun ω ↦ (ω, ξ, x))
        (Paths.measurable_continuousSolution M m) (measurable_id.prodMk measurable_const)
    have hB : AEMeasurable (fun ω ↦
        matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω) ξ) M.P.toMeasure := by
      have hc : Continuous fun B : Mat d ↦ matVecMul B ξ := by
        unfold matVecMul
        fun_prop
      exact hc.measurable.comp_aemeasurable (gndesc_aemeasurable_cubeMatrix M m 0
        (measurableSet_cube _ _) (liosc_cube_subset (by omega) hy))
    exact (Affine.affBind_aemeasurable_sup _ hu hum hB).ennreal_toReal.const_mul _
  -- Step 3: the moments
  have := (finite_cellIndex_of_le (d := d) (by omega : n ≤ m - 2)).to_subtype
  have := Fintype.ofFinite (cellIndex d n (m - 2))
  have : Nonempty (cellIndex d n (m - 2)) := by
    refine (Set.nonempty_of_ncard_ne_zero ?_).to_subtype
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega : n ≤ m - 2)]
    positivity
  obtain ⟨Z, hZm, hexp, hae⟩ := hpt γ hγ hγA' M hM m n K hK1 hjm ξ
  have hHm (y : cellIndex d n (m - 2)) :
      Measurable fun ω ↦ Creg * (3 : ℝ) ^ ((1 - 1 / 2) * (Z y ω : ℝ) / 2) :=
    ((measurable_from_nat.comp (hZm y)).const_mul (1 - 1 / 2 : ℝ)
      |>.div_const 2 |>.const_pow (3 : ℝ) |>.const_mul Creg)
  have hEm (x : Vec d) (l : ℤ) : Measurable fun ω ↦ cubeError M m x l (1 / 32) ω :=
    Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) x l m (by norm_num)
      (Annealed.sigmaBar M l).2
  have hE0 (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : 0 ≤ cubeError M m x l (1 / 32) ω :=
    homogErrorS_nonneg (by norm_num) ..
  -- (8.3)
  have bE (l : ℤ) (hl : l ≤ m) (s : ℝ) (hs : 1 ≤ s) (hs16 : s ≤ 16 * q) :
      eLpNorm (fun z : cellIndex d n (m - 2) × (ℤ → ShellField d) ↦
        cubeError M m (latticePt n z.1) l (1 / 32) z.2) (ENNReal.ofReal s)
          (Affine.affBind_law (cellIndex d n (m - 2)) M.P.toMeasure) ≤
        ENNReal.ofReal (CE * Real.sqrt (s * γ)) := by
    refine Affine.affBind_eLpNorm_le (F := fun (y : cellIndex d n (m - 2)) ω ↦
      cubeError M m (latticePt n y) l (1 / 32) ω) M.P.toMeasure (fun y ↦ hEm _ _) (by linarith)
      fun y ↦ hE γ hγ hγE' M hM hRot m _ l hl s hs ?_
    rw [le_div_iff₀ hγ]
    exact (mul_le_mul_of_nonneg_right hs16 hγ.le).trans h16c
  -- *The intermittent field*, Proposition 4.6, for the cells of scale `n + 3K'`
  have bN := Affine.affBind_chain_norm M m ξ (n := n) (j := n + 3 * K) (by omega) hjm
    (r := 8 * q) (by linarith) (hCq Λ R hR γ hγ hγq' hblock M hM hRot ξ hξ (n + 3 * K) m
      (by omega)
      ((pglaw_molecular_anti M.nu hγ hcstar.1 (by omega : n + 2 ≤ n + 3 * K + 2)).trans hϱ)
      ((Affine.affBind_height_anti M.nu hγ hcstar.1 (by omega) (by omega)).trans hH))
  -- the tail of the scale separation of SS
  have hlam1 : q * Real.log 3 / 2 ≤ (8 * Creg * γ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linear_combination h4log
  have bH := Affine.affBind_eLpNorm_le (ι := cellIndex d n (m - 2)) M.P.toMeasure
    (r := 2 * q) (B := ENNReal.ofReal Hb) hHm (by linarith)
    (fun y ↦ Affine.affBind_tail_norm (hZm y) (k := kr) hCreg0.le hq
      (hexp y _ (by positivity) hlam1))
  have hN0 (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
      0 ≤ chainOscillation M m ξ n y (n + 3 * K + 2) ω :=
    mul_nonneg (zpow_nonneg (by norm_num) _)
      (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
  have hX0 (y : Fin d → ℤ) (ω : ℤ → ShellField d) : 0 ≤ X y ω :=
    mul_nonneg (zpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg
  have key := Affine.affBind_moment (ι := cellIndex d n (m - 2)) M.P.toMeasure
    (E₁ := fun y ω ↦ cubeError M m (latticePt n y) (n + 3 * K) (1 / 32) ω)
    (E₂ := fun y ω ↦ cubeError M m (latticePt n y) (n + 3 * K + 2) (1 / 32) ω)
    (N := fun y ω ↦ chainOscillation M m ξ n y (n + 3 * K + 2) ω)
    (X := fun y ω ↦ X y ω)
    (fun _ ↦ hEm _ _) (fun _ ↦ hEm _ _)
    (fun y ↦ limomA_measurable_chainOscillation M m ξ (by omega) y.2)
    hHm
    (fun _ _ ↦ hE0 _ _ _) hN0
    (fun _ _ ↦ mul_nonneg hCreg0.le (Real.rpow_nonneg (by norm_num) _))
    (fun _ _ ↦ hX0 _ _) (θ := θ) (t := (3 : ℝ) ^ (4 * K)) (s := (3 : ℝ) ^ (-K)) hC₂
    (mul_nonneg hCE0 (Real.sqrt_nonneg _)) (mul_nonneg hCE0 (Real.sqrt_nonneg _)) (hnb0 Λ) hHb0
    hq hθ hθ1 (zpow_pos (by norm_num) _).le (zpow_pos (by norm_num) _).le
    (bE (n + 3 * K) (by omega) (4 * q) (by linarith) (by linarith))
    (bE (n + 3 * K + 2) (by omega) (16 * q) (by linarith) le_rfl) bN bH hae
  have hθ4 : (1 : ℝ) / (4 * ((d : ℝ) + 1)) = θ / 4 := by
    rw [hθdef]
    field_simp
  rw [hθ4]
  simp_rw [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  exact key.trans (ENNReal.ofReal_le_ofReal (Affine.affBind_powers hC₂ hCE0 hq hγ h16 (hnb0 Λ)
    hHb0 hθ.le hθ1.le (zpow_pos (by norm_num) _).le h3K))

end

end LagrangianIntermittency.Provider
