module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Existence.Seq
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.inviscidStructureFn_eq
import QuenchedIntermittency.Common.Rates.BorelCantelli
import QuenchedIntermittency.Zero.Limits.Lower
import QuenchedIntermittency.Zero.Limits.Open
import QuenchedIntermittency.Zero.Limits.Scale
import ScalarMultifractal.Increments.Viscous.Main

/-! # The lower bound in every direction at zero viscosity

`sections/11-increments.tex`, proof of Theorem 3.18, "Zero viscosity". The bound of Proposition 11.4 fails on an open
set of finite families of matrices, so its probability passes to the limit `ν ↓ 0`; the Borel–Cantelli lemma gives the
bound at zero viscosity for all large depths, for one order, one level of the energy and one ball of directions. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- The families of cell matrices on which the lower bound `c` fails for some slope of energy above `η` and some direction
in `K`. -/
private def badFamilies (K : Set (Vec d)) (p η : ℝ) (c : ℝ≥0∞) (N : ℕ) : Set (Zero.qizeroV d N) :=
  ⋃ (ξ : Vec d) (_ : Book.Ch02.vecNorm ξ = 1) (v : Vec d) (_ : v ∈ K),
    {Θ | η < vecDot ξ (matVecMul Θ.2 ξ) ∧
      ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦ |vecDot v (matVecMul (Θ.1 y).1 ξ)| ^ p) < c}

private theorem isOpen_badFamilies (K : Set (Vec d)) {p : ℝ} (hp : 0 ≤ p) (η : ℝ) (c : ℝ≥0∞) (N : ℕ) :
    IsOpen (badFamilies K p η c N) := by
  refine isOpen_iUnion fun ξ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun v ↦ isOpen_iUnion fun _ ↦ ?_
  have h (w : Vec d) : Continuous fun A : Mat d ↦ vecDot w (matVecMul A ξ) := by
    unfold vecDot matVecMul; fun_prop
  refine (isOpen_lt continuous_const ((h ξ).comp continuous_snd)).inter (isOpen_lt (ENNReal.continuous_ofReal.comp
    (Zero.qizero_continuous_cellAvg (finite_cellIndex d _ _) fun y ↦ ?_)) continuous_const)
  exact (((h v).comp ((continuous_apply y).comp continuous_fst).fst).abs).rpow_const fun _ ↦ Or.inr hp

/-- **The lower bound in every direction at zero viscosity**, for one order `p`, one level `η` and the directions near `e`:
almost surely at all large depths. -/
theorem exists_ae_eventually_direction_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γdir δ cv Cv cflat : ℝ, 0 < γdir ∧ 0 < δ ∧ 0 < cv ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γdir →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ (hN : 2 ≤ (N : ℤ)) (ξ v : Vec d),
        Book.Ch02.vecNorm ξ = 1 → Book.Ch02.vecNorm v = 1 → Book.Ch02.vecNorm (v - e) ≤ δ →
        η < vecDot ξ (matVecMul ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ • μ ω (cube 0 (-2))) ξ) →
        ENNReal.ofReal (cv ^ p * (η / 2) ^ (p / 2) * Real.exp (-(2 * growthExponent d p)) *
            ((N : ℝ) + 3) ^ (-(Cv * γ * growthExponent d p))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-p)) * inviscidStructureFn M e' p N hN) ≤
          ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            |vecDot v (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ)| ^ p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, δ, cv, Cv, cflat, hγ₁, hδ, -, hcv, -, -, hcflat, H₁⟩ := viscous_direction_lower d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := Zero.qizero_open_transfer d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := inviscidStructureFn_eq d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ (min γ₃ γ₄)), δ, cv, Cv, cflat, by positivity, hδ, hcv, hcflat,
    fun γ hγ hle M hM hrot μ hμ e e' he he' p hp hpf η hη hη1 ↦ ?_⟩
  simp only [le_min_iff] at hle
  have hh : (0 : ℝ) < blockLength κ γ := by
    refine pos_of_mul_pos_right (Zero.qizero_pos_of_rpow_neg_half_pos ?_) hγ.le
    by_contra! h
    linarith only [hp, hpf, mul_nonpos_of_nonneg_of_nonpos hcflat.le h]
  obtain ⟨N₀, hN₀, H⟩ := H₁ γ hγ hle.1 (η / 2) (half_pos hη) (by linarith)
  let a : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (cv ^ p * (η / 2) ^ (p / 2) * Real.exp (-(2 * growthExponent d p)) *
    ((N : ℝ) + 3) ^ (-(Cv * γ * growthExponent d p)))
  let c : ℕ → ℝ≥0∞ := fun N ↦ if h : 2 ≤ (N : ℤ) then
    a N * (ENNReal.ofReal ((2 : ℝ) ^ (-p)) * inviscidStructureFn M e' p N h) else 0
  let K : Set (Vec d) := {v | Book.Ch02.vecNorm v = 1 ∧ Book.Ch02.vecNorm (v - e) ≤ δ}
  have hbd : ∀ᶠ N : ℕ in atTop, M.P.toMeasure (Zero.qizeroLim μ N ⁻¹' badFamilies K p η (c N) N) ≤
      ENNReal.ofReal (Cv * ((N : ℝ) + 3) ^ (-(3 : ℝ))) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN2 : 2 ≤ (N : ℤ) := by omega
    have hl : -(N : ℤ) + 2 ≤ 0 := by omega
    refine H₂ γ hγ hle.2.1 M hM hrot μ hμ N (by omega) _ (isOpen_badFamilies K (by linarith) η _ N) _ ?_
    have hS := H₃ γ hγ hle.2.2.1 M hM hrot e' he' p hp 0 (-(N : ℤ)) hl
    have hfin := (H₄ γ hγ hle.2.2.2 M hM hrot e' he' p hp 0 (-(N : ℤ)) hl).2
    rw [exexist_inv_congr M e' p (by omega) (by omega) hN2] at hS hfin
    have hev : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        ENNReal.ofReal ((2 : ℝ) ^ (-p)) * inviscidStructureFn M e' p N hN2 ≤
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-(N : ℤ)) hl := by
      rcases eq_or_ne (inviscidStructureFn M e' p N hN2) 0 with h0 | h0
      · exact Eventually.of_forall fun ν ↦ by simp [h0]
      · refine (hS.eventually (lt_mem_nhds ?_)).mono fun ν hν ↦ hν.le
        have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-p)) < 1 :=
          ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
        simpa only [one_mul] using ENNReal.mul_lt_mul_left h0 hfin.ne h2
    filter_upwards [hev, (Zero.qizero_tendsto_molecularRatio γ cstar (2 - (N : ℤ))).eventually
      (gt_mem_nhds (one_div_pos.2 hh))] with ν hν hmol
    obtain ⟨G, hGm, hGp, hG⟩ := H e e' he he' { M with nu := ν.1, nu_pos := ν.2 } hM hrot N hN p hp hpf hmol.le
    have hGc : M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (Cv * ((N : ℝ) + 3) ^ (-(3 : ℝ))) := by
      rw [prob_compl_eq_one_sub hGm, tsub_le_iff_right]
      refine le_trans ?_ (add_le_add le_rfl hGp)
      refine le_trans ?_ ENNReal.ofReal_add_le
      rw [add_sub_cancel, ENNReal.ofReal_one]
    refine (measure_mono (t := Gᶜ) (fun ω (hω : ω ∈ _) (hωG : ω ∈ G) ↦ ?_)).trans hGc
    simp only [badFamilies, Set.mem_preimage, Set.mem_iUnion, exists_prop] at hω
    obtain ⟨ξ, hξ, v, ⟨hv, hve⟩, hY, hlt⟩ := hω
    refine hlt.not_ge ?_
    have h := hG ω hωG ξ v hξ hv ((half_le_self hη.le).trans hY.le) hve
    simp only [c, hN2, ↓reduceDIte]
    refine (mul_le_mul' le_rfl hν).trans (h.trans_eq ?_)
    congr 3 with y
    have hy := cubeMatrix_eq_cellMatrix ν.2 hl (z := 0) (z' := y) (by simp) ω
    rw [TwoLevel.latticePt_zero] at hy
    exact congrArg (fun B ↦ |vecDot v (matVecMul B ξ)| ^ p) hy.symm
  filter_upwards [Common.qicommon_ae_eventually_notMem_poly M.P.toMeasure (α := 3) (by norm_num) Cv hbd] with ω hω
  filter_upwards [hω] with N hN h2 ξ v hξ hv hve hY
  by_contra! hlt
  refine hN ?_
  simp only [badFamilies, Set.mem_preimage, Set.mem_iUnion, exists_prop]
  refine ⟨ξ, hξ, v, ⟨hv, hve⟩, hY, ?_⟩
  simp only [c, h2, ↓reduceDIte]
  exact hlt

end ScalarMultifractal.Increments
