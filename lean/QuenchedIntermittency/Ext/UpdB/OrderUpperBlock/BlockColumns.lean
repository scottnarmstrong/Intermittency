module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Defects
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterColumn
public import QuenchedIntermittency.Ext.UpdB.OrderWhitney.Columns
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Fresh.Shell.Stationary
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Splitting

/-! # The columns of one block and its good event

The variables of Steps 5c–5d of Section 11 (`sections/12-order.tex:153–190`), for one block with
centre `x`, top scale `l = l_j`, active length `L` and gap `g`. In terms of `l`, the cutoff of
the block is `r_j = l - (L + 4)`, the inner cube is `x + □_{l - (L + 5)}`, and the next block
has the top scale `l - (L + g + 7)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The forcing of a finite set of shells is square integrable. -/
theorem memVectorL2_shells (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ) (ω : ℤ → ShellField d)
    (i : Fin d) :
    MemVectorL2 (cube x l) fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i) := by
  have hcont (a b : Fin d) : Continuous fun y ↦ (∑ k ∈ I, ω k y) a b := by
    simp only [Matrix.sum_apply]
    exact continuous_finsetSum _ fun k _ ↦
      (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.continuous.comp (ω k).1.1.continuous
  exact (memVectorL2_matVecMul x l hcont (basisVec i)).const_smul σ⁻¹

open scoped Classical in
/-- `σ⁻¹ F(x + □_l, 0, (∑_{k ∈ I} j_k) e_i; Id)`, a zero-trace solution. -/
noncomputable def shellResponse (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ)
    (ω : ℤ → ShellField d) (i : Fin d) : H10Function (cube x l) :=
  if h : ∃ ψ : H10Function (cube x l),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) ψ.toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i)) then h.choose else 0

theorem isWeakSolution_shellResponse [NeZero d] (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ)
    (ω : ℤ → ShellField d) (i : Fin d) :
    IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l)
      (shellResponse σ x l I ω i).toH1Function
      (fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i)) := by
  have hg := memVectorL2_shells σ x l I ω i
  have h := compare_exists_dirichlet (compare_cube_domain x l).1 (compare_cube_domain x l).2.1
    (one_smul ℝ (1 : Mat d) ▸ const_isUniformlyElliptic one_pos _) hg
  rw [shellResponse, dite_eq_left h]
  exact h.choose_spec

/-- The response reads the shells of `I` only. -/
theorem shellResponse_congr (σ : ℝ) (x : Vec d) (l : ℤ) {I : Finset ℤ} {ω ω' : ℤ → ShellField d}
    (h : ∀ k ∈ I, ω k = ω' k) (i : Fin d) :
    shellResponse σ x l I ω i = shellResponse σ x l I ω' i := by
  have e : (fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i)) =
      fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω' k y) (basisVec i) := funext fun y ↦ by
    rw [Finset.sum_congr rfl fun k hk ↦ show ω k y = ω' k y by rw [h k hk]]
  exact congrArg (fun g : Vec d → Vec d ↦ open scoped Classical in
    if h : ∃ ψ : H10Function (cube x l),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) ψ.toH1Function g
    then h.choose else (0 : H10Function (cube x l))) e

/-- `T_j = σ̄_{r_j}⁻¹ ∑_{k ∈ (r_j, r_j + L]} Ψ_k(x)`. -/
@[expose] noncomputable def activeMatrix [NeZero d] (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : Mat d :=
  (sigmaBar M (l - (L + 4)))⁻¹ •
    ∑ k ∈ Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ)), oneShellStationary x (ω k)

/-- The responses `ψᵃ_j[e_i]` to the active shells. -/
noncomputable abbrev activeResponse (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) (i : Fin d) : H10Function (cube x l) :=
  shellResponse (sigmaBar M (l - (L + 4))) x l
    (Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ))) ω i

/-- The responses `ψᵇ_j[e_i]` to the buffer shells. -/
noncomputable abbrev bufferResponse (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) (i : Fin d) : H10Function (cube x l) :=
  shellResponse (sigmaBar M (l - (L + 4))) x l (Finset.Ioc (l - (L + 4) + (L : ℤ)) l) ω i

/-- `|ΔT_j| + Eᵃ_j + τ_j`; the deviation `ΔT_j` is measured by the sum of its columns. -/
@[expose] noncomputable def blockDefect [NeZero d] (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  activeDefect x (l - (L + 5)) (activeMatrix M L x l ω)
      (fun i ↦ (activeResponse M L x l ω i).toH1Function.toFun) +
    bufferDefect x (l - (L + 5)) fun i ↦ (bufferResponse M L x l ω i).toH1Function.toFun

/-- The oscillation `m_j`. -/
@[expose] noncomputable def blockInner (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  innerOscillation x l (fun i ↦ (activeResponse M L x l ω i).toH1Function.toFun)
    fun i ↦ (bufferResponse M L x l ω i).toH1Function.toFun

/-- The error `Eᶠ_j(r)` of the field with the cutoff of the block. -/
@[expose] noncomputable def blockFieldError [NeZero d] (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) (r : ℤ) : ℝ :=
  homogErrorS (1 / 64) 1 x r (fun y ↦ coeffField M.nu (l - (L + 4)) ω y)
    (sigmaBar M (l - (L + 4)))

/-- The error `e(r)` of the full field `a_m`, centred on `x + □_r`. -/
@[expose] noncomputable def fullFieldError [NeZero d] (M : ABKModel d) (m : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) (r : ℤ) : ℝ :=
  homogErrorS (1 / 64) 1 x r (fun y ↦ coeffField M.nu m ω y - volumeAverageMat (cube x r)
    (fun z ↦ coeffField M.nu m ω z - coeffField M.nu r ω z)) (sigmaBar M r)

/-- `Π_r = γ ∑_k 3^{-2s|r-k|} ζ_{r,k}²`, `s = 2^{-10}`. -/
noncomputable abbrev blockPi (γ : ℝ) (x : Vec d) (ω : ℤ → ShellField d) (r : ℤ) : ℝ≥0∞ :=
  countPsiS (1 / 1024) γ ∅ ω x r

/-- `Ξ_r`: the sum over the scales `ι ≤ r` of `Z_ι + Zᵐ_ι`, `s = 2^{-10}`. -/
noncomputable abbrev blockXi [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) (r : ℤ) : ℝ≥0∞ :=
  whitneyColumnSum (1 / 1024) (fun ι ↦ countZS (1 / 1024) Cd M.nu (sigmaBar M) ∅ ω x ι +
    whitneyResponseColumn (1 / 1024) Cd M.nu (sigmaBar M)
      (fun a ↦ Set.Ioc (a - Lh) (a - 2)) ω x ι) r

/-- `ε_h Ξʰ_r`: the column of the cutoffs `b ≤ a - L_h`, without the factor `ε_h⁻¹`. -/
noncomputable abbrev blockXiHom [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) (r : ℤ) : ℝ≥0∞ :=
  whitneyColumnSum (1 / 1024)
    (whitneyResponseColumn (1 / 1024) Cd M.nu (sigmaBar M) (fun a ↦ Set.Iic (a - Lh)) ω x) r

/-- The rate `R̃_j = |ΔT_j| + Eᵃ_j + τ_j + m_j + b_j + h_j + ςᵃ_j + ςˢ_j`. The ratios `ϑ_r` do not
occur, since the comparator `σ̄_{r_j}` is kept on the inner cubes. -/
@[expose] noncomputable def blockRate [NeZero d] (M : ABKModel d) (m : ℤ) (L g : ℕ) (C₅ : ℝ)
    (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  blockDefect M L x l ω + blockInner M L x l ω + (outerColumn M.gamma ω x l).toReal +
    C₅ * (blockFieldError M L x l ω l * Real.sqrt (blockPi M.gamma x ω l).toReal) +
    ∑ r ∈ Finset.Icc (l - (L + 5)) l, blockFieldError M L x l ω r +
    ∑ r ∈ Finset.Icc (l - (L + 5) - g) (l - (L + 5)), fullFieldError M m x ω r

/-- The good event `G_j`, with (G2) for `ε_h Ξʰ_r`, which is weaker than (G2) for `Ξʰ_r`. -/
@[expose] def BlockGood [NeZero d] (M : ABKModel d) (Cd : ℝ) (Lh : ℤ) (L g : ℕ) (t : ℝ)
    (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : Prop :=
  (∀ r ∈ Finset.Icc (l - (L + g + 7)) (l + 2),
      blockXi M Cd Lh x ω r ≤ ENNReal.ofReal t ∧ blockPi M.gamma x ω r ≤ ENNReal.ofReal t) ∧
    (∀ r ∈ Finset.Icc (l - (L + 5)) l, blockXiHom M Cd Lh x ω r ≤ ENNReal.ofReal t) ∧
    matrixOperatorNorm (activeMatrix M L x l ω) ≤ 1 / 2 ∧ blockDefect M L x l ω ≤ 1 / 2

theorem blockDefect_nonneg [NeZero d] (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ blockDefect M L x l ω :=
  add_nonneg (activeDefect_nonneg _ _ _ _) (bufferDefect_nonneg _ _ _)

theorem blockInner_nonneg (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ blockInner M L x l ω :=
  innerOscillation_nonneg _ _ _ _

theorem blockFieldError_nonneg [NeZero d] (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) (r : ℤ) : 0 ≤ blockFieldError M L x l ω r :=
  homogErrorS_nonneg (by norm_num) ..

theorem fullFieldError_nonneg [NeZero d] (M : ABKModel d) (m : ℤ) (x : Vec d)
    (ω : ℤ → ShellField d) (r : ℤ) : 0 ≤ fullFieldError M m x ω r :=
  homogErrorS_nonneg (by norm_num) ..

theorem blockRate_nonneg [NeZero d] (M : ABKModel d) (m : ℤ) (L g : ℕ) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) : 0 ≤ blockRate M m L g C₅ x l ω :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (blockDefect_nonneg _ _ _ _ _)
    (blockInner_nonneg _ _ _ _ _)) ENNReal.toReal_nonneg)
    (mul_nonneg hC₅ (mul_nonneg (blockFieldError_nonneg _ _ _ _ _ _) (Real.sqrt_nonneg _))))
    (Finset.sum_nonneg fun _ _ ↦ blockFieldError_nonneg _ _ _ _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ fullFieldError_nonneg _ _ _ _ _)

end QuenchedIntermittency.OrderBlock
