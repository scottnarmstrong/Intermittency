module

public import AnomalousScaling.TwoLevel.Defs.Bump
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ

/-!
# The localization of the shells

AZ `sections/09-two-levels.tex:99-111`: the partition of unity `υ_{k,y}`, the sets `S_{k,y}`, the
forcings `g_{k,y}`, the partition forcing `𝔊_k` on a cube `Ξ`, and the averaged oscillation
`M̄_l`. Here `y ∈ 3^k ℤ^d` is `latticePt k y`, `Q_{k,y} = cube (latticePt k y) (k + 1)`, the cube
`Ξ` is `cube z mΞ`, and `𝔰_k(S)` is `AnomalousScaling.Root.shellSize 0 k S (ω k)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open DivergenceFormProcess.Decay
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `υ_{k,y}(x) = ∏_i υ(3^{-k}(x_i - 3^k y_i))`. -/
@[expose] noncomputable def partitionBump (k : ℤ) (y : Fin d → ℤ) (x : Vec d) : ℝ :=
  ∏ i, upsilon ((3 : ℝ) ^ (-k) * x i - y i)

/-- `S_{k,y} = 3^k y + [-(3/4) 3^k, (3/4) 3^k]^d`. -/
@[expose] def partitionSupport (k : ℤ) (y : Fin d → ℤ) : Set (Vec d) :=
  Set.univ.pi fun i ↦ Set.Icc (latticePt k y i - 3 / 4 * (3 : ℝ) ^ k)
    (latticePt k y i + 3 / 4 * (3 : ℝ) ^ k)

/-- `S_{k,y} ⊆ Q_{k,y}`. -/
theorem partitionSupport_subset_cube (k : ℤ) (y : Fin d → ℤ) :
    partitionSupport k y ⊆ cube (latticePt k y) (k + 1) := by
  intro x hx
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  intro i
  have h := hx i (Set.mem_univ i)
  have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos _
  rw [zpow_add_one₀ (three_ne_zero' ℝ)]
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply]
  constructor <;> linarith only [h.1, h.2, h3]

theorem contDiff_partitionBump (k : ℤ) (y : Fin d → ℤ) {n : ℕ∞} :
    ContDiff ℝ n (partitionBump k y) :=
  contDiff_prod fun i _ ↦ (contDiff_upsilon.of_le (WithTop.coe_le_coe.2 le_top)).comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ i)).sub contDiff_const)

theorem partitionBump_eq_zero {k : ℤ} {y : Fin d → ℤ} {x : Vec d}
    (hx : x ∉ partitionSupport k y) : partitionBump k y x = 0 := by
  simp only [partitionSupport, Set.mem_univ_pi, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) (upsilon_eq_zero ?_)
  have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos _
  have hx : x i = 3 ^ k * ((3 : ℝ) ^ (-k) * x i) := by
    rw [zpow_neg, mul_inv_cancel_left₀ h3.ne']
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
  simp only [latticePt, Pi.smul_apply, smul_eq_mul] at hi
  rw [hx] at hi
  refine le_abs.2 (hi.symm.imp (fun h ↦ ?_) fun h ↦ ?_)
  · exact le_of_mul_le_mul_left (by linarith only [h]) h3
  · exact le_of_mul_le_mul_left (by linarith only [h]) h3

/-- The translates `υ_{k,y}` are a partition of unity on `ℝ^d`. -/
theorem hasSum_partitionBump (k : ℤ) (x : Vec d) :
    HasSum (fun y : Fin d → ℤ ↦ partitionBump k y x) 1 := by
  set t : Fin d → ℝ := fun i ↦ (3 : ℝ) ^ (-k) * x i
  set s := Fintype.piFinset fun i ↦ Finset.Ico ⌊t i⌋ (⌊t i⌋ + 2)
  have h1 : ∑ y ∈ s, partitionBump k y x = 1 := by
    simp only [partitionBump, s]
    rw [← Finset.prod_univ_sum (fun i ↦ Finset.Ico ⌊t i⌋ (⌊t i⌋ + 2))
      fun i (a : ℤ) ↦ upsilon (t i - a)]
    exact Finset.prod_eq_one fun i _ ↦ sum_upsilon_sub (t i)
  refine h1 ▸ hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
  simp only [s, Fintype.mem_piFinset, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (upsilon_sub_intCast_eq_zero hi)

/-- `g_{k,y} = (∇·j_k) υ_{k,y} - j_k ∇υ_{k,y}`, as a function of the shell `j = j_k`. -/
@[expose] noncomputable def partitionShell (j : ShellField d) (k : ℤ) (y : Fin d → ℤ) :
    Vec d → Vec d :=
  fun x ↦ partitionBump k y x • skewFieldDiv (fun z ↦ j z) x -
    matVecMul (j x) (euclideanGradient (partitionBump k y) x)

/-- `g_{k,y}` vanishes outside `S_{k,y}`. -/
theorem partitionShell_eq_zero (j : ShellField d) {k : ℤ} {y : Fin d → ℤ} {x : Vec d}
    (hx : x ∉ partitionSupport k y) : partitionShell j k y x = 0 := by
  have hclosed : IsClosed (partitionSupport k y) := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have h0 : partitionBump k y =ᶠ[nhds x] fun _ ↦ 0 :=
    Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hx) fun _ hz ↦ partitionBump_eq_zero hz
  have hgrad : euclideanGradient (partitionBump k y) x = 0 := by
    funext i
    change fderiv ℝ (partitionBump k y) x (basisVec i) = 0
    rw [h0.fderiv_eq, fderiv_fun_const]
    rfl
  rw [partitionShell, partitionBump_eq_zero hx, hgrad, zero_smul, zero_sub, neg_eq_zero]
  exact Matrix.mulVec_zero _

/-- The partition forcing `𝔊_k(φ)` of the shell `j = j_k` with the constants
`c_{k,y}(φ) = (φ)_{Q_{k,y} ∩ Ξ}` of the cube `Ξ`; a function on `Ξ`. The terms with
`Q_{k,y} ∩ Ξ = ∅` vanish on `Ξ` by `partitionShell_eq_zero` and
`partitionSupport_subset_cube`. -/
@[expose] noncomputable def partitionForcing (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ)
    (φ : Vec d → ℝ) : Vec d → Vec d :=
  fun x ↦ ∑' y : Fin d → ℤ,
    (φ x - volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ) • partitionShell j k y x

/-- `𝔊_{(l,l']} = ∑_{l < k ≤ l'} 𝔊_k`. -/
@[expose] noncomputable def partitionForcingBand (ω : ℤ → ShellField d) (l l' : ℤ) (z : Vec d)
    (mΞ : ℤ) (φ : Vec d → ℝ) : Vec d → Vec d :=
  fun x ↦ ∑ k ∈ Finset.Ioc l l', partitionForcing (ω k) k z mΞ φ x

/-- The averaged oscillation `M̄_l(φ; V)` in the cube `Ξ`. -/
@[expose] noncomputable def averagedOscillation (z : Vec d) (mΞ l : ℤ) (φ : Vec d → ℝ)
    (V : Set (Vec d)) : ℝ :=
  Real.sqrt (volumeAverage V fun x ↦
    cubeOscillation (cube x l ∩ cube z mΞ) (min l mΞ) φ ^ 2)

end AnomalousScaling.TwoLevel
