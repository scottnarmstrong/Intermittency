module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Model.Core.Cells
public import AnomalousScaling.Frozen.rotCube_isDomain
public import Algsuperdiff.Section4.Support.Dirichlet

/-!
# The observables of a window

AZ `sections/08-weighted.tex:15-20` (Definition d.wt.window: the admissible pairs `𝒜_V(a)` and the
maximal observable `S*_V`), `:36-39` (the cell moment `𝖰_V` of the cell matrices), `:46-51` (the
affine observable `S°_V`, the defect `χ_V` and `C_χ`), `:115` (the observables with cutoffs up to
the top) and `:180-188` (the robust affine observable, its mean `S̄^rob_l` and `𝖬_a`).

The effective diffusivities `σ̄_l` and the constant `C_δ` enter as variables, as in
`AnomalousScaling.normalizedSize`. `S°` and `χ` are zero for a field which is not uniformly elliptic on `W_V`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (normalizedL2On IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-! ### The maximal observable -/

/-- `(u, g) ∈ 𝒜_V(a)`: `u ∈ H¹(W_V)`, `g ∈ L²(W_V)` and `-∇·a∇u = ∇·g` weakly in `W_V`, without
boundary condition. -/
@[expose] def IsAdmissiblePair (V : Window d) (a : CoeffField d) (u : H1Function V.carrier)
    (g : Vec d → Vec d) : Prop :=
  MemVectorL2 V.carrier g ∧ IsDivFormWeakSolutionOn a V.carrier u g

/-- The maximal observable `S*_V(a) = sup {𝒞_V(∇u) : (u, g) ∈ 𝒜_V(a), 𝒩_V(u; g) ≤ 1}`. -/
@[expose] noncomputable def maximalObservable (σbar : ℤ → ℝ) (Cδ : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ)
    (V : Window d) (a : CoeffField d) : ℝ≥0∞ :=
  ⨆ (u : H1Function V.carrier) (g : Vec d → Vec d) (_ : IsAdmissiblePair V a u g)
    (_ : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≤ 1),
    ENNReal.ofReal (windowCellMoment n e' p V u.grad)

theorem le_maximalObservable {σbar : ℤ → ℝ} {Cδ : ℝ} (n : ℤ) (e' : Vec d) (p : ℝ) {V : Window d}
    {a : CoeffField d} {u : H1Function V.carrier} {g : Vec d → Vec d}
    (hu : IsAdmissiblePair V a u g)
    (hN : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≤ 1) :
    ENNReal.ofReal (windowCellMoment n e' p V u.grad) ≤ maximalObservable σbar Cδ n e' p V a :=
  le_iSup_of_le u (le_iSup_of_le g (le_iSup_of_le hu (le_iSup_of_le hN le_rfl)))

/-! ### The affine observable and the defect -/

/-- The affine observable `S°_V(a) = sup_{|ξ|=1} 𝒞_V(∇F(W_V, ξ, 0; a))`. -/
@[expose] noncomputable def affineObservable [NeZero d] (n : ℤ) (e' : Vec d) (p : ℝ)
    (V : Window d) (a : CoeffField d) : ℝ≥0∞ :=
  ⨆ (ha : IsUniformlyElliptic V.carrier a) (ξ : Vec d) (_ : vecNorm ξ = 1),
    ENNReal.ofReal (windowCellMoment n e' p V (solutionGrad V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0))

theorem affineObservable_eq [NeZero d] (n : ℤ) (e' : Vec d) (p : ℝ) {V : Window d}
    {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) :
    affineObservable n e' p V a = ⨆ (ξ : Vec d) (_ : vecNorm ξ = 1),
      ENNReal.ofReal (windowCellMoment n e' p V (solutionGrad V.carrier
        (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0)) :=
  iSup_pos ha

/-- The defect `χ_V(a) = sup_{|ξ|=1} 3^{-l} ‖F(W_V, ξ, 0; a) - ℓ_ξ‖_{L̲²(W_V)}`. -/
@[expose] noncomputable def defectObservable [NeZero d] (V : Window d) (a : CoeffField d) :
    ℝ≥0∞ :=
  ⨆ (ha : IsUniformlyElliptic V.carrier a) (ξ : Vec d) (_ : vecNorm ξ = 1),
    ENNReal.ofReal ((3 : ℝ) ^ (-V.scale) * normalizedL2On V.carrier
      (ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier
        (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0)))

theorem defectObservable_eq [NeZero d] {V : Window d} {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) :
    defectObservable V a = ⨆ (ξ : Vec d) (_ : vecNorm ξ = 1),
      ENNReal.ofReal ((3 : ℝ) ^ (-V.scale) * normalizedL2On V.carrier
        (ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier
          (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0))) :=
  iSup_pos ha

/-- `C_χ = 12^{-1/2} + √d`. -/
@[expose] noncomputable def chiConstant (d : ℕ) : ℝ := (Real.sqrt 12)⁻¹ + Real.sqrt d

/-! ### The cell moment of the cell matrices -/

/-- `𝖰_V = ⨍_{y ∈ 3^nℤ^d ∩ I_V} |Q^t_{W_V,y} e'|^p` for `V = (I, x, l)`, `x = 3^n z`; the cells
are indexed by `y = 3^n z'`. -/
@[expose] noncomputable def windowCellMatrixMoment [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ}
    (hl : n + 2 ≤ l) (z : Fin d → ℤ) (e' : Vec d) (p : ℝ) (ω : ℤ → ShellField d) : ℝ :=
  (∑ᶠ y : {z' : Fin d → ℤ | z' - z ∈ cellIndex d n (l - 2)},
      vecNorm (matVecMul (matTranspose (cellMatrix hν hl y.2 ω)) e') ^ p) /
    (cellIndex d n (l - 2)).ncard

/-! ### Cutoffs up to the top -/

/-- `S^♭_w = max_{l_w ≤ l' ≤ l̄} S*_w(a_{l'})`. -/
@[expose] noncomputable def flatObservable (σbar : ℤ → ℝ) (Cδ ν : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ)
    (top : ℤ) (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (Finset.Icc w.scale top).sup fun l ↦
    maximalObservable σbar Cδ n e' p w (coeffField ν l ω)

/-- `S^{°♭}_w = max_{l_w ≤ l' ≤ l̄} S°_w(a_{l'})`. -/
@[expose] noncomputable def flatAffineObservable [NeZero d] (ν : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ)
    (top : ℤ) (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (Finset.Icc w.scale top).sup fun l ↦ affineObservable n e' p w (coeffField ν l ω)

/-! ### The robust affine observable -/

/-- `S^rob_w = sup {𝒞_w(∇F(W_w, ξ, 0; a_l + K)) : |ξ| = 1, K ∈ 𝒦_w(2θ₁)}`. -/
@[expose] noncomputable def robustObservable [NeZero d] (ν γ θ₁ : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ)
    (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ K ∈ w.perturbations γ (2 * θ₁),
    affineObservable n e' p w fun y ↦ coeffField ν w.scale ω y + K y

/-- `S̄^rob_l`: the mean of `S^rob` at the window `(I, 0, l)`. -/
@[expose] noncomputable def robustMean [NeZero d] (M : ABKModel d) (ν γ θ₁ : ℝ) (n : ℤ)
    (e' : Vec d) (p : ℝ) (l : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, robustObservable ν γ θ₁ n e' p (baseWindow d l) ω ∂M.P.toMeasure

/-- `𝖬_a = max {1, S̄^rob_{m_1}, …, S̄^rob_{m_a}}`; it is `1` for `a ≤ 0`. -/
@[expose] noncomputable def robustMax [NeZero d] (M : ABKModel d) (ν γ θ₁ : ℝ) (n : ℤ)
    (h r : ℕ) (e' : Vec d) (p : ℝ) (a : ℤ) : ℝ≥0∞ :=
  max 1 ((Finset.Icc 1 a).sup fun a' ↦ robustMean M ν γ θ₁ n e' p (residueScale n h r a'))

theorem robustMax_of_nonpos [NeZero d] (M : ABKModel d) (ν γ θ₁ : ℝ) (n : ℤ) (h r : ℕ)
    (e' : Vec d) (p : ℝ) {a : ℤ} (ha : a ≤ 0) : robustMax M ν γ θ₁ n h r e' p a = 1 := by
  rw [robustMax, Finset.Icc_eq_empty (by lia), Finset.sup_empty, bot_eq_zero]
  exact max_eq_left zero_le_one

end AnomalousScaling.Weighted
