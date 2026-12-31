module

public import AnomalousScaling.Model.Core.Rotation
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Shell fields with a smooth compactly supported Laplacian potential

Step B2 of `sections/13-bshells.tex`. If `Φ` is a smooth compactly supported skew matrix field and
`f = ΔΦ`, then `w[ξ] = -∇·(Φξ)` solves `-Δw = ∇·(fξ)` with zero trace on every open set which
contains the support of `Φ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The partial derivative `∂_a f` of a scalar function. -/
@[expose] noncomputable def coordDeriv (a : Fin d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  fderiv ℝ f x (Pi.single a 1)

theorem contDiff_coordDeriv {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin d) :
    ContDiff ℝ ∞ (coordDeriv a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem tsupport_coordDeriv_subset (f : Vec d → ℝ) (a : Fin d) :
    tsupport (coordDeriv a f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

theorem hasCompactSupport_coordDeriv {f : Vec d → ℝ} (hf : HasCompactSupport f) (a : Fin d) :
    HasCompactSupport (coordDeriv a f) :=
  hf.fderiv_apply ℝ _

private theorem coordDeriv_comm {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (a c : Fin d) :
    coordDeriv a (coordDeriv c f) = coordDeriv c (coordDeriv a f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h (a c : Fin d) (x : Vec d) : coordDeriv a (coordDeriv c f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single c 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single c 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply (hd.differentiable (by simp) x) (differentiableAt_const _)]
    simp
  funext x
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (a : Fin d) (x : Vec d) :
    coordDeriv a (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordDeriv a (f i) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum fun i hi ↦ (hf i hi).differentiable (by simp) x]
  simp

theorem coordDeriv_mul_const {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (a : Fin d)
    (x : Vec d) : coordDeriv a (fun y ↦ f y * c) x = coordDeriv a f x * c := by
  unfold coordDeriv
  rw [fderiv_mul_const (hf.differentiable (by simp) x)]
  simp [mul_comm]

open scoped Matrix.Norms.Elementwise in
/-- A shell field from a skew matrix field with `C²` entries. -/
@[expose] noncomputable def shellOfEntries (A : Vec d → Mat d)
    (hA : ∀ a b, ContDiff ℝ 2 fun x ↦ A x a b) (hs : ∀ x a b, A x a b = -A x b a) :
    ShellField d :=
  have h : ContDiff ℝ 2 A := contDiff_pi.2 fun a ↦ contDiff_pi.2 fun b ↦ hA a b
  have h1 : ContDiff ℝ 1 (fderiv ℝ A) := h.fderiv_right (by norm_num)
  ⟨(⟨A, h.continuous⟩, ⟨fderiv ℝ A, h1.continuous⟩,
      ⟨fderiv ℝ (fderiv ℝ A), h1.continuous_fderiv (by norm_num)⟩),
    fun x ↦ (h.differentiable (by norm_num) x).hasFDerivAt,
    fun x ↦ (h1.differentiable (by norm_num) x).hasFDerivAt, hs⟩

@[simp] theorem shellOfEntries_apply (A : Vec d → Mat d)
    (hA : ∀ a b, ContDiff ℝ 2 fun x ↦ A x a b) (hs : ∀ x a b, A x a b = -A x b a) (x : Vec d) :
    shellOfEntries A hA hs x = A x := rfl

/-- The entrywise Laplacian `ΔΦ` of a matrix field. -/
@[expose] noncomputable def entryLaplacian (Φ : Vec d → Mat d) (x : Vec d) : Mat d :=
  fun a b ↦ ∑ c, coordDeriv c (coordDeriv c fun y ↦ Φ y a b) x

theorem contDiff_entryLaplacian {Φ : Vec d → Mat d} (hΦ : ∀ a b, ContDiff ℝ ∞ fun x ↦ Φ x a b)
    (a b : Fin d) : ContDiff ℝ ∞ fun x ↦ entryLaplacian Φ x a b :=
  ContDiff.sum fun c _ ↦ contDiff_coordDeriv (contDiff_coordDeriv (hΦ a b) c) c

theorem entryLaplacian_skew {Φ : Vec d → Mat d} (hs : ∀ x a b, Φ x a b = -Φ x b a)
    (x : Vec d) (a b : Fin d) : entryLaplacian Φ x a b = -entryLaplacian Φ x b a := by
  have h : (fun y ↦ Φ y a b) = -fun y ↦ Φ y b a := funext fun y ↦ hs y a b
  have hneg (c : Fin d) (f : Vec d → ℝ) : coordDeriv c (-f) = -coordDeriv c f := by
    funext y
    simp [coordDeriv, fderiv_neg]
  simp only [entryLaplacian, h, hneg, Pi.neg_apply, Finset.sum_neg_distrib]

/-- The scalar function `w[ξ] = -∇·(Φξ)`. -/
@[expose] noncomputable def potentialSolution (Φ : Vec d → Mat d) (ξ x : Vec d) : ℝ :=
  ∑ a, ∑ b, coordDeriv a (fun y ↦ Φ y a b) x * -ξ b

theorem contDiff_potentialSolution {Φ : Vec d → Mat d}
    (hΦ : ∀ a b, ContDiff ℝ ∞ fun x ↦ Φ x a b) (ξ : Vec d) :
    ContDiff ℝ ∞ (potentialSolution Φ ξ) :=
  ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ (contDiff_coordDeriv (hΦ a b) a).mul contDiff_const

/-- The gradient of `w[ξ]` in terms of the second derivatives of the potential. -/
theorem coordDeriv_potentialSolution {Φ : Vec d → Mat d}
    (hΦ : ∀ a b, ContDiff ℝ ∞ fun x ↦ Φ x a b) (ξ : Vec d) (c : Fin d) (x : Vec d) :
    coordDeriv c (potentialSolution Φ ξ) x =
      ∑ a, ∑ b, coordDeriv c (coordDeriv a fun y ↦ Φ y a b) x * -ξ b := by
  have h (a b : Fin d) : ContDiff ℝ ∞ fun y ↦ coordDeriv a (fun y ↦ Φ y a b) y * -ξ b :=
    (contDiff_coordDeriv (hΦ a b) a).mul contDiff_const
  unfold potentialSolution
  rw [coordDeriv_sum _ fun a _ ↦ ContDiff.sum fun b _ ↦ h a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [coordDeriv_sum _ fun b _ ↦ h a b]
  exact Finset.sum_congr rfl fun b _ ↦ coordDeriv_mul_const (contDiff_coordDeriv (hΦ a b) a) _ c x

/-- `-Δw[ξ] = ∇·(ΔΦ ξ)`, pointwise. -/
private theorem laplacian_potentialSolution {Φ : Vec d → Mat d}
    (hΦ : ∀ a b, ContDiff ℝ ∞ fun x ↦ Φ x a b) (ξ : Vec d) (x : Vec d) :
    ∑ c, coordDeriv c (coordDeriv c (potentialSolution Φ ξ)) x =
      -∑ a, coordDeriv a (fun y ↦ matVecMul (entryLaplacian Φ y) ξ a) x := by
  have h2 (a b c : Fin d) : ContDiff ℝ ∞ (coordDeriv c (coordDeriv a fun y ↦ Φ y a b)) :=
    contDiff_coordDeriv (contDiff_coordDeriv (hΦ a b) a) c
  have hL (c : Fin d) : coordDeriv c (coordDeriv c (potentialSolution Φ ξ)) x =
      ∑ a, ∑ b, coordDeriv c (coordDeriv c (coordDeriv a fun y ↦ Φ y a b)) x * -ξ b := by
    rw [show coordDeriv c (potentialSolution Φ ξ) = _ from
      funext (coordDeriv_potentialSolution hΦ ξ c),
      coordDeriv_sum _ fun a _ ↦ ContDiff.sum fun b _ ↦ (h2 a b c).mul contDiff_const]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coordDeriv_sum _ fun b _ ↦ (h2 a b c).mul contDiff_const]
    exact Finset.sum_congr rfl fun b _ ↦ coordDeriv_mul_const (h2 a b c) _ c x
  have hR (a : Fin d) : coordDeriv a (fun y ↦ matVecMul (entryLaplacian Φ y) ξ a) x =
      ∑ b, ∑ c, coordDeriv c (coordDeriv c (coordDeriv a fun y ↦ Φ y a b)) x * ξ b := by
    change coordDeriv a (fun y ↦ ∑ b, entryLaplacian Φ y a b * ξ b) x = _
    rw [coordDeriv_sum _ fun b _ ↦ (contDiff_entryLaplacian hΦ a b).mul contDiff_const]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [coordDeriv_mul_const (contDiff_entryLaplacian hΦ a b), ← Finset.sum_mul]
    congr 1
    unfold entryLaplacian
    rw [coordDeriv_sum _ fun c _ ↦ contDiff_coordDeriv (contDiff_coordDeriv (hΦ a b) c) c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [coordDeriv_comm (contDiff_coordDeriv (hΦ a b) c) a c, coordDeriv_comm (hΦ a b) a c]
  simp only [hL, hR, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm)

/-- Integration by parts of a smooth compactly supported function against a weak gradient. -/
private theorem integral_mul_grad {U : Set (Vec d)} (φ : H1Function U) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (i : Fin d) :
    ∫ x in U, ψ x * φ.grad x i = -∫ x in U, coordDeriv i ψ x * φ.toFun x := by
  have h := φ.hasWeakGradient i ψ hψ hc hs
  change (∫ x in U, φ.toFun x * coordDeriv i ψ x) = -∫ x in U, φ.grad x i * ψ x at h
  simp only [mul_comm (ψ _), mul_comm (coordDeriv i ψ _)]
  rw [h, neg_neg]

private theorem integrable_mul_grad {U : Set (Vec d)} (φ : H1Function U) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (i : Fin d) :
    Integrable (fun x ↦ ψ x * φ.grad x i) (volume.restrict U) :=
  ((hψ.memLp_of_hasCompactSupport (p := 2) hc).restrict U).integrable_mul (φ.gradMemL2 i)

private theorem integrable_mul_toFun {U : Set (Vec d)} (φ : H1Function U) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x ↦ ψ x * φ.toFun x) (volume.restrict U) :=
  ((hψ.memLp_of_hasCompactSupport (p := 2) hc).restrict U).integrable_mul φ.memL2

private theorem hasCompactSupport_finsetSum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (K : Set (Vec d)) (hK : IsCompact K) (hf : ∀ i ∈ s, tsupport (f i) ⊆ K) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) ∧ tsupport (fun x ↦ ∑ i ∈ s, f i x) ⊆ K := by
  have h : tsupport (fun x ↦ ∑ i ∈ s, f i x) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra hxK
    exact hx (Finset.sum_eq_zero fun i hi ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hf i hi h))
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) h, h⟩

/-- The support of `w[ξ]`. -/
theorem potentialSolution_support {Φ : Vec d → Mat d} {K : Set (Vec d)} (hK : IsCompact K)
    (hsupp : ∀ a b, tsupport (fun x ↦ Φ x a b) ⊆ K) (ξ : Vec d) :
    HasCompactSupport (potentialSolution Φ ξ) ∧ tsupport (potentialSolution Φ ξ) ⊆ K :=
  hasCompactSupport_finsetSum _ K hK fun a _ ↦ (hasCompactSupport_finsetSum _ K hK fun b _ ↦
    tsupport_mul_subset_left.trans ((tsupport_coordDeriv_subset _ a).trans (hsupp a b))).2

/-- Step B2: `w[ξ] = -∇·(Φξ)` is the zero-trace solution of `-Δw = ∇·(ΔΦ ξ)`. -/
theorem isDivFormWeakSolutionOn_potentialSolution {Φ : Vec d → Mat d}
    (hΦ : ∀ a b, ContDiff ℝ ∞ fun x ↦ Φ x a b) {K U : Set (Vec d)} (hK : IsCompact K)
    (hsupp : ∀ a b, tsupport (fun x ↦ Φ x a b) ⊆ K) (hU : IsOpen U) (hKU : K ⊆ U) (ξ : Vec d) :
    IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U
      (H10Function.ofContDiff hU (contDiff_potentialSolution hΦ ξ)
        (potentialSolution_support hK hsupp ξ).1
        ((potentialSolution_support hK hsupp ξ).2.trans hKU)).toH1Function
      (fun x ↦ matVecMul (entryLaplacian Φ x) ξ) := by
  intro φ
  set w := potentialSolution Φ ξ
  have hw : ContDiff ℝ ∞ w := contDiff_potentialSolution hΦ ξ
  obtain ⟨hwc, hws⟩ := potentialSolution_support hK hsupp ξ
  let g (a : Fin d) (x : Vec d) : ℝ := matVecMul (entryLaplacian Φ x) ξ a
  have hg (a : Fin d) : ContDiff ℝ ∞ (g a) :=
    ContDiff.sum fun b _ ↦ (contDiff_entryLaplacian hΦ a b).mul contDiff_const
  have hgs (a : Fin d) : HasCompactSupport (g a) ∧ tsupport (g a) ⊆ K :=
    hasCompactSupport_finsetSum _ K hK fun b _ ↦ tsupport_mul_subset_left.trans
      (hasCompactSupport_finsetSum _ K hK fun c _ ↦ (tsupport_coordDeriv_subset _ c).trans
        ((tsupport_coordDeriv_subset _ c).trans (hsupp a b))).2
  have hw1 (c : Fin d) : ContDiff ℝ ∞ (coordDeriv c w) := contDiff_coordDeriv hw c
  have hw1c (c : Fin d) : HasCompactSupport (coordDeriv c w) := hasCompactSupport_coordDeriv hwc c
  have hleft : (∫ x in U, vecDot (matVecMul (1 : Mat d) (fun i ↦ coordDeriv i w x))
      (φ.toH1Function.grad x)) =
      -∫ x in U, (∑ c, coordDeriv c (coordDeriv c w) x) * φ.toH1Function.toFun x := by
    simp only [show ∀ a : Vec d, matVecMul (1 : Mat d) a = a from Matrix.one_mulVec, vecDot,
      Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ ↦ integrable_mul_grad _ (hw1 c).continuous (hw1c c) c,
      integral_finsetSum _ fun c _ ↦ integrable_mul_toFun _
        (contDiff_coordDeriv (hw1 c) c).continuous (hasCompactSupport_coordDeriv (hw1c c) c),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ integral_mul_grad _ (hw1 c) (hw1c c)
      ((tsupport_coordDeriv_subset _ c).trans (hws.trans hKU)) c
  have hright : (∫ x in U, vecDot (fun a ↦ g a x) (φ.toH1Function.grad x)) =
      -∫ x in U, (∑ a, coordDeriv a (g a) x) * φ.toH1Function.toFun x := by
    simp only [vecDot, Finset.sum_mul]
    rw [integral_finsetSum _ fun a _ ↦ integrable_mul_grad _ (hg a).continuous (hgs a).1 a,
      integral_finsetSum _ fun a _ ↦ integrable_mul_toFun _
        (contDiff_coordDeriv (hg a) a).continuous (hasCompactSupport_coordDeriv (hgs a).1 a),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ integral_mul_grad _ (hg a) (hgs a).1
      ((hgs a).2.trans hKU) a
  change (∫ x in U, vecDot (matVecMul (1 : Mat d) (fun i ↦ coordDeriv i w x))
      (φ.toH1Function.grad x)) =
    -∫ x in U, vecDot (fun a ↦ g a x) (φ.toH1Function.grad x)
  rw [hleft, hright, neg_neg, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change -((∑ c, coordDeriv c (coordDeriv c w) x) * _) = _
  rw [laplacian_potentialSolution hΦ ξ x]
  simp [g]

end QuenchedIntermittency.ShellGrowth
