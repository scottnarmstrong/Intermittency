module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Frozen.Section24.MatrixSecondDerivativeNorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Weighted families of cubes and the size of a skew field

AZ §5.4 (`sections/05-preliminaries.tex:129-136`): weighted families `𝒜`, the error `ℰ_𝒜`, the
identity `ℰ_s = ℰ_𝒜` and the size `‖K‖_(l)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Section24
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- A weighted family: finite sets `A k` of rotated cubes of scale `k`, for the integers `k` up to
a largest one, and weights `w k ≥ 0` (zero above it) with `∑ w k < ∞`. -/
@[expose] def IsWeightedFamily (A : ℤ → Set (Set (Vec d))) (w : ℤ → ℝ) : Prop :=
  (∃ top : ℤ, ∀ k, top < k → A k = ∅ ∧ w k = 0) ∧ (∀ k, (A k).Finite) ∧
    (∀ k, ∀ Q ∈ A k, ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ x, Q = rotCube R x k) ∧
    (∀ k, 0 ≤ w k) ∧ Summable w

/-- Closed under subdivision: `𝒬_{k'}(Q) ⊆ A k'` whenever `Q ∈ A k` and `k' ≤ k`. -/
@[expose] def IsSubdivisionClosed (A : ℤ → Set (Set (Vec d))) : Prop :=
  ∀ k, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ x, rotCube R x k ∈ A k →
    ∀ k' ≤ k, triadicSubcubes R x k k' ⊆ A k'

/-- `ℰ_𝒜(a, σ) = (∑_k w_k max_{Q ∈ A_k} 𝔍(Q; a, σ))^{1/2}`, empty maxima being zero. -/
@[expose] noncomputable def familyError (A : ℤ → Set (Set (Vec d))) (w : ℤ → ℝ)
    (a : CoeffField d) (σ : ℝ) : ℝ :=
  Real.sqrt (∑' k, w k * sSup ((fun Q ↦ coarseJ Q a σ) '' A k))

/-- The cubes `𝒬_k(Q)`, `k ≤ l`, of `Q = R(x + □_l)`. -/
@[expose] def subcubeFamily (R : Mat d) (x : Vec d) (l : ℤ) : ℤ → Set (Set (Vec d)) :=
  fun k ↦ if k ≤ l then triadicSubcubes R x l k else ∅

/-- The weights `(1 - 3^{-2s}) 3^{-2s(l-k)}`, `k ≤ l`, of `ℰ_s`. -/
@[expose] noncomputable def scaleWeight (s : ℝ) (l : ℤ) : ℤ → ℝ :=
  fun k ↦ if k ≤ l then (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((l - k : ℤ) : ℝ))
    else 0

/-- **`05:133`**: `ℰ_s(Q;a,σ) = ℰ_𝒜(a,σ)` when `A_k = 𝒬_k(Q)` and `w_k` are the weights
of `ℰ_s`. -/
theorem homogErrorS_eq_familyError [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    homogErrorS s R x l a σ = familyError (subcubeFamily R x l) (scaleWeight s l) a σ := by
  have h := hasSum_homogErrorS_sq hR ha hs hσ
  have hinj : Function.Injective fun n : ℕ ↦ l - (n : ℤ) := fun m n hmn ↦ by
    simp only at hmn
    lia
  have hsupp : ∀ k, k ∉ Set.range (fun n : ℕ ↦ l - (n : ℤ)) →
      scaleWeight s l k * sSup ((fun Q ↦ coarseJ Q a σ) '' subcubeFamily R x l k) = 0 := by
    intro k hk
    have hkl : ¬ k ≤ l := fun hkl ↦ hk ⟨(l - k).toNat, by
      simp only [Int.toNat_of_nonneg (sub_nonneg.2 hkl)]
      lia⟩
    rw [scaleWeight, ite_eq_right hkl, zero_mul]
  have h' : HasSum
      (fun k ↦ scaleWeight s l k * sSup ((fun Q ↦ coarseJ Q a σ) '' subcubeFamily R x l k))
      (homogErrorS s R x l a σ ^ 2) := by
    refine (hinj.hasSum_iff hsupp).1 (h.congr_fun fun n ↦ ?_)
    have hn : l - (n : ℤ) ≤ l := by lia
    simp only [Function.comp, scaleWeight, subcubeFamily, ite_eq_left hn, sub_sub_cancel,
      Int.cast_natCast]
  rw [familyError, h'.tsum_eq, Real.sqrt_sq (homogErrorS_nonneg hs ..)]

/-- `K` is a skew field of class `W^{2,∞}(U)` on a convex open `U`: the representative which is
differentiable with Lipschitz derivative. -/
@[expose] def IsSkewW2Infty (U : Set (Vec d)) (K : Vec d → Mat d) : Prop :=
  (∀ x ∈ U, matTranspose (K x) = -K x) ∧ (∀ x ∈ U, DifferentiableAt ℝ K x) ∧
    ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ K) U

/-- **`05:134-136`**: `‖K‖_(l) = σ^{-1}(3^l ‖∇K‖_{L^∞(U)} + 3^{2l} ‖∇²K‖_{L^∞(U)})`, with ABK26's
norms of the derivative tensors. -/
@[expose] noncomputable def skewSize (σ : ℝ) (l : ℤ) (U : Set (Vec d)) (K : Vec d → Mat d) :
    ℝ≥0∞ :=
  ENNReal.ofReal σ⁻¹ *
    (ENNReal.ofReal ((3 : ℝ) ^ l) *
        essSup (fun x ↦ ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x))) (volume.restrict U) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * l)) *
        essSup (fun x ↦ ENNReal.ofReal (matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)))
          (volume.restrict U))

end AnomalousScaling
