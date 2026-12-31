module

public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.LinearAlgebra.UnitaryGroup
import MatrixChaos.Tensor.Class.Symmetries
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Classification of trace-free isotropic covariances

Trace contracts the three-coefficient form to two parameters. The squares of the
sum and difference of opposite off-diagonal entries give their nonnegativity.
-/

public section

open MeasureTheory Matrix

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem sum_covTensor_trace_zero [IsProbabilityMeasure P] (hG : IsCentredL2 P G)
    (htr : ∀ᵐ ω ∂P, (G ω).trace = 0) (a : Fin d) :
    ∑ i, covTensor P G i i a a = 0 := by
  have hint (i : Fin d) : Integrable (fun ω => G ω i i * G ω a a) P :=
    (hG i i).1.integrable_mul (hG a a).1
  unfold covTensor
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [← Finset.sum_mul]
  change (∫ ω, (G ω).trace * G ω a a ∂P) = 0
  calc
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae (by filter_upwards [htr] with ω hω; simp [hω])
    _ = 0 := (integral_const (μ := P) (0 : ℝ)).trans (by rw [probReal_univ, one_smul])

private theorem covTensor_offdiag_nonneg (hG : IsCentredL2 P G)
    {a b : Fin d} (hdiag : covTensor P G b a b a = covTensor P G a b a b) (t : ℝ) :
    0 ≤ covTensor P G a b a b + 2 * t * covTensor P G a b b a +
      t ^ 2 * covTensor P G a b a b := by
  let f : Ω → ℝ := fun ω => G ω a b
  let g : Ω → ℝ := fun ω => G ω b a
  have hf : MemLp f 2 P := (hG a b).1
  have hg : MemLp g 2 P := (hG b a).1
  have hff : Integrable (fun ω => f ω * f ω) P := hf.integrable_mul hf
  have hfg : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have hgg : Integrable (fun ω => g ω * g ω) P := hg.integrable_mul hg
  calc
    0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    _ = ∫ ω, f ω * f ω + (2 * t) * (f ω * g ω) + t ^ 2 * (g ω * g ω) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    _ = _ := by
      have hsum : Integrable (fun ω => f ω * f ω + (2 * t) * (f ω * g ω)) P :=
        hff.add (hfg.const_mul (2 * t))
      rw [integral_add hsum (hgg.const_mul (t ^ 2)),
        integral_add hff (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul]
      change _ + _ + t ^ 2 * covTensor P G b a b a = _
      rw [hdiag]
      rfl

/-- A trace-free, orthogonally invariant covariance is isotropic with nonnegative parameters. -/
theorem covTensor_exists_isoTensor [IsProbabilityMeasure P] (hd : 2 ≤ d) (hG : IsCentredL2 P G)
    (htr : ∀ᵐ ω ∂P, (G ω).trace = 0)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      covTensor P (fun ω => R * G ω * Rᵀ) = covTensor P G) :
    ∃ s o : ℝ, 0 ≤ s ∧ 0 ≤ o ∧ covTensor P G = isoTensor d s o := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let A := covTensor P G a b a b
  let B := covTensor P G a b b a
  let C := covTensor P G a a b b
  have hform := covTensor_three_coefficients hG hinv hab
  have htrace : A + B + (d : ℝ) * C = 0 := by
    calc
      _ = ∑ i : Fin d, (A * (if i = a ∧ i = a then 1 else 0) +
          B * (if i = a ∧ i = a then 1 else 0) + C * (if i = i ∧ a = a then 1 else 0)) := by
        simp [Finset.sum_add_distrib, mul_ite]
      _ = ∑ i : Fin d, covTensor P G i i a a :=
        Finset.sum_congr rfl fun i _ => (hform i i a a).symm
      _ = 0 := sum_covTensor_trace_zero hG htr a
  have hdiag : covTensor P G b a b a = A := by
    simpa [A, hab, hab.symm] using hform b a b a
  have hS : 0 ≤ A + B := by
    have h := covTensor_offdiag_nonneg hG hdiag 1
    change 0 ≤ A + 2 * 1 * B + 1 ^ 2 * A at h
    linarith only [h]
  have hO : 0 ≤ A - B := by
    have h := covTensor_offdiag_nonneg hG hdiag (-1)
    change 0 ≤ A + 2 * (-1) * B + (-1) ^ 2 * A at h
    linarith only [h]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith only [hdR]
  have hd1 : 0 < (d : ℝ) - 1 := by linarith only [hdR]
  have hd2 : 0 < (d : ℝ) + 2 := by linarith only [hdR]
  let s := (A + B) * ((d : ℝ) - 1) * (d + 2) / (2 * d)
  let o := (A - B) * ((d : ℝ) - 1) / 2
  have hs : lambdaS d s = A + B := by
    dsimp [lambdaS, s]
    field_simp
  have ho : lambdaOmega d o = A - B := by
    dsimp [lambdaOmega, o]
    field_simp
  have hC : C = -(A + B) / (d : ℝ) := by
    apply (eq_div_iff hd0.ne').2
    linarith only [htrace]
  refine ⟨s, o, by dsimp [s]; positivity, by dsimp [o]; positivity, ?_⟩
  funext i j k l
  rw [hform, isoTensor, hs, ho]
  change A * (if i = k ∧ j = l then 1 else 0) + B * (if i = l ∧ j = k then 1 else 0) +
    C * (if i = j ∧ k = l then 1 else 0) = _
  have hδ (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then 1 else 0 : ℝ) = (if p then 1 else 0) * (if q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  simp only [hδ, hC, neg_div]
  ring

/-- Two distinct-coordinate entries determine the parameters of an isotropic tensor. -/
theorem isoTensor_parameters_eq (hd : 2 ≤ d) {s o s' o' : ℝ}
    (h : isoTensor d s o = isoTensor d s' o') : s = s' ∧ o = o' := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have hA := congrFun (congrFun (congrFun (congrFun h a) b) a) b
  have hB := congrFun (congrFun (congrFun (congrFun h a) b) b) a
  simp [isoTensor, hab, hab.symm] at hA hB
  have hs : lambdaS d s = lambdaS d s' := by linarith only [hA, hB]
  have ho : lambdaOmega d o = lambdaOmega d o' := by linarith only [hA, hB]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith only [hdR]
  have hd1 : 0 < (d : ℝ) - 1 := by linarith only [hdR]
  have hd2 : 0 < (d : ℝ) + 2 := by linarith only [hdR]
  unfold lambdaS at hs
  unfold lambdaOmega at ho
  field_simp at hs ho
  exact ⟨hs, ho⟩

end MatrixChaos.Tensor
