module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-! # Squared Frobenius energy for independent matrix updates -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos.EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem sq_frobNorm_eq (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [frobNorm, frob, trace]
  simp only [diag_apply, mul_apply, transpose_apply, ← pow_two]
  exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans Finset.sum_comm

/-- The expected squared Frobenius norm. In energy estimates, integrability is supplied
by the entrywise square-integrability hypotheses. -/
@[expose] noncomputable def energy (P : Measure Ω) (X : Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ ω, frobNorm (X ω) ^ 2 ∂P

/-- Entrywise square integrability implies integrability of the squared Frobenius norm. -/
theorem integrable_sq_frobNorm {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) :
    Integrable (fun ω => frobNorm (X ω) ^ 2) P := by
  simp_rw [sq_frobNorm_eq]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hX i j).integrable_sq

/-- The squared Frobenius energy is the sum of the entrywise second moments. -/
theorem energy_eq_sum {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) :
    energy P X = ∑ i, ∑ j, ∫ ω, X ω i j ^ 2 ∂P := by
  simp only [energy, sq_frobNorm_eq]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hX i j).integrable_sq]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ fun j _ => (hX i j).integrable_sq

/-- Each entry's second moment is bounded by the squared Frobenius energy. -/
theorem entry_sq_le_energy {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) (i j : Fin d) :
    (∫ ω, X ω i j ^ 2 ∂P) ≤ energy P X := by
  refine integral_mono (hX i j).integrable_sq (integrable_sq_frobNorm hX) fun ω => ?_
  rw [sq_frobNorm_eq]
  exact (Finset.single_le_sum (f := fun k => X ω i k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

/-- The energy is nonnegative. -/
theorem energy_nonneg (X : Ω → Matrix (Fin d) (Fin d) ℝ) : 0 ≤ energy P X :=
  integral_nonneg fun _ => sq_nonneg _

private theorem sq_frobNorm_mul_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A * B) ^ 2 ≤ frobNorm A ^ 2 * frobNorm B ^ 2 := by
  let := Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
  have heq (M : Matrix (Fin d) (Fin d) ℝ) : ‖M‖ = frobNorm M := by
    rw [Matrix.frobenius_norm_def, frobNorm, frob, trace]
    simp only [diag_apply, mul_apply, transpose_apply, Real.norm_eq_abs, ← pow_two]
    rw [Finset.sum_comm (f := fun i j => M j i ^ 2)]
    simp only [Real.sqrt_eq_rpow, one_div]
    norm_num
  have hm := Matrix.frobenius_norm_mul A B
  rw [heq, heq, heq] at hm
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2

private theorem measurable_sq_frobNorm : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M ^ 2 := by
  simp only [sq_frobNorm_eq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const 2

private theorem measurable_mat_entry (i j : Fin d) : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- The entries of a product of independent square-integrable matrices are square-integrable. -/
theorem memLp_indep_mul {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} (h : IndepFun X Y P)
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P) (i j : Fin d) :
    MemLp (fun ω => (X ω * Y ω) i j) 2 P := by
  simp only [mul_apply]
  refine memLp_finsetSum _ fun k _ => ?_
  have hi := h.comp ((measurable_mat_entry i k).pow_const 2)
    ((measurable_mat_entry k j).pow_const 2)
  refine (memLp_two_iff_integrable_sq
    ((hX i k).aestronglyMeasurable.mul (hY k j).aestronglyMeasurable)).2 ?_
  change Integrable (fun ω => (X ω i k * Y ω k j) ^ 2) P
  simp only [mul_pow]
  exact hi.integrable_mul (hX i k).integrable_sq (hY k j).integrable_sq

/-- The energy of a product of independent matrices is at most the product of their energies. -/
theorem energy_indep_mul_le {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} (h : IndepFun X Y P)
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P) :
    energy P (fun ω => X ω * Y ω) ≤ energy P X * energy P Y := by
  have hi := h.comp measurable_sq_frobNorm measurable_sq_frobNorm
  have hx := integrable_sq_frobNorm hX
  have hy := integrable_sq_frobNorm hY
  exact (integral_mono (integrable_sq_frobNorm (memLp_indep_mul h hX hY))
    (hi.integrable_mul hx hy) (fun ω => sq_frobNorm_mul_le (X ω) (Y ω))).trans_eq
    (hi.integral_fun_mul_eq_mul_integral hx.aestronglyMeasurable hy.aestronglyMeasurable)


/-- A centred independent left factor gives a product with centred entries. -/
theorem integral_entry_indep_mul_eq_zero {U Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : IndepFun U Y P) (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, U ω i j ∂P = 0) (i j : Fin d) :
    ∫ ω, (U ω * Y ω) i j ∂P = 0 := by
  simp only [mul_apply]
  have hint (k : Fin d) : Integrable (fun ω => U ω i k * Y ω k j) P :=
    (hU i k).integrable_mul (hY k j)
  rw [integral_finsetSum _ fun k _ => hint k]
  apply Finset.sum_eq_zero
  intro k _
  have hi := h.comp (measurable_mat_entry i k) (measurable_mat_entry k j)
  exact (hi.integral_fun_mul_eq_mul_integral (hU i k).aestronglyMeasurable
    (hY k j).aestronglyMeasurable).trans (by simp only [Function.comp_apply, hmean, zero_mul])

/-- An update with an independent centred left factor is orthogonal to the past entrywise. -/
theorem integral_entry_cross_indep_mul_eq_zero
    {U X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    [IsProbabilityMeasure P] (h : IndepFun U (fun ω => (X ω, Y ω)) P)
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, U ω i j ∂P = 0) (i j : Fin d) :
    ∫ ω, X ω i j * (U ω * Y ω) i j ∂P = 0 := by
  have heq (ω : Ω) : X ω i j * (U ω * Y ω) i j =
      ∑ k, U ω i k * (X ω i j * Y ω k j) := by
    rw [mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [heq]
  have hi (k : Fin d) := h.comp (measurable_mat_entry i k)
    (((measurable_mat_entry i j).comp measurable_fst).mul
      ((measurable_mat_entry k j).comp measurable_snd))
  have hxy (k : Fin d) : Integrable (fun ω => X ω i j * Y ω k j) P :=
    (hX i j).integrable_mul (hY k j)
  have hint (k : Fin d) : Integrable (fun ω => U ω i k * (X ω i j * Y ω k j)) P :=
    (hi k).integrable_mul ((hU i k).integrable one_le_two) (hxy k)
  rw [integral_finsetSum _ fun k _ => hint k]
  apply Finset.sum_eq_zero
  intro k _
  exact ((hi k).integral_fun_mul_eq_mul_integral (hU i k).aestronglyMeasurable
    (hxy k).aestronglyMeasurable).trans (by simp only [Function.comp_apply, hmean, zero_mul])

/-- Orthogonal square-integrable updates add their energies. -/
theorem energy_add_of_orthogonal {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (hXY : ∀ i j, ∫ ω, X ω i j * Y ω i j ∂P = 0) :
    energy P (fun ω => X ω + Y ω) = energy P X + energy P Y := by
  have hsum i j : MemLp (fun ω => (X ω + Y ω) i j) 2 P := (hX i j).add (hY i j)
  rw [energy_eq_sum hsum, energy_eq_sum hX, energy_eq_sum hY, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.add_apply, add_sq, mul_assoc]
  have hxy : Integrable (fun ω => X ω i j * Y ω i j) P :=
    (hX i j).integrable_mul (hY i j)
  have hadd : Integrable (fun ω => X ω i j ^ 2 + 2 * (X ω i j * Y ω i j)) P :=
    (hX i j).integrable_sq.add (hxy.const_mul 2)
  rw [integral_add hadd (hY i j).integrable_sq,
    integral_add (hX i j).integrable_sq (hxy.const_mul 2), integral_const_mul, hXY,
    mul_zero, add_zero]

/-- The sum of two square-integrable matrices has energy at most twice the sum of energies. -/
theorem energy_add_le {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P) :
    energy P (fun ω => X ω + Y ω) ≤ 2 * (energy P X + energy P Y) := by
  have hsum i j : MemLp (fun ω => (X ω + Y ω) i j) 2 P := (hX i j).add (hY i j)
  have heq := integral_const_mul (μ := P) (2 : ℝ)
    (fun ω => frobNorm (X ω) ^ 2 + frobNorm (Y ω) ^ 2)
  rw [integral_add (integrable_sq_frobNorm hX) (integrable_sq_frobNorm hY)] at heq
  simp only [energy]
  rw [← heq]
  refine integral_mono (integrable_sq_frobNorm hsum)
    (((integrable_sq_frobNorm hX).add (integrable_sq_frobNorm hY)).const_mul 2) fun ω => ?_
  simp only [sq_frobNorm_eq, Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    linarith only [sq_nonneg (X ω i j - Y ω i j)]

/-- A centred independent update adds at most the product of the factor energies. -/
theorem energy_add_indep_mul_le [IsProbabilityMeasure P] {U X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : IndepFun U (fun ω => (X ω, Y ω)) P)
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, U ω i j ∂P = 0) :
    energy P (fun ω => X ω + U ω * Y ω) ≤ energy P X + energy P U * energy P Y := by
  have hUY : IndepFun U Y P := h.comp measurable_id measurable_snd
  rw [energy_add_of_orthogonal hX (memLp_indep_mul hUY hU hY)
    (integral_entry_cross_indep_mul_eq_zero h hU hX hY hmean)]
  exact add_le_add_right (energy_indep_mul_le hUY hU hY) _

end MatrixChaos.EulerL2
