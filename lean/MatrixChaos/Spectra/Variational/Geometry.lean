module

public import MatrixChaos.Spectra.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # Geometry of the QR rate and the ordered cone (`01-statements.tex:478`) -/

public section

open Set Matrix Metric
open scoped BigOperators

namespace MatrixChaos.Spectra

variable {d : ℕ} {hd : 2 ≤ d} {v : ℝ} {hv : 0 < v}

theorem spectraK_pos (hd : 2 ≤ d) (hv : 0 < v) : 0 < spectraK d hd v := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (mul_pos (by linarith) hv) (mul_pos (by norm_num) (by linarith))

theorem qrDrift_mem_qrCone (hd : 2 ≤ d) (hv : 0 < v) : qrDrift d hd v ∈ qrCone d := by
  have hk := spectraK_pos hd hv
  refine ⟨?_, ?_⟩
  · intro i j hij
    dsimp [qrDrift]
    have hij' : ((i : ℕ) : ℝ) ≤ j.val := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · change ∑ i : Fin d, qrDrift d hd v i = 0
    simp only [qrDrift, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : (∑ i : Fin d, ((i : ℕ) : ℝ)) * 2 = (d : ℝ) * (d - 1) := by
      have hh := Finset.sum_range_id_mul_two d
      have hd1 : 1 ≤ d := by omega
      have hnat : (∑ i : Fin d, (i : ℕ)) * 2 = d * (d - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
        exact hh
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast [Nat.cast_sub hd1] at hcast
      exact hcast
    exact mul_eq_zero_of_right _ (by linarith)

theorem isClosed_qrCone (d : ℕ) : IsClosed (qrCone d) := by
  have heq : qrCone d =
      (⋂ (i : Fin d) (j : Fin d) (_ : i ≤ j), {z : Fin d → ℝ | z j ≤ z i}) ∩
        {z : Fin d → ℝ | ∑ i, z i = 0} := by
    ext z
    simp only [qrCone, sumZero, mem_ofPred_eq, mem_inter_iff, mem_iInter, Antitone]
  rw [heq]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_apply j) (continuous_apply i)
  · have hc : Continuous (fun z : Fin d → ℝ => ∑ i, z i) := by fun_prop
    exact isClosed_eq hc continuous_const

theorem convex_qrCone (d : ℕ) : Convex ℝ (qrCone d) := by
  intro x hx y hy a b ha hb _
  obtain ⟨hx, hx₀⟩ := hx
  obtain ⟨hy, hy₀⟩ := hy
  change ∑ i, x i = 0 at hx₀
  change ∑ i, y i = 0 at hy₀
  refine ⟨fun i j hij => ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx hij) ha)
      (mul_le_mul_of_nonneg_left (hy hij) hb)
  · change ∑ i, (a * x i + b * y i) = 0
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx₀, hy₀]
    ring

theorem qrRate_eq_norm_sq (z : Fin d → ℝ) :
    qrRate d hd v hv z =
      ‖(WithLp.toLp 2 (z - qrDrift d hd v) : EuclideanSpace ℝ (Fin d))‖ ^ 2 /
        (2 * spectraK d hd v) := by
  rw [EuclideanSpace.real_norm_sq_eq, qrRate, dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (pow_two _).symm

theorem continuous_qrRate (hd : 2 ≤ d) (hv : 0 < v) :
    Continuous (qrRate d hd v hv) := by
  unfold qrRate dotProduct
  fun_prop

theorem continuous_qrLevel [NeZero d] (v : ℝ) : Continuous (qrLevel d v) := by
  unfold qrLevel
  fun_prop

theorem qrRate_qrDrift (hd : 2 ≤ d) (hv : 0 < v) : qrRate d hd v hv (qrDrift d hd v) = 0 := by
  simp [qrRate]

theorem qrLevel_combination [NeZero d] (v : ℝ) (x y : Fin d → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    qrLevel d v (a • x + b • y) = a * qrLevel d v x + b * qrLevel d v y := by
  simp only [qrLevel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(↑d + spectraB d v) * hab

theorem qrRate_toward_drift (z : Fin d → ℝ) (a : ℝ) :
    qrRate d hd v hv ((1 - a) • z + a • qrDrift d hd v) =
      (1 - a) ^ 2 * qrRate d hd v hv z := by
  have heq : (1 - a) • z + a • qrDrift d hd v - qrDrift d hd v =
      (1 - a) • (z - qrDrift d hd v) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [qrRate, heq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

end MatrixChaos.Spectra
