module

public import MatrixChaos.Composition.Smooth.Moments.FaaBound
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The linear map of the Faà di Bruno recursion

`faaPhi β p` is the continuous linear map `g ↦ (β · faaTerm a p g)_a`, from the arrays `g` of jets of
the increment to the array (in `L²`) of the new terms of `D^iφ`, in all the basis directions `a`. Its
norm is bounded by `‖g‖ (‖p_i‖ + (1 + ∑_{0<m<i} ‖p_m‖)^i)`.
-/

public section

open Finset

namespace MatrixChaos

variable {d : ℕ}

/-- The arrays of the `i`-th derivative, in all basis directions, with the Euclidean norm. -/
abbrev DirArr (d i : ℕ) := PiLp 2 fun _ : Fin i → Fin d => EuclideanSpace ℝ (Fin d)

/-- The `L²`-array of the `i`-th jet in an array of jets. -/
@[expose] noncomputable def topJet {i : ℕ} (p : JetArr d i) : DirArr d i :=
  WithLp.toLp 2 (p ⟨i, Nat.lt_succ_self i⟩)

theorem topJet_continuous {i : ℕ} : Continuous (topJet : JetArr d i → DirArr d i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_apply _)

/-- The Faà di Bruno term is linear in the jets of the outer map. -/
theorem faaTerm_add {i : ℕ} (a : Fin i → Fin d) (p g g' : JetArr d i) :
    faaTerm a p (g + g') = faaTerm a p g + faaTerm a p g' := by
  simp [faaTerm, smul_add, sum_add_distrib]

theorem faaTerm_smul {i : ℕ} (a : Fin i → Fin d) (p g : JetArr d i) (r : ℝ) :
    faaTerm a p (r • g) = r • faaTerm a p g := by
  simp [faaTerm, smul_comm r, Finset.smul_sum]

/-- The continuous linear map of the recursion for the array of `D^i`. -/
@[expose] noncomputable def faaPhi {i : ℕ} (β : ℝ) (p : JetArr d i) :
    JetArr d i →L[ℝ] DirArr d i :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => WithLp.toLp 2 fun a => β • faaTerm a p g
      map_add' := fun g g' => by
        ext a
        simp [faaTerm_add, smul_add]
      map_smul' := fun r g => by
        ext a
        simp [faaTerm_smul, smul_comm r] }


/-- The `L²` norm of an array is at most the sum of the norms of the entries. -/
theorem norm_toLp_le_sum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] (v : ι → E) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ a, ‖v a‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  exact sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

theorem norm_topJet_le {i : ℕ} (p : JetArr d i) :
    ‖p ⟨i, Nat.lt_succ_self i⟩‖ ≤ ‖topJet p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => by
    simpa [topJet] using PiLp.norm_apply_le (topJet p) a

/-- **Norm bound** of the recursion map. -/
theorem norm_faaPhi_le {i : ℕ} (β : ℝ) (p g : JetArr d i) :
    ‖faaPhi β p g‖ ≤ ((Fintype.card (Fin i → Fin d) : ℝ) * |β| *
      (Fintype.card (OrderedFinpartition i) * ((d : ℝ) + 1) ^ i)) * ‖g‖ *
      (‖topJet p‖ + (1 + jetLow p) ^ i) := by
  refine (norm_toLp_le_sum _).trans ?_
  have hK : 0 ≤ (Fintype.card (OrderedFinpartition i) * ((d : ℝ) + 1) ^ i) := by positivity
  calc ∑ a : Fin i → Fin d, ‖β • faaTerm a p g‖
      ≤ ∑ _a : Fin i → Fin d, |β| * ((Fintype.card (OrderedFinpartition i) * ((d : ℝ) + 1) ^ i) *
          ‖g‖ * (‖topJet p‖ + (1 + jetLow p) ^ i)) := by
        refine sum_le_sum fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_faaTerm_le a p g).trans ?_) (abs_nonneg _)
        gcongr
        exact norm_topJet_le p
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end MatrixChaos
