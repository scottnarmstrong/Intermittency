module

public import IntermittentField.Signed.Lift.MollNorm
public import IntermittentField.Signed.Lift.MollPair
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-!
# The derivative field of a mollified function and its pairing

For `f ∈ L¹` with compact support, `g = ρ_ε * f` is a test function; the matrix field `sglift_field j g`
has the entry `(a, j a)` equal to `∂_a g` and the other entries zero. If `L` is a linear functional on
matrix test functions with `L (e_a ⊗ e_{j a} φ) = -∫ f ∂_a φ`, then
`⟨Φ, sglift_field j g⟩ = L (sglift_mollCol j ε Φ)`, hence `‖sglift_field j g‖_{H^{-s}} ≤ ‖L‖_{H^{-s}}`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos Convolution
open scoped ENNReal

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

/-- The mollification `ρ_ε * f` of an integrable function with compact support, as a test function. -/
@[expose] noncomputable def sglift_molF {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hfc : HasCompactSupport f) : TF d :=
  have := sglift_negInv d
  ⟨sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] f,
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (sglift_rho_compact d ε hε) (sglift_rho_contDiff d ε hε) hf.locallyIntegrable,
    HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (sglift_rho_compact d ε hε) hfc,
    by simp⟩

/-- The matrix field whose entry `(a, j a)` is `h a` and whose other entries vanish. -/
@[expose] noncomputable def sglift_entries (j : Fin d → Fin d)
    (h : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
  fun x => Matrix.of fun a b => if b = j a then h a x else 0

/-- The matrix field whose entry `(a, j a)` is `∂_a g` and whose other entries vanish. -/
@[expose] noncomputable def sglift_field (j : Fin d → Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
  sglift_entries j fun a x => fderiv ℝ g x (EuclideanSpace.single a 1)

/-- The pairing of a matrix test function with `sglift_entries j h`. -/
theorem sglift_funPairing_entries (j : Fin d → Fin d) {h : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ a, MemLp (h a) 2) (Φ : Fin d → Fin d → TF d) :
    funPairing (testMatrix Φ) (sglift_entries j h) = ∑ a, ∫ x, Φ a (j a) x * h a x := by
  unfold funPairing
  simp only [frob_eq_sum_entries, testMatrix, sglift_entries, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [integral_finsetSum]
  intro a _
  exact ((hh a).integrable_mul ((Φ a (j a)).continuous.memLp_of_hasCompactSupport (p := 2)
    (Φ a (j a)).hasCompactSupport)).congr (Filter.Eventually.of_forall fun x => by
      simp [Pi.mul_apply, mul_comm])

/-- Pairing a matrix test function with `sglift_field j G`, in terms of entries `(a, j a)`. -/
theorem sglift_funPairing_field (j : Fin d → Fin d) (G : TF d) (Φ : Fin d → Fin d → TF d) :
    funPairing (testMatrix Φ) (sglift_field j G) =
      ∑ a, ∫ x, Φ a (j a) x * fderiv ℝ G x (EuclideanSpace.single a 1) :=
  sglift_funPairing_entries j (fun a => by
    have hd : Continuous fun x => fderiv ℝ (G : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single a 1) :=
      (G.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hd.memLp_of_hasCompactSupport (G.hasCompactSupport.fderiv_apply ℝ _)) Φ

/-- `⟨Φ, ∇(ρ_ε * f)⟩ = L (mollified Φ)` for a linear `L` representing `∇f`. -/
theorem sglift_funPairing_molF {j : Fin d → Fin d} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f)
    {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L)
    (hLf : ∀ (i : Fin d) (φ : TF d), L (Pi.single i (Pi.single (j i) φ)) =
      -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (Φ : Fin d → Fin d → TF d) :
    funPairing (testMatrix Φ) (sglift_field j (sglift_molF hε hf hfc)) =
      L (sglift_mollCol j ε hε Φ) := by
  have hsum : sglift_mollCol j ε hε Φ = ∑ a, Pi.single a (Pi.single (j a) (sglift_moll ε hε (Φ a (j a)))) := by
    funext a b
    simp only [sglift_mollCol, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    by_cases h : b = j a <;> simp [h]
  rw [hsum, show L (∑ a, Pi.single a (Pi.single (j a) (sglift_moll ε hε (Φ a (j a))))) =
    ∑ a, L (Pi.single a (Pi.single (j a) (sglift_moll ε hε (Φ a (j a))))) from
    map_sum (IsLinearMap.mk' L hL) _ _, sglift_funPairing_field]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hLf a]
  exact sglift_pair_moll hε hf hfc (Φ a (j a)) a

/-- Mollification does not increase the dual norm: `‖∇(ρ_ε * f)‖_{H^{-s}} ≤ ‖L‖_{H^{-s}}`. -/
theorem sglift_negNorm_field_le {s : ℝ} {j : Fin d → Fin d} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hfc : HasCompactSupport f)
    {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L)
    (hLf : ∀ (i : Fin d) (φ : TF d), L (Pi.single i (Pi.single (j i) φ)) =
      -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) {B : ENNReal}
    (hB : sobolevNegNorm s L ≤ B) :
    sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) (sglift_field j (sglift_molF hε hf hfc))) ≤ B := by
  refine iSup₂_le fun Φ hΦ => ?_
  show ‖funPairing (testMatrix Φ) _‖ₑ ≤ B
  rw [sglift_funPairing_molF hε hf hfc hL hLf]
  refine (enorm_le_sobolevNegNorm (s := s) (fun c Φ => by simpa using hL.map_smul c Φ) _).trans ?_
  calc _ ≤ 1 * sobolevNegNorm s L := mul_le_mul' (ENNReal.rpow_le_one
        ((sglift_normSq_mollCol_le s j hε Φ).trans hΦ) (by norm_num)) le_rfl
    _ ≤ B := by rw [one_mul]; exact hB

end IntermittentField
