module

public import QuenchedIntermittency.Zero.Limits.Family
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# The open sets `O_N`, `O'_N` of Steps 2 and 3 (`06-zero.tex:22-26`)

`qizeroO₂ p η c N` is the set of the families of `V_N` for which some unit `ξ` has `ξ·𝕐_{A_*}ξ > η` and
`⨍_Q |𝔹_Q ξ|^p < c`; `qizeroO₃ c N` is the set for which some cell `Q` and unit `ξ` have
`ξ·𝕐_Q ξ < c |𝔹_Q ξ|²`.  Both are open: the inequalities are strict, and the projection of an open set
of `V_N × 𝕊^{d-1}` to `V_N` is open.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology

namespace QuenchedIntermittency.Zero

noncomputable section

variable {d : ℕ}

/-- The set `O_N` of Step 2 for the cells with indices in `S`. -/
@[expose] def qizeroO₂At (S : Set (Fin d → ℤ)) (p η c : ℝ) : Set (qizeroVAt S) :=
  {Θ | ∃ ξ : Vec d, vecNorm ξ = 1 ∧ η < vecDot ξ (matVecMul Θ.2 ξ) ∧
    cellAvg S (fun y ↦ vecNorm (matVecMul (Θ.1 y).1 ξ) ^ p) < c}

/-- The set `O_N` of Step 2. -/
@[expose] def qizeroO₂ (d : ℕ) (p η c : ℝ) (N : ℕ) : Set (qizeroV d N) :=
  {Θ | ∃ ξ : Vec d, vecNorm ξ = 1 ∧ η < vecDot ξ (matVecMul Θ.2 ξ) ∧
    cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ vecNorm (matVecMul (Θ.1 y).1 ξ) ^ p) < c}

/-- The set `O'_N` of Step 3. -/
@[expose] def qizeroO₃ (d : ℕ) (c : ℝ) (N : ℕ) : Set (qizeroV d N) :=
  {Θ | ∃ y : cellIndex d (-(N : ℤ)) (-2), ∃ ξ : Vec d, vecNorm ξ = 1 ∧
    vecDot ξ (matVecMul (Θ.1 y).2 ξ) < c * vecNorm (matVecMul (Θ.1 y).1 ξ) ^ 2}

/-- A condition which is open in `(Θ, ξ)` stays open after `∃ ξ` on the unit sphere. -/
theorem qizero_isOpen_exists_unit {V : Type*} [TopologicalSpace V] {P : V → Vec d → Prop}
    (hP : IsOpen {x : V × Vec d | P x.1 x.2}) : IsOpen {Θ : V | ∃ ξ, vecNorm ξ = 1 ∧ P Θ ξ} := by
  have h : IsOpen {x : V × {ξ : Vec d // vecNorm ξ = 1} | P x.1 x.2.1} :=
    hP.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isOpenMap_fst _ h using 1
  ext Θ
  simp

theorem qizero_continuous_cellAvg {X : Type*} [TopologicalSpace X] {s : Set (Fin d → ℤ)}
    (hs : s.Finite) {f : X → s → ℝ} (hf : ∀ y, Continuous fun x ↦ f x y) :
    Continuous fun x ↦ cellAvg s (f x) := by
  have := hs.fintype
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact (continuous_finsetSum _ fun y _ ↦ hf y).div_const _

private theorem continuous_vecDot_matVecMul :
    Continuous fun x : Mat d × Vec d ↦ vecDot x.2 (matVecMul x.1 x.2) := by
  unfold vecDot matVecMul; fun_prop

private theorem continuous_vecNorm_matVecMul :
    Continuous fun x : Mat d × Vec d ↦ vecNorm (matVecMul x.1 x.2) := by
  unfold vecNorm matVecMul; fun_prop

theorem qizero_isOpen_O₂_at {S : Set (Fin d → ℤ)} (hS : S.Finite) {p : ℝ} (hp : 0 ≤ p) (η c : ℝ) :
    IsOpen (qizeroO₂At S p η c) := by
  refine qizero_isOpen_exists_unit (V := qizeroVAt S) (P := fun Θ ξ ↦ η < vecDot ξ (matVecMul Θ.2 ξ) ∧
    cellAvg S (fun y ↦ vecNorm (matVecMul (Θ.1 y).1 ξ) ^ p) < c) ?_
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const
      (continuous_vecDot_matVecMul.comp (continuous_snd.comp continuous_fst |>.prodMk continuous_snd))
  · refine isOpen_lt (qizero_continuous_cellAvg hS fun y ↦ ?_) continuous_const
    exact ((continuous_vecNorm_matVecMul.comp
      (((continuous_apply y).comp (continuous_fst.comp continuous_fst)).fst.prodMk
        continuous_snd)).rpow_const fun _ ↦ Or.inr hp)

theorem qizero_isOpen_O₂ {p : ℝ} (hp : 0 ≤ p) (η c : ℝ) (N : ℕ) : IsOpen (qizeroO₂ d p η c N) :=
  qizero_isOpen_O₂_at (finite_cellIndex d (-(N : ℤ)) (-2)) hp η c

theorem qizero_isOpen_O₃ (c : ℝ) (N : ℕ) : IsOpen (qizeroO₃ d c N) := by
  have : qizeroO₃ d c N = ⋃ y : cellIndex d (-(N : ℤ)) (-2), {Θ : qizeroV d N | ∃ ξ : Vec d,
      vecNorm ξ = 1 ∧ vecDot ξ (matVecMul (Θ.1 y).2 ξ) < c * vecNorm (matVecMul (Θ.1 y).1 ξ) ^ 2} := by
    ext Θ; simp [qizeroO₃]
  rw [this]
  refine isOpen_iUnion fun y ↦ qizero_isOpen_exists_unit ?_
  have hΘ : Continuous fun x : qizeroV d N × Vec d ↦ (x.1.1 y) :=
    (continuous_apply y).comp (continuous_fst.comp continuous_fst)
  exact isOpen_lt (continuous_vecDot_matVecMul.comp (hΘ.snd.prodMk continuous_snd))
    (continuous_const.mul ((continuous_vecNorm_matVecMul.comp (hΘ.fst.prodMk continuous_snd)).pow 2))

end

end QuenchedIntermittency.Zero
