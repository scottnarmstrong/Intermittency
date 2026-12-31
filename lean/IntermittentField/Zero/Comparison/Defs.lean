module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import AnomalousScaling.Frozen.Defs.latticePt

/-! # The cell error `δ(ν)` of the comparison sequence (09:4)

For a cell `Q = cube (latticePt n y) n` of `□_m` (a pair `s = (n, y)`), the error at viscosity `ν` of
the cell matrix and of the energy tensor against the viscosity-zero objects is
`‖𝔹_Q^{(m,ν)} − 𝔹_Q^{(m,0)}‖ + ‖𝕐_Q^{(m,ν)} − |Q|⁻¹ 𝓜(Q)‖`; `zcomp_delta` is its maximum over a
finite set of cells (norms: the operator norm used in the statements).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped NNReal

namespace IntermittentField

variable {d : ℕ}

/-- The cell-matrix error `‖𝔹_Q^{(m,ν)} − 𝔹_Q^{(m,0)}‖` of the cell `s = (n, y)`. -/
@[expose] noncomputable def zcomp_errB [NeZero d] (m : ℤ) (s : ℤ × (Fin d → ℤ))
    (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ :=
  matrixOperatorNorm (cubeMatrix ν.2 m 0 (cube (latticePt s.1 s.2) s.1) ω -
    inviscidCellMatrix m (latticePt s.1 s.2) s.1 ω)

/-- The energy-tensor error `‖𝕐_Q^{(m,ν)} − |Q|⁻¹ 𝓜(Q)‖` of the cell `s = (n, y)`, where `𝓜 = μ` is
the energy measure at the outer scale `m`. -/
@[expose] noncomputable def zcomp_errY (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (s : ℤ × (Fin d → ℤ))
    (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ :=
  matrixOperatorNorm (energyTensor { M with nu := ν.1, nu_pos := ν.2 } m
      (cube (latticePt s.1 s.2) s.1) ω -
    (volume (cube (latticePt s.1 s.2) s.1)).toReal⁻¹ • μ ω (cube (latticePt s.1 s.2) s.1))

/-- `δ(ν)`: the maximum over the cells of `S` of the cell-matrix error plus the energy-tensor
error (09:4). -/
@[expose] noncomputable def zcomp_delta [NeZero d] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (S : Finset (ℤ × (Fin d → ℤ))) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ :=
  ((S.sup fun s ↦ (zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω).toNNReal : ℝ≥0) : ℝ)

theorem zcomp_errB_nonneg [NeZero d] (m : ℤ) (s : ℤ × (Fin d → ℤ)) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) : 0 ≤ zcomp_errB m s ν ω := matrixOperatorNorm_nonneg _

theorem zcomp_errY_nonneg (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (s : ℤ × (Fin d → ℤ))
    (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : 0 ≤ zcomp_errY M m μ s ν ω :=
  matrixOperatorNorm_nonneg _

theorem zcomp_delta_nonneg [NeZero d] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (S : Finset (ℤ × (Fin d → ℤ))) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    0 ≤ zcomp_delta M m μ S ν ω := NNReal.coe_nonneg _

/-- Each cell error is at most `δ(ν)`: the cell matrix and the energy tensor of a cell of `S`
are `δ`-close to their viscosity-zero values. -/
theorem zcomp_err_le_delta [NeZero d] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (S : Finset (ℤ × (Fin d → ℤ))) {s : ℤ × (Fin d → ℤ)} (hs : s ∈ S) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) :
    zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω ≤ zcomp_delta M m μ S ν ω :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2
    (Finset.le_sup (f := fun s ↦ (zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω).toNNReal) hs))

/-- `δ(ν)^q ≤ ∑_{s ∈ S} (err_s)^q` for `q > 0`. -/
theorem zcomp_delta_rpow_le [NeZero d] (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (S : Finset (ℤ × (Fin d → ℤ))) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {q : ℝ}
    (hq : 0 < q) :
    zcomp_delta M m μ S ν ω ^ q ≤
      ∑ s ∈ S, (zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω) ^ q := by
  set E : ℤ × (Fin d → ℤ) → ℝ := fun s ↦ zcomp_errB m s ν ω + zcomp_errY M m μ s ν ω
  have hE : ∀ s, 0 ≤ E s := fun s ↦
    add_nonneg (zcomp_errB_nonneg m s ν ω) (zcomp_errY_nonneg M m μ s ν ω)
  have hsum : 0 ≤ ∑ s ∈ S, E s ^ q := Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (hE s) q
  have hle : zcomp_delta M m μ S ν ω ≤ (∑ s ∈ S, E s ^ q) ^ (1 / q) := by
    have : (S.sup fun s ↦ (E s).toNNReal) ≤ ((∑ s ∈ S, E s ^ q) ^ (1 / q)).toNNReal :=
      Finset.sup_le fun s hs ↦ Real.toNNReal_le_toNNReal <|
        le_of_eq_of_le (by rw [← Real.rpow_mul (hE s), mul_one_div_cancel hq.ne', Real.rpow_one])
          (Real.rpow_le_rpow (Real.rpow_nonneg (hE s) q)
            (Finset.single_le_sum (f := fun s ↦ E s ^ q) (fun s _ ↦ Real.rpow_nonneg (hE s) q) hs)
            (by positivity))
    rw [zcomp_delta]
    exact (NNReal.coe_le_coe.2 this).trans (le_of_eq (Real.coe_toNNReal _ (Real.rpow_nonneg hsum _)))
  calc _ ≤ ((∑ s ∈ S, E s ^ q) ^ (1 / q)) ^ q :=
        Real.rpow_le_rpow (zcomp_delta_nonneg M m μ S ν ω) hle hq.le
    _ = _ := by rw [← Real.rpow_mul hsum, one_div_mul_cancel hq.ne', Real.rpow_one]

end IntermittentField
