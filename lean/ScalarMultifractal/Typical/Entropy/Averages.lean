module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Typical.Entropy.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Typical.Address

/-! # Entropies along the address (Proposition 10.3)

Source: `sections/10-typical.tex:49-55`. The averages of the entropies of the conditional laws of the cells of
a point and the exponents of the masses of these cells differ by a null sequence, so they have the limit `s` at the same
points. By Lemma 10.2 the exponents have the local dimensions as lower and upper limits. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Typical

/-- The exponents of the masses `m N` have the lower and the upper limit `s` if and only if the averages of the
sums `S n`, which differ from the logarithms by `o(n)`, converge to `s`. -/
private theorem liminf_limsup_eq_iff {m : ℕ → ℝ≥0∞} (hm : ∀ n, m n ≠ 0) (hm' : ∀ n, m n ≠ ⊤) {k : ℕ} {r : ℝ}
    (hr : r ≠ 0) {S : ℕ → ℝ} (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      (-Real.logb 3 (r * (m (k + n)).toReal) - S n)) atTop (𝓝 0)) (s : ℝ) :
    (liminf (fun n : ℕ ↦ -ENNReal.log (m n) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop = s ∧
      limsup (fun n : ℕ ↦ -ENNReal.log (m n) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop = s) ↔
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * S n) atTop (𝓝 s) := by
  let v (n : ℕ) : ℝ := -Real.log (m n).toReal * ((n : ℝ) * Real.log 3)⁻¹
  have hv (n : ℕ) : -ENNReal.log (m n) * ((((n : ℝ) * Real.log 3)⁻¹ : ℝ) : EReal) = (v n : ℝ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (hm' n), ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos (hm n) (hm' n))]
    rw [← EReal.coe_neg, ← EReal.coe_mul]
  simp only [hv]
  have h1 : (liminf (fun n ↦ (v n : EReal)) atTop = s ∧ limsup (fun n ↦ (v n : EReal)) atTop = s) ↔
      Tendsto (fun n ↦ v (k + n)) atTop (𝓝 s) := by
    simp only [add_comm k]
    rw [tendsto_add_atTop_iff_nat k (f := v), ← EReal.tendsto_coe]
    exact ⟨fun h ↦ tendsto_of_liminf_eq_limsup h.1 h.2, fun h ↦ ⟨h.liminf_eq, h.limsup_eq⟩⟩
  rw [h1]
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hk : Tendsto (fun n : ℕ ↦ 1 + (k : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (hi.const_mul (k : ℝ)).const_add 1
  have key : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * S n = v (k + n) * (1 + k * (n : ℝ)⁻¹) - (n : ℝ)⁻¹ * Real.logb 3 r -
      (n : ℝ)⁻¹ * (-Real.logb 3 (r * (m (k + n)).toReal) - S n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hkn : (k : ℝ) + n ≠ 0 := by positivity
    rw [Real.logb_mul hr (ENNReal.toReal_pos (hm _) (hm' _)).ne']
    simp only [v, Real.logb]
    push_cast
    field_simp
    ring
  constructor
  · intro hs
    have h2 := ((hs.mul hk).sub (hi.mul_const (Real.logb 3 r))).sub h
    rw [mul_one, zero_mul, sub_zero, sub_zero] at h2
    exact h2.congr' (key.mono fun n hn ↦ hn.symm)
  · intro hs
    have h2 := ((hs.add h).add (hi.mul_const (Real.logb 3 r))).mul (hk.inv₀ one_ne_zero)
    rw [add_zero, zero_mul, add_zero, inv_one, mul_one] at h2
    refine h2.congr' (key.mono fun n hn ↦ ?_)
    have h4 : 1 + (k : ℝ) * (n : ℝ)⁻¹ ≠ 0 := by positivity
    rw [hn, sub_add_cancel, sub_add_cancel, mul_inv_cancel_right₀ h4]

variable {d : ℕ}

/-- The equivalence for one finite measure which does not charge the faces of the cells. -/
private theorem isExactDimensional_restrict_iff {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hD : μ (closure (cube 0 0))ᶜ = 0)
    (hμ : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) (k : ℕ) (w : Fin d → ℤ)
    (hI : closure (cube (latticePt (-(k : ℤ)) w) (-(k : ℤ))) ⊆ cube 0 0)
    (h0 : μ (cube (latticePt (-(k : ℤ)) w) (-(k : ℤ))) ≠ 0) (s : ℝ) :
    IsExactDimensional (μ.restrict (cube (latticePt (-(k : ℤ)) w) (-(k : ℤ)))) s ↔
      ∀ᵐ x ∂μ.restrict (cube (latticePt (-(k : ℤ)) w) (-(k : ℤ))), Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cellEntropy μ (-(k : ℤ) - j) x) atTop (𝓝 s) := by
  set I := cube (latticePt (-(k : ℤ)) w) (-(k : ℤ)) with hIdef
  refine eventually_congr ?_
  have hpos : ∀ᵐ x ∂μ, ∀ (n : ℤ) (z : Fin d → ℤ), x ∈ cube (latticePt n z) n → μ (cube (latticePt n z) n) ≠ 0 := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun z ↦ ?_
    by_cases hz : μ (cube (latticePt n z) n) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with x hx hx' using absurd hx' hx
    · exact .of_forall fun _ _ ↦ hz
  filter_upwards [Dimension.Measures.ae_localDim_eq_of_le (Measure.restrict_le_self (μ := μ) (s := I)),
    ae_restrict_of_ae (localDim_cells d μ hD hμ), ae_restrict_of_ae hpos, ae_tendsto_cell_information hμ _ w h0,
    ae_restrict_mem (measurableSet_cube _ _)] with x hloc hx hxpos hinfo hxI
  obtain ⟨hc, hl, hu⟩ := hx (hI (subset_closure hxI))
  rw [hloc.1, hloc.2, hl, hu]
  refine liminf_limsup_eq_iff (k := k) (r := (μ.real I)⁻¹) (fun n ↦ hxpos _ _ (Cells.mem_addressCell ⟨x, hc n⟩))
    (fun n ↦ measure_ne_top _ _) (inv_ne_zero (ENNReal.toReal_pos h0 (measure_ne_top _ _)).ne') ?_ s
  refine hinfo.congr fun n ↦ ?_
  have hkn : -((k + n : ℕ) : ℤ) = -(k : ℤ) - n := by push_cast; ring
  rw [← hkn]
  rfl

end Typical

open Typical

/-- **Proposition 10.3 (entropies along the address,** `p.typical.entropy`, `10-typical.tex:49–51`). `γ_typ` is an
existential constant of the data `d`, `c_*`. Let `γ ≤ γ_typ`. Almost surely (one event), for `μ = τ` and every
`μ = μ_ξ`, every cell `I` of a scale `-k` with `Ī ⊆ D` and `μ(I) > 0`, and every `s ∈ ℝ`, the following are
equivalent:
* `μ|_I` is exact dimensional of dimension `s`;
* for `μ`-a.e. `x ∈ I`, `n⁻¹ ∑_{j=1}^n H₃(π_j(x)) → s`.

Here `H₃(π_{j+1}(x)) = cellEntropy μ (-k-j) x`, `j ≥ 0`, is the entropy `-∑ π_i log₃ π_i` (with `0 log₃ 0 = 0`) of the
law `π_{j+1}(x)` of the cell of scale `-k-j-1` which contains `y`, `y` having the law `μ` restricted to the cell of scale
`-k-j` containing `x` and normalized; this cell is unique, and has positive mass, for `μ`-a.e. `x`. -/
theorem isExactDimensional_iff_tendsto_entropy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γtyp : ℝ, 0 < γtyp ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γtyp →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ (t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (k : ℕ) (w : Fin d → ℤ),
          let ρ := energyMeasureOf t (μ ω) hA
          let I := cube (latticePt (-(k : ℤ)) w) (-(k : ℤ))
          closure I ⊆ cube 0 0 → 0 < ρ I → ∀ s : ℝ,
            (IsExactDimensional (ρ.restrict I) s ↔
              ∀ᵐ x ∂ρ.restrict I, Tendsto (fun n : ℕ ↦
                (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, cellEntropy ρ (-(k : ℤ) - j) x) atTop (𝓝 s)) := by
  obtain ⟨γA, hγA, H⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot μ hμ ↦ (H γ hγ hle M hM hrot μ hμ).mono fun ω ⟨hA, h⟩ ↦
    ⟨hA, fun t k w hI h0 s ↦ isExactDimensional_restrict_iff (h t).1 (h t).2.1 k w hI h0.ne' s⟩⟩

end ScalarMultifractal
