module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Frozen.isEnergyMeasure_properties
import MatrixChaos.Spectra.Moments.Cells
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.Levels.Upper.MassSum

/-!
# Upper rate on compact sets (Lemma 7.1)

`sections/07-levels.tex:11-24`. The bound of `MassSum` for the coordinate slopes `e_a` gives the bound for `τ = ∑_a μ_{e_a}`,
and `μ_ξ ≤ τ` for every unit `ξ`. The exponent `ξ_p` is the one of Theorem 3.6 (`pressure_fixed_intensity`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open ScalarMultifractal.Oscillation.Recursion
open scoped ENNReal

namespace ScalarMultifractal.Levels.Upper

variable {d : ℕ}

/-- The sum over the cells of `D` which meet `K`, as a sum over their indices. -/
theorem finsum_cubeCells_inter (K : Set (Vec d)) (N : ℕ) (h : -(N : ℤ) ≤ 0) (f : Set (Vec d) → ℝ≥0∞) :
    ∑ᶠ Q ∈ {Q | Q ∈ cubeCells (d := d) 0 0 (-(N : ℤ)) h ∧ (Q ∩ K).Nonempty}, f Q =
      ∑ y ∈ (finite_cellsNear N K).toFinset, f (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) := by
  have h0 : latticePt 0 (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
  have e : {Q | Q ∈ cubeCells (d := d) 0 0 (-(N : ℤ)) h ∧ (Q ∩ K).Nonempty} =
      (fun y ↦ cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) '' cellsNear N K := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_image, Cells.mem_cubeCells, h0, zero_add, cellsNear]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hK⟩
      exact ⟨y, ⟨hy, hK⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hK⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hK⟩
  rw [e, finsum_mem_image (Cells.cube_latticePt_injective _).injOn, finsum_mem_eq_finite_toFinset_sum _ (finite_cellsNear N K)]

/-- The masses of `τ` and of the measures `μ_ξ` are bounded by those of the coordinate slopes. -/
private theorem energyMeasureOf_rpow_le (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E) {b : ℝ} (hb : 0 < b) :
    energyMeasureOf s A hA E ^ b ≤ (d : ℝ≥0∞) ^ b *
      ∑ a, ENNReal.ofReal (vecDot (Pi.single a 1) (matVecMul (A E) (Pi.single a 1))) ^ b := by
  have h1 := Dimension.Measures.energyMeasureOf_le_traceMeasure s hA E
  have h2 : traceMeasure A hA E = ∑ a, ENNReal.ofReal (vecDot (Pi.single a 1) (matVecMul (A E) (Pi.single a 1))) := by
    have e (a : Fin d) : vecDot (Pi.single a 1) (matVecMul (A E) (Pi.single a 1)) = A E a a := by
      simp [vecDot, matVecMul, Pi.single_apply]
    simp only [e]
    rw [traceMeasure_apply hA hE]
    exact ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (hA E hE).diag_nonneg
  exact (ENNReal.rpow_le_rpow (h1.trans h2.le) hb.le).trans ((MatrixChaos.Spectra.sum_rpow_le_card_rpow_mul Finset.univ _ hb).trans_eq (by simp))

/-- **The upper rate on a compact set** (Lemma 7.1), with the exponents `ξ_p` of the model. Almost surely, for all large `N`
and all directions at once and the trace, the sum of the powers `b` of the masses of the cells of scale `-N` near `K` is at most
`3^{-N(T(b)-ε)}`. -/
theorem exists_ae_sum_energyMeasureOf_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 < p0 → p0 < 2 → 2 < P → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        ConvexOn ℝ (Set.Icc p0 P) ξe ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ b ∈ Set.Icc (p0 / 2) (P / 2), ∀ ε : ℝ, 0 < ε →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ᶠ N : ℕ in atTop, ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            ∑ y ∈ (finite_cellsNear N K).toFinset,
                energyMeasureOf s (μ ω) hA (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ b ≤
              ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * (T b - ε)))) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP2
  obtain ⟨γ₁, _, hγ₁, -, H₁⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ p0 P hp0 hp02 hP2
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_ae_sum_mass_rpow_le d hd cstar hcstar P (by linarith)
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨ξe, hval, hS, hlim, hconv, -⟩ := H₁ γ hγ hle.1 M hM hrot
  refine ⟨ξe, hval, hconv, ?_⟩
  intro T μ hμ K hK hKD b hb ε hε
  have hb0 : 0 < b := by linarith [hb.1]
  have h2b : 2 * b ∈ Set.Icc p0 P := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have he : Book.Ch02.vecNorm (Pi.single 0 1 : Vec d) = 1 := bkrem_vecNorm_single 0
  have key := ae_all_iff.2 fun a : Fin d ↦ H₂ γ hγ hle.2 M hM hrot μ hμ K hK hKD (Pi.single a 1) (bkrem_vecNorm_single a) b
    ⟨by linarith [h2b.1], h2b.2⟩ (Pi.single 0 1) he (ξe (2 * b)) (fun k ↦ (hS _ h2b _ he (k + 2) (by omega)).2)
    (hlim _ h2b _ he) (T b - ε / 2) (by dsimp only [T]; linarith)
  filter_upwards [key] with ω hω hA
  filter_upwards [eventually_all.2 hω, quenched_poly_le_exp ((d : ℝ) ^ b * d) 0 (ε / 2) (by linarith)] with N hN hpoly s
  rw [Real.rpow_zero, mul_one] at hpoly
  calc _ ≤ ∑ y ∈ (finite_cellsNear N K).toFinset, (d : ℝ≥0∞) ^ b * ∑ a, ENNReal.ofReal (vecDot (Pi.single a 1)
        (matVecMul (μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) (Pi.single a 1))) ^ b :=
        Finset.sum_le_sum fun y _ ↦ energyMeasureOf_rpow_le s hA (measurableSet_cube _ _) hb0
    _ = (d : ℝ≥0∞) ^ b * ∑ a, ∑ y ∈ (finite_cellsNear N K).toFinset, ENNReal.ofReal (vecDot (Pi.single a 1)
        (matVecMul (μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) (Pi.single a 1))) ^ b := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (d : ℝ≥0∞) ^ b * ∑ _a : Fin d, ENNReal.ofReal ((3 : ℝ) ^ (-((T b - ε / 2) * N))) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ hN a)
    _ = ENNReal.ofReal ((d : ℝ) ^ b * d * (3 : ℝ) ^ (-((T b - ε / 2) * N))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hb0.le,
          ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hpoly (by positivity)).trans_eq ?_)
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring

end ScalarMultifractal.Levels.Upper

namespace ScalarMultifractal

open Levels.Upper

/-- **Lemma 7.1 (upper rate on compact sets).** `γ₀` is an existential constant of the data, `p₀`, `P` (that of Theorem 3.6).
For every law, with `ξ_p` on `[p₀, P]` (value and uniqueness) and `T`: for every energy measure, compact `K ⊂ D`,
`b ∈ [p₀/2, P/2]` and `ε > 0`, almost surely, for all large `N` and every `μ ∈ {τ} ∪ {μ_ξ}`,
`∑_{Q ∈ 𝒞_{−N}(D), Q ∩ K ≠ ∅} μ(Q)^b ≤ 3^{−N(T(b) − ε)}`. -/
theorem upper_rate_compact (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 < p0 → p0 < 2 → 2 < P → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ b ∈ Set.Icc (p0 / 2) (P / 2), ∀ ε : ℝ, 0 < ε →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ᶠ N : ℕ in atTop, ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            ∑ᶠ Q ∈ {Q | Q ∈ cubeCells (d := d) 0 0 (-(N : ℤ)) (by omega) ∧ (Q ∩ K).Nonempty},
                energyMeasureOf s (μ ω) hA Q ^ b ≤
              ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * (T b - ε)))) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP2
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ae_sum_energyMeasureOf_le d hd cstar hcstar κ hκ p0 P hp0 hp02 hP2
  obtain ⟨_, γ₂, -, hγ₂, H₂⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hval, -, hsum⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  refine ⟨ξe, hval, fun μ hμ K hK hKD b hb ε hε ↦ ?_⟩
  filter_upwards [hsum μ hμ K hK hKD b hb ε hε, (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ).1] with ω hω hA
  refine ⟨hA, (hω hA).mono fun N hN s ↦ ?_⟩
  exact (finsum_cubeCells_inter K N _ _).trans_le (hN s)

end ScalarMultifractal
