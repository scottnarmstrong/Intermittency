module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.One.Blocks.Restrict
import AnomalousScaling.FirstOrder.Mean.Symmetry
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Fresh.Inner.Symmetry
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Ext.Energy.Total
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Inviscid.MeasureExists.Static
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Blocks.Symmetry

/-! # The mean of `M^S(D)` (Section 14.1, Step 2a)

Source: `sections/14b-one.tex:46-48`. The restricted measure `M^S` is equivariant under the signed
permutations, so `𝔼 M^S(D)` is a multiple of `Id`; under (e.one0.half) the multiple is at least `2β`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02 MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Blocks

variable {d : ℕ} {S : Set (EReal × EReal)}

/-- The local dimensions are carried along by an isometry. -/
private theorem localDims_map {p : Measure (Vec d)} {φ : Vec d ≃ᵢ Vec d} (x : Vec d) :
    localDims (p.map φ) (φ x) = localDims p x := by
  have h (r : ℝ) : p.map φ (Metric.ball (φ x) r) = p (Metric.ball x r) := by
    rw [Measure.map_apply φ.continuous.measurable Metric.isOpen_ball.measurableSet,
      φ.preimage_ball, φ.symm_apply_apply]
  simp only [localDims, lowerLocalDim, upperLocalDim, h]

/-- A signed permutation as an isometry of the sup norm. -/
private theorem exists_isometry {R : Mat d} (hS : IsSignedPermutationMatrix R) :
    ∃ φ : Vec d ≃ᵢ Vec d, ⇑φ = matVecMul R := by
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff _ _).2 hS.mul_transpose_self
  obtain ⟨-, -, hpres, -⟩ := FirstOrder.mean_signedPermutation_geometry hS
  have hcube (t : ℝ) (x : Vec d) : ‖t • matVecMul R x‖ < 1 / 2 ↔ ‖t • x‖ < 1 / 2 := by
    have h := hpres 0 (t • x)
    rw [mem_cube_iff_norm_sub_lt, mem_cube_iff_norm_sub_lt, sub_zero, sub_zero, zpow_zero] at h
    rwa [show matVecMul R (t • x) = t • matVecMul R x from Matrix.mulVec_smul R t x] at h
  have hlt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      (2 * b)⁻¹ * a < 1 / 2 ∧ ¬ (2 * b)⁻¹ * b < 1 / 2 := by
    have hb : 0 < b := ha.trans_lt hab
    constructor
    · rw [inv_mul_lt_iff₀ (by positivity)]
      linarith only [hab]
    · rw [inv_mul_lt_iff₀ (by positivity)]
      linarith only
  have hn (x : Vec d) : ‖matVecMul R x‖ = ‖x‖ := by
    rcases lt_trichotomy ‖matVecMul R x‖ ‖x‖ with h | h | h
    · have hp : (0 : ℝ) ≤ (2 * ‖x‖)⁻¹ := by positivity
      have hc := hcube (2 * ‖x‖)⁻¹ x
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp] at hc
      exact absurd (hc.1 (hlt (norm_nonneg _) h).1) (hlt (norm_nonneg _) h).2
    · exact h
    · have hp : (0 : ℝ) ≤ (2 * ‖matVecMul R x‖)⁻¹ := by positivity
      have hc := hcube (2 * ‖matVecMul R x‖)⁻¹ x
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp] at hc
      exact absurd (hc.2 (hlt (norm_nonneg _) h).1) (hlt (norm_nonneg _) h).2
  exact ⟨⟨⟨matVecMul R, matVecMul (matTranspose R), matVecMul_transpose_matVecMul hR,
    matVecMul_matVecMul_transpose hR⟩,
    AddMonoidHomClass.isometry_of_norm (Matrix.mulVecLin R) hn⟩, rfl⟩

/-- `M^S(D)` is equivariant. -/
private theorem dimRestrict_conj {A B : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hB : ∀ E, MeasurableSet E → (B E).PosSemidef)
    {R : Mat d} (hR : IsSignedPermutationMatrix R) (h : A = conjMeasure R B) (hS : MeasurableSet S) :
    dimRestrict S A hA Set.univ = R * dimRestrict S B hB Set.univ * R.transpose := by
  obtain ⟨φ, hφ⟩ := exists_isometry hR
  obtain ⟨-, -, hpres, -⟩ := FirstOrder.mean_signedPermutation_geometry hR
  have hRR : R.transpose * R = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff _ _).2 hR.mul_transpose_self
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 this
  have hτ : traceMeasure A hA = (traceMeasure B hB).map φ := by
    ext E hE
    have hE' : MeasurableSet (φ ⁻¹' E) := φ.continuous.measurable hE
    rw [Measure.map_apply φ.continuous.measurable hE, traceMeasure_apply hA hE,
      traceMeasure_apply hB hE']
    subst h
    rw [conjMeasure_apply R B hE, ← hφ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR, Matrix.one_mul]
  have hset : matVecMul R ⁻¹' dimSet S A hA = dimSet S B hB := by
    ext x
    have hx : localDims (traceMeasure A hA) (matVecMul R x) = localDims (traceMeasure B hB) x := by
      rw [hτ, ← hφ]
      exact localDims_map x
    simp only [dimSet, Set.mem_preimage, Set.mem_inter_iff, hpres, hx]
  rw [dimRestrict_apply hA hS .univ, dimRestrict_apply hB hS .univ, Set.univ_inter, Set.univ_inter,
    ← hset]
  have h' := conjMeasure_apply R B (measurableSet_dimSet hA hS)
  rw [← h']
  exact congrArg (· (dimSet S A hA)) h

/-- An energy measure of a law may be taken with positive semidefinite values at every realization. -/
theorem exists_isEnergyMeasure_posSemidef (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∃ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ ∧
        ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_isEnergyMeasure d hd cstar hcstar
  obtain ⟨_, γ₂, _, hγ₂, H₂⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ↦ ?_⟩
  have := neZero_of_model M
  obtain ⟨μ, hμ⟩ := (H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot).1 0
  have hp := (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ).1
  classical
  let N := toMeasurable M.P.toMeasure {ω | ¬ ∀ E, MeasurableSet E → (μ ω E).PosSemidef}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : M.P.toMeasure N = 0 := (measure_toMeasurable _).trans (ae_iff.1 hp)
  let μ' (ω : ℤ → ShellField d) : VectorMeasure (Vec d) (Mat d) := if ω ∈ N then 0 else μ ω
  have hae : ∀ᵐ ω ∂M.P.toMeasure, μ' ω = μ ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    exact ite_eq_right hω
  refine ⟨μ', ⟨fun ω E hE ↦ ?_, fun E hE ↦ ?_, fun f hf p hp ↦ ?_⟩, fun ω E hE ↦ ?_⟩
  · by_cases h : ω ∈ N
    · simp [μ', h]
    · simp only [μ', h, ite_false]
      exact hμ.1 ω E hE
  · have h : (fun ω ↦ μ' ω E) = fun ω ↦ if ω ∈ N then 0 else μ ω E := by
      funext ω
      by_cases h : ω ∈ N <;> simp [μ', h]
    rw [h]
    exact Measurable.ite hN measurable_const (hμ.2.1 E hE)
  · refine (hμ.2.2 f hf p hp).congr fun ν ↦ lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω]
  · by_cases h : ω ∈ N
    · simpa [μ', h] using Matrix.PosSemidef.zero
    · simp only [μ', h, ite_false]
      by_contra hc
      exact h (subset_toMeasurable _ _ fun h' ↦ hc (h' E hE))

/-- **`𝔼 M^S(D) = c Id` with `c ≥ 2β`** (Step 2a), `β = c_tr 9^{-d}/4`, for an energy measure `μ` with
positive semidefinite values and a Borel set `S` with (e.one0.half). The constant `c_tr`, hence `β`,
depends on `d` and `c_*`. `M^S` is carried by `A_*`, so its value on `D` is that on the whole space. -/
theorem exists_mean_dimRestrict (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ β γ₀ : ℝ, 0 < β ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M →
      ∀ (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ →
      ∀ (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (S : Set (EReal × EReal)), MeasurableSet S →
      (∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure) / 2 ≤
        ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure →
      (∀ a b, Integrable (fun ω ↦ dimRestrict S (μ ω) (hμ ω) Set.univ a b) M.P.toMeasure) →
      ∃ c : ℝ, 2 * β ≤ c ∧ ∀ a b, ∫ ω, dimRestrict S (μ ω) (hμ ω) Set.univ a b ∂M.P.toMeasure =
        c * (1 : Mat d) a b := by
  obtain ⟨γ₀, ct, _, hγ₀, hct, _, H⟩ := exenergy_total d hd cstar hcstar
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hV : 0 < (volume (cube (0 : Vec d) (-2))).toReal := by
    rw [TwoLevel.chain_volume_cube]; positivity
  set V := (volume (cube (0 : Vec d) (-2))).toReal
  refine ⟨ct * V / 4, γ₀, by positivity, hγ₀, fun γ hγ hle M hM hrot μ hE hμ S hS hhalf hint ↦ ?_⟩
  let X (ω : ℤ → ShellField d) : Mat d := dimRestrict S (μ ω) (hμ ω) Set.univ
  have hconj {R : Mat d} (hR : IsSignedPermutationMatrix R) :
      R.transpose * Matrix.of (fun a b ↦ ∫ ω, X ω a b ∂M.P.toMeasure) * R =
        Matrix.of fun a b ↦ ∫ ω, X ω a b ∂M.P.toMeasure := by
    have hO : R ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
      (Matrix.mem_orthogonalGroup_iff _ _).2 hR.mul_transpose_self
    have hRR : R.transpose * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hO
    have hmp : MeasurePreserving (envPull (d := d) R 0) M.P.toMeasure M.P.toMeasure :=
      ⟨measurable_envPull R 0, map_envPull M hrot hO 0⟩
    have hent (B : Mat d) (a b : Fin d) : (R.transpose * B * R) a b =
        ∑ e, ∑ c, R c a * B c e * R e b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    ext a b
    have h₁ : ∫ ω, X ω a b ∂M.P.toMeasure = ∫ ω, X (envPull R 0 ω) a b ∂M.P.toMeasure := by
      have h := integral_map (μ := M.P.toMeasure) hmp.measurable.aemeasurable
        (f := fun ω ↦ X ω a b) (by rw [hmp.map_eq]; exact (hint a b).1)
      rwa [hmp.map_eq] at h
    have h₂ : ∀ᵐ ω ∂M.P.toMeasure, X (envPull R 0 ω) a b = ∑ e, ∑ c, R c a * X ω c e * R e b := by
      filter_upwards [ae_eq_conj_map M hrot hE hR] with ω hω
      have h := dimRestrict_conj (hμ ω) (hμ (envPull R 0 ω)) hR hω hS
      rw [← hent, show X ω = _ from h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul,
        Matrix.mul_assoc, hRR, Matrix.mul_one]
    rw [hent]
    simp only [Matrix.of_apply]
    rw [h₁, integral_congr_ae h₂, integral_finsetSum _ fun e _ ↦ integrable_finsetSum _ fun c _ ↦
      ((hint c e).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ ((hint c e).const_mul _).mul_const _]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [integral_mul_const, integral_const_mul]
  obtain ⟨c, hc⟩ := isScalarMatrix_of_isSignFlipInvariant_of_isSwapInvariant
    (A := Matrix.of fun a b ↦ ∫ ω, X ω a b ∂M.P.toMeasure)
    (fun i ↦ by
      simpa only [signFlipMatrix, Matrix.diagonal_transpose] using
        hconj (isSignedPermutationMatrix_signFlipMatrix i))
    (fun i j ↦ by
      simpa only [Matrix.transpose_swap] using hconj (isSignedPermutationMatrix_swap i j))
  have hc' (a b : Fin d) : ∫ ω, X ω a b ∂M.P.toMeasure = c * (1 : Mat d) a b := by
    simpa using congrFun (congrFun hc a) b
  refine ⟨c, ?_, hc'⟩
  -- the trace
  have htr : ∫ ω, Matrix.trace (X ω) ∂M.P.toMeasure = d * c := by
    refine (integral_finsetSum _ fun a _ ↦ hint a a).trans ((Finset.sum_congr rfl fun a _ ↦ hc' a a).trans ?_)
    simp
  have hlow : ENNReal.ofReal (ct * (d * V)) ≤
      ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∂M.P.toMeasure := by
    obtain ⟨he, hl, -⟩ := (H γ hγ hle M hM hrot).2 μ hE 2 le_rfl
    rw [he] at hl
    rw [ENNReal.ofReal_mul' (by positivity)]
    refine (mul_le_mul_left hl _).trans_eq ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [traceMeasure_apply _ (measurableSet_cube 0 (-2)), ← ENNReal.ofReal_mul' (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  have hX : ∫⁻ ω, traceMeasure (μ ω) (hμ ω) (dimSet S (μ ω) (hμ ω)) ∂M.P.toMeasure =
      ENNReal.ofReal (d * c) := by
    have hti : Integrable (fun ω ↦ Matrix.trace (X ω)) M.P.toMeasure :=
      integrable_finsetSum _ fun a _ ↦ hint a a
    rw [← htr, ofReal_integral_eq_lintegral_ofReal hti
      (.of_forall fun ω ↦ (posSemidef_dimRestrict (hμ ω) hS _ .univ).trace_nonneg)]
    refine lintegral_congr fun ω ↦ ?_
    rw [traceMeasure_apply _ (measurableSet_dimSet (hμ ω) hS)]
    refine congrArg (fun B ↦ ENNReal.ofReal (Matrix.trace B)) ?_
    exact ((dimRestrict_apply (hμ ω) hS .univ).trans (by rw [Set.univ_inter])).symm
  have h := (ENNReal.div_le_div_right hlow 2).trans (hhalf.trans_eq hX)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hpos : 0 < ct * (d * V) := by positivity
  rw [h2, ← ENNReal.ofReal_div_of_pos two_pos] at h
  have h' := ENNReal.ofReal_le_ofReal_iff'.1 h
  have h'' : ct * (d * V) / 2 ≤ d * c := h'.resolve_right (by linarith only [hpos])
  refine le_of_mul_le_mul_left ?_ hd0
  linarith only [h'']

end ScalarMultifractal.One.Blocks
