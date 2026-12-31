module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Exponents.Second.Pass2.Sphere
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Exponents.Quenched.Interp
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Genealogy.Translated.Polar
import IntermittentField.Exponents.Second.Pass2.Limit
import IntermittentField.Exponents.Second.Pass2.Two
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Step 1: trace moments of the cell averages of `𝕐_Q`, one order and all orders (08:284-285).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 1: the trace by the sphere average (08:284) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 IntermittentField.Dimension

variable {d : ℕ}

theorem quenched_trace_le_sphere (hd : 0 < d) {Y : Mat d} (hY : Y.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    Matrix.trace Y ^ q ≤ (d : ℝ) ^ q * ∫ ξ : USphere d,
      vecDot (WithLp.ofLp ξ.1) (matVecMul Y (WithLp.ofLp ξ.1)) ^ q ∂sphereProb d := by
  classical
  open scoped MatrixOrder in
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  have hF : 0 ≤ MatrixChaos.frobNorm S := Real.sqrt_nonneg _
  have htr : Matrix.trace (star S * S) = MatrixChaos.frobNorm S ^ 2 := by
    have h2 : 0 ≤ (Matrix.transpose S * S).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    rw [MatrixChaos.frobNorm, MatrixChaos.frob, Real.sq_sqrt h2]
    simp [Matrix.star_eq_conjTranspose]
  have hquad : ∀ v : Vec d, vecDot v (matVecMul (star S * S) v) = vecNorm (matVecMul S v) ^ 2 := fun v ↦ by
    simpa [Matrix.star_eq_conjTranspose] using gncells_quad_gram S v
  have hcont := extwo_sphere_cont S
  have key := extwo_frob_le_sphere hd S (p := 2 * q) (by linarith)
  simp_rw [hquad]
  rw [htr]
  have e1 : ∀ ξ : USphere d, (vecNorm (matVecMul S (WithLp.ofLp ξ.1)) ^ 2) ^ q =
      vecNorm (matVecMul S (WithLp.ofLp ξ.1)) ^ (2 * q) := fun ξ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (vecNorm_nonneg _)]
    norm_num
  simp_rw [e1]
  have e2 : (MatrixChaos.frobNorm S ^ 2) ^ q = MatrixChaos.frobNorm S ^ (2 * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF]
    norm_num
  rw [e2]
  have hdq : (d : ℝ) ^ (-(2 * q / 2)) = ((d : ℝ) ^ q)⁻¹ := by
    rw [show -(2 * q / 2) = -q by ring, Real.rpow_neg (Nat.cast_nonneg _)]
  rw [hdq] at key
  have hpos : 0 < (d : ℝ) ^ q := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  rw [inv_mul_le_iff₀ hpos] at key
  exact key

end

section
/-! ### Quenched exponents, Step 1: the trace moments for one order `q` (08:284) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

variable {d : ℕ}

/-- A polynomial factor is absorbed by an exponential one. -/
theorem quenched_poly_le_exp (K s δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, K * ((N : ℝ) + 3) ^ s ≤ (3 : ℝ) ^ ((N : ℝ) * δ) := by
  set b : ℝ := δ * Real.log 3 / 2 with hb
  have hb0 : 0 < b := by positivity
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop s hb0).def (c := Real.exp (-(3 * b))) (Real.exp_pos _)
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun N : ℕ ↦ Real.exp (b * N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb0)
  filter_upwards [h2.eventually h1, h3.eventually_ge_atTop |K|, eventually_ge_atTop 0] with N hN hK _
  have hN0 : (0 : ℝ) < (N : ℝ) + 3 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _), Real.norm_of_nonneg (Real.exp_pos _).le] at hN
  have e1 : Real.exp (-(3 * b)) * Real.exp (b * ((N : ℝ) + 3)) = Real.exp (b * N) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1] at hN
  have e2 : (3 : ℝ) ^ ((N : ℝ) * δ) = Real.exp (b * N) * Real.exp (b * N) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]; congr 1; rw [hb]; ring
  rw [e2]
  calc K * ((N : ℝ) + 3) ^ s ≤ |K| * Real.exp (b * N) :=
        (mul_le_mul (le_abs_self K) hN (Real.rpow_nonneg hN0.le _) (abs_nonneg _)).trans' le_rfl
    _ ≤ Real.exp (b * N) * Real.exp (b * N) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le

theorem quenched_cellAvg_mono {s : Set (Fin d → ℤ)} (hs : s.Finite) {f g : s → ℝ} {c : ℝ}
    (h : ∀ y, f y ≤ c * g y) : cellAvg s f ≤ c * cellAvg s g := by
  have := hs.to_subtype
  have := Fintype.ofFinite s
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ h y) (Nat.cast_nonneg _)

theorem quenched_measurable_cellAvg {Ω : Type*} [MeasurableSpace Ω] {s : Set (Fin d → ℤ)} (hs : s.Finite)
    {g : s → Ω → ℝ} (hg : ∀ y, Measurable (g y)) : Measurable fun ω ↦ cellAvg s (fun y ↦ g y ω) := by
  have := hs.to_subtype
  have := Fintype.ofFinite s
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact (Finset.measurable_sum _ fun y _ ↦ hg y).div_const _

/-- One order `q`: the trace moments of the cell averages of `𝕐_Q`, almost surely. -/
theorem quenched_trace_one (hd : 2 ≤ d) [NeZero d] (M : ABKModel d)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hmeas : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E)
    (hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef)
    (e' : Vec d) {q γ C a : ℝ} (hq : 1 ≤ q) (hC : 0 < C) (ha : 0 < a)
    (hdiss : ∀ (N : ℤ) (hN : 2 ≤ N), dissipationMoment M μ q N hN ≤
      ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
        inviscidStructureFn M e' (2 * q) N hN)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
      ((k : ℝ) + 2)) atTop (𝓝 a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ Matrix.trace
        (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
          μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
        (3 : ℝ) ^ ((N : ℝ) * (a - γ * q + ε)) := by
  have hq0 : 0 < q := by linarith
  have hfin := finite_cellIndex d
  have hmeasN : ∀ N : ℕ, Measurable fun ω ↦ cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ Matrix.trace
      (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
        μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) := fun N ↦ by
    have h2 : Measurable fun A : Mat d ↦ Matrix.trace A := (Continuous.matrix_trace continuous_id).measurable
    refine quenched_measurable_cellAvg (hfin _ _) fun y ↦ ?_
    exact (h2.comp (extwo_energyMeasure_meas hmeas _ (measurableSet_cube _ _))).pow_const q
  -- the mean bound
  have hmean : ∀ N : ℕ, ∀ hN : 2 ≤ N, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2))
      (fun y ↦ Matrix.trace (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
        μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ q) * dissipationMoment M μ q (N : ℤ) (by omega) := fun N hN ↦ by
    unfold dissipationMoment
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hpsd.mono fun ω hω ↦ ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (quenched_cellAvg_mono (hfin _ _) fun y ↦ ?_)
    refine quenched_trace_le_sphere (Nat.pos_of_ne_zero (NeZero.ne d)) ?_ hq
    exact (hω _ (measurableSet_cube _ _)).smul (inv_nonneg.2 ENNReal.toReal_nonneg)
  have hcongr : ∀ (n n' : ℤ) (h : 2 ≤ n) (h' : 2 ≤ n'), n = n' →
      inviscidStructureFn M e' (2 * q) n h = inviscidStructureFn M e' (2 * q) n' h' := by
    rintro n n' h h' rfl; rfl
  have hS := quenched_le_exp_of_logb (T := fun k : ℕ ↦ inviscidStructureFn M e' (2 * q) ((k : ℤ) + 2) (by omega))
    ha hε hlim
  have hd0 : 0 < (d : ℝ) ^ q := Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos d) _
  have hbig := quenched_poly_le_exp ((d : ℝ) ^ q * C) (24 * q) (ε / 4) (by positivity)
  have hmean' : ∀ᶠ N : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2))
      (fun y ↦ Matrix.trace (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
        μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * (a - γ * q + ε / 2))) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 hS
    filter_upwards [eventually_ge_atTop (K + 2), hbig] with N hN hb
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    refine (hmean (k + 2) (by omega)).trans ?_
    have hSk := hK k (by omega)
    refine (mul_le_mul' le_rfl (hdiss ((k + 2 : ℕ) : ℤ) (by omega))).trans ?_
    rw [hcongr ((k + 2 : ℕ) : ℤ) ((k : ℤ) + 2) (by omega) (by omega) (by push_cast; ring)]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hSk)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast at hb ⊢
    have e1 : (3 : ℝ) ^ (((k : ℝ) + 2) * (a - γ * q + ε / 2)) =
        (3 : ℝ) ^ (((k : ℝ) + 2) * (ε / 4)) * ((3 : ℝ) ^ (-(γ * q * ((k : ℝ) + 2))) *
          (3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 4))) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [e1]
    calc (d : ℝ) ^ q * (C * ((k : ℝ) + 2 + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * ((k : ℝ) + 2))) *
          (3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 4)))
        = ((d : ℝ) ^ q * C * ((k : ℝ) + 2 + 3) ^ (24 * q)) * ((3 : ℝ) ^ (-(γ * q * ((k : ℝ) + 2))) *
          (3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε / 4))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  exact quenched_ae_eventually_le M.P.toMeasure (Eventually.of_forall fun N ↦ (hmeasN N).aemeasurable)
    (a - γ * q) hε hmean'

end

section
/-! ### Quenched exponents, Step 1: the trace moments for all orders (08:284-285) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

theorem quenched_trace_all (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ crg₀ : ℝ, 0 < crg₀ ∧ ∀ crg : ℝ, 0 < crg → crg ≤ crg₀ →
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ ξ : ℝ → ℝ, ConvexOn ℝ (Set.Icc 2 pstar) ξ →
      (∀ p ∈ Set.Icc 2 pstar, p * γ / 2 ≤ ξ p) →
      (∀ p ∈ Set.Icc 2 pstar, Tendsto (fun k : ℕ ↦
        Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal / ((k : ℝ) + 2)) atTop
        (𝓝 (ξ p))) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ Matrix.trace
          (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
            μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
          (3 : ℝ) ^ ((N : ℝ) * (ξ (2 * q) - γ * q + ε)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨crg₀, hcrg₀, HT⟩ := extwo_two d hd cstar hcstar κ hκ
  obtain ⟨C0, γ2, -, hγ2, H2⟩ := isEnergyMeasure_properties d hd cstar hcstar
  refine ⟨crg₀, hcrg₀, fun crg hcrg hle ↦ ?_⟩
  obtain ⟨γB, hγB, H⟩ := HT crg hcrg hle
  refine ⟨min γB γ2, lt_min hγB hγ2, fun γ hγ hle' ↦ ?_⟩
  obtain ⟨hp4, HQ⟩ := H γ hγ (hle'.trans (min_le_left _ _))
  refine ⟨hp4, fun M hM hrot μ hμ e' he' ξ hconv hlow hlim ↦ ?_⟩
  set ps : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) with hps
  have hpsd := (H2 γ hγ (hle'.trans (min_le_right _ _)) M hM hrot μ hμ).1
  have hmeas := hμ.2.1
  have htr : ∀ᵐ ω ∂M.P.toMeasure, ∀ (N : ℕ) (y : cellIndex d (-(N : ℤ)) (-2)), 0 ≤ Matrix.trace
      (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
        μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) :=
    hpsd.mono fun ω hψ N y ↦
      ((hψ _ (measurableSet_cube _ _)).smul (inv_nonneg.2 ENNReal.toReal_nonneg)).trace_nonneg
  have hconv' : ConvexOn ℝ (Set.Icc 2 ps) (fun s ↦ ξ s + (-(γ / 2)) * s) :=
    hconv.add (((-(γ / 2)) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Icc 2 ps))
  have key := quenched_interp_ae (μ := M.P.toMeasure) (fun N : ℕ ↦ finite_cellIndex d (-(N : ℤ)) (-2)) htr
    (a := 2) (b := ps) (c := 2) two_pos (by linarith) two_pos hconv' (fun p hp ↦ by linarith [hlow p hp])
    (fun r hr ε hε ↦ by
      obtain ⟨c, C, hc, hC, HM⟩ := HQ (r / 2) (by linarith [hr.1]) (by linarith [hr.2])
      have hξr : 0 < ξ r := by have := hlow r hr; nlinarith [hr.1]
      have := quenched_trace_one hd M μ hmeas hpsd e' (q := r / 2) (γ := γ) (a := ξ r) (by linarith [hr.1]) hC hξr
        (fun N hN ↦ by
          have := (HM M hM hrot μ hμ e' he' N hN).2.2.2
          convert this using 3)
        (by convert hlim r hr using 6; ring) hε
      rwa [show ξ r - γ * (r / 2) + ε = ξ r + (-(γ / 2)) * r + ε by ring] at this)
  filter_upwards [key] with ω hω q hq1 hq2 ε hε
  refine (hω (2 * q) ⟨by linarith, by linarith⟩ ε hε).mono fun N hN ↦ ?_
  have e : ξ (2 * q) + (-(γ / 2)) * (2 * q) = ξ (2 * q) - γ * q := by ring
  rw [e, show 2 * q / 2 = q by ring] at hN
  exact hN

end

end IntermittentField
