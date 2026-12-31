module

public import QuenchedIntermittency.Ext.UpdB.Shells.CellLayer
public import QuenchedIntermittency.Ext.UpdB.Shells.HodgePairs
import QuenchedIntermittency.Ext.UpdB.Shells.WeakTests
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.FirstOrder.Defs.Displays

/-! # The pairing of one shell with the gradient of a solution

Steps A3 and A4 of `sections/13-bshells.tex` (lines 32–88), for one shell and with the full
coefficient field: a vector field with a Hodge pair at the scale `ρ` is paired with the gradient of
a solution in a cube of side at least `ρ`. A cutoff at the distance `ρ` from the boundary replaces
the boundary integrals of the source, and the gradient part is tested in the equation.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A bounded continuous field has an integrable product with a square integrable field. -/
theorem integrable_vecDot_of_hasSize {Q : TriadicCube d} {F g : Vec d → Vec d} {A L : ℝ}
    (hF : ∀ i, HasSize (fun x ↦ F x i) A L)
    (hg : ∀ i, MemLp (fun x ↦ g x i) 2 (volume.restrict (openCubeSet Q))) :
    IntegrableOn (fun x ↦ vecDot (F x) (g x)) (openCubeSet Q) := by
  have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [openCubeSet_eq_cube]
    exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
  have h : Integrable (fun x ↦ ∑ i, F x i * g x i) (volume.restrict (openCubeSet Q)) :=
    integrable_finsetSum _ fun i _ ↦ MemLp.integrable_mul (p := 2) (q := 2)
      (MemLp.of_bound (hF i).1.aestronglyMeasurable A (ae_of_all _ (hF i).2.1)) (hg i)
  exact h

/-- Bounds on the cells of a layer give a bound on the cube. -/
theorem abs_average_le_of_layer {Q : TriadicCube d} {u : ℕ} {g e : Vec d → ℝ}
    (hg : IntegrableOn g (openCubeSet Q)) (he : IntegrableOn e (openCubeSet Q))
    (he₀ : ∀ᵐ x ∂volume.restrict (openCubeSet Q), 0 ≤ e x) {c : ℝ} (hc : 0 ≤ c)
    {β : TriadicCube d → ℝ} (h : ∀ P ∈ descendantsAtDepth Q u, |volumeAverage (openCubeSet P) g| ≤
      c * (β P * Real.sqrt (volumeAverage (openCubeSet P) e))) :
    |volumeAverage (openCubeSet Q) g| ≤ c * (Real.sqrt (descendantsAverage Q u fun P ↦ β P ^ 2) *
      Real.sqrt (volumeAverage (openCubeSet Q) e)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (layer_mul_sqrt_mean_le Q u he he₀ β) hc)
  rw [average_openCubeSet_eq_layer Q u hg, abs_le, ← neg_one_mul, ← descendantsAverage_mul_left,
    ← descendantsAverage_mul_left]
  exact ⟨descendantsAverage_le_descendantsAverage Q u fun P hP ↦ by
      linarith only [(abs_le.1 (h P hP)).1],
    descendantsAverage_le_descendantsAverage Q u fun P hP ↦ (abs_le.1 (h P hP)).2⟩

/-- Minkowski's inequality for the errors of a layer and a constant. -/
theorem sqrt_layer_centredError_add_le [NeZero d] (Q : TriadicCube d) (u : ℕ) (b : CoeffField d)
    (σ : ℝ) (H : TriadicCube d → Mat d) {h : ℝ} (hh : 0 ≤ h) :
    Real.sqrt (descendantsAverage Q u fun P ↦ (centredError b σ H P + h) ^ 2) ≤
      Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) + h := by
  set a := descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2
  have ha : 0 ≤ a := descendantsAverage_nonneg Q u _ fun P _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h₁ : descendantsAverage Q u (fun P ↦ (centredError b σ H P + h) ^ 2) =
      a + (2 * h * descendantsAverage Q u (centredError b σ H) + h ^ 2) := by
    rw [← descendantsAverage_mul_left, ← descendantsAverage_const Q u (h ^ 2),
      ← descendantsAverage_add, ← descendantsAverage_add]
    congr 1
    funext P
    ring
  have h₂ : descendantsAverage Q u (centredError b σ H) ≤ Real.sqrt a := by
    have h := descendantsAverage_sqrt_le_sqrt_descendantsAverage_of_nonneg Q u
      (fun P ↦ centredError b σ H P ^ 2) fun P _ ↦ sq_nonneg _
    simpa only [Real.sqrt_sq (centredError_nonneg b σ H _)] using h
  rw [h₁, add_sq, Real.sq_sqrt ha]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ hh]

/-- The gradient of a test function which varies at a scale above the cells is almost
orthogonal to the gradient of a solution. -/
theorem layer_gradient_pairing [NeZero d] {Q : TriadicCube d} {u : ℕ} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    {H : TriadicCube d → Mat d} {h : ℝ} (hh : 0 ≤ h)
    (hH : ∀ P ∈ descendantsAtDepth Q u, matTranspose (H P) = -H P ∧ (∀ i j, |H P i j| ≤ h * σ) ∧
      centredError b σ H P ≤ 1)
    {G : Vec d → Vec d} {B : ℝ}
    (hG : ∀ i, HasSize (fun x ↦ G x i) B (B * ((3 : ℝ) ^ (Q.scale - u))⁻¹))
    (Ψ : H10Function (openCubeSet Q)) (hΨ : ∀ i, (fun x ↦ Ψ.toH1Function.grad x i)
      =ᵐ[volume.restrict (openCubeSet Q)] fun x ↦ G x i) :
    |volumeAverage (openCubeSet Q) (fun x ↦ vecDot (G x) (w.grad x))| ≤
      32 * d * (d + 1) * B * (Real.sqrt σ)⁻¹ *
        (Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) + h) *
          Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) := by
  have hB : 0 ≤ B := (hG ⟨0, Nat.pos_of_neZero d⟩).nonneg
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hflux := compare_memVectorL2_flux hb w.grad_memVectorL2
  obtain ⟨he, he₀⟩ := gradEnergy_integrable hb w
  have hGw := integrable_vecDot_of_hasSize hG w.gradMemL2
  have hGf : IntegrableOn (fun x ↦ vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x))
      (openCubeSet Q) := by
    refine integrable_vecDot_of_hasSize hG fun i ↦ ?_
    exact (hflux.eval i).sub ((w.gradMemL2 i).const_mul σ)
  have hzero : ∫ x in openCubeSet Q, vecDot (G x) (matVecMul (b x) (w.grad x)) = 0 := by
    have h₀ := hw Ψ
    rw [show (∫ x in openCubeSet Q, vecDot ((0 : Vec d → Vec d) x) (Ψ.toH1Function.grad x)) = 0 by
      simp [vecDot], neg_zero] at h₀
    rw [← h₀]
    refine integral_congr_ae ((ae_all_iff.2 hΨ).mono fun x hx ↦ ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : Ψ.toH1Function.grad x i = G x i := hx i
      rw [hi, mul_comm]
  have hmain : volumeAverage (openCubeSet Q)
      (fun x ↦ vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x)) =
      -(σ * volumeAverage (openCubeSet Q) (fun x ↦ vecDot (G x) (w.grad x))) := by
    have hp (x : Vec d) : vecDot (G x) (matVecMul (b x) (w.grad x)) =
        vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x) +
          σ * vecDot (G x) (w.grad x) := by
      simp only [vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hp] at hzero
    rw [integral_add hGf (hGw.const_mul σ), integral_const_mul] at hzero
    rw [volumeAverage, volumeAverage, eq_neg_of_add_eq_zero_left hzero]
    ring
  have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
      |volumeAverage (openCubeSet P)
        (fun x ↦ vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x))| ≤
      (32 * d * (d + 1) * B * Real.sqrt σ) * ((centredError b σ H P + h) *
        Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w))) := by
    obtain ⟨hskew, hsize, hE⟩ := hH P hP
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
    have hscale : P.scale = Q.scale - u := scale_eq_sub_of_mem_descendantsAtDepth hP
    have hGP (i : Fin d) : HasSize (fun x ↦ G x i) B (B * ((3 : ℝ) ^ P.scale)⁻¹) := by
      rw [hscale]; exact hG i
    have hHG (i : Fin d) : HasSize (fun x ↦ matVecMul (H P) (G x) i) (d * (h * σ * B))
        (d * (h * σ * B) * ((3 : ℝ) ^ P.scale)⁻¹) := by
      have hs' := HasSize.sum (Finset.univ : Finset (Fin d)) (f := fun j x ↦ H P i j * G x j)
        (A := h * σ * B) (L := h * σ * B * ((3 : ℝ) ^ P.scale)⁻¹) fun j _ ↦ by
          refine ((HasSize.const (H P i j)).mul (hGP j)).mono
            (mul_le_mul_of_nonneg_right (hsize i j) hB) ?_
          rw [zero_mul, add_zero, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsize i j) (by positivity)
      rw [Finset.card_univ, Fintype.card_fin, ← mul_assoc (d : ℝ) (h * σ * B)] at hs'
      exact hs'
    have h₁ := (layer_cell_pairing hP hb hσ w hw hskew hE hGP).2
    have h₂ := (layer_cell_pairing hP hb hσ w hw hskew hE hHG).1
    have hi₂ : IntegrableOn (fun x ↦ vecDot (matVecMul (H P) (G x)) (w.grad x)) (openCubeSet P) :=
      (integrable_vecDot_of_hasSize hHG w.gradMemL2).mono_set hsub
    have hp (x : Vec d) : vecDot (G x) (matVecMul (b x - H P) (w.grad x) - σ • w.grad x) =
        vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x) +
          vecDot (matVecMul (H P) (G x)) (w.grad x) := by
      have hsk : vecDot (matVecMul (H P) (G x)) (w.grad x) =
          -vecDot (G x) (matVecMul (H P) (w.grad x)) := by
        simp only [vecDot, matVecMul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show H P j i = -H P i j from congrFun (congrFun hskew i) j]
        ring
      rw [hsk, sub_matVecMul]
      simp only [vecDot, Pi.sub_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hp] at h₁
    have hadd := integral_add (hGf.mono_set hsub) hi₂
    have ha : volumeAverage (openCubeSet P) (fun x ↦
        vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x) +
          vecDot (matVecMul (H P) (G x)) (w.grad x)) =
        volumeAverage (openCubeSet P)
          (fun x ↦ vecDot (G x) (matVecMul (b x) (w.grad x) - σ • w.grad x)) +
        volumeAverage (openCubeSet P) (fun x ↦ vecDot (matVecMul (H P) (G x)) (w.grad x)) := by
      rw [volumeAverage, hadd, mul_add]
      rfl
    rw [ha] at h₁
    set N := Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w))
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hσs : σ * (Real.sqrt σ)⁻¹ = Real.sqrt σ := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    have h₂' : 32 * d * (d * (h * σ * B)) * (Real.sqrt σ)⁻¹ * N =
        32 * d * d * B * Real.sqrt σ * (h * N) := by
      linear_combination 32 * d * d * h * B * N * hσs
    rw [h₂'] at h₂
    have hE₀ := centredError_nonneg b σ H P
    have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hx : 0 ≤ d * B * Real.sqrt σ * (centredError b σ H P * N) := by positivity
    have hy : 0 ≤ d * B * Real.sqrt σ * (h * N) := by positivity
    have hx' : 0 ≤ d * (d * B * Real.sqrt σ * (centredError b σ H P * N)) := by positivity
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, hx, hy, hx']
  have hlayer := abs_average_le_of_layer hGf he he₀ (by positivity) hcell
  rw [hmain, abs_neg, abs_mul, abs_of_pos hσ] at hlayer
  have htri := sqrt_layer_centredError_add_le Q u b σ H hh
  set N := Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have h₁ := hlayer.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htri hN)
    (by positivity))
  refine le_of_mul_le_mul_left (h₁.trans_eq ?_) hσ
  have hσs : σ * (Real.sqrt σ)⁻¹ = Real.sqrt σ := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  linear_combination -(32 * d * (d + 1) * B *
    (Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) + h) * N) * hσs

/-- A field which vanishes away from the boundary layer has a small pairing with the gradient
of a solution. -/
theorem layer_boundary_pairing [NeZero d] {Q : TriadicCube d} {u : ℕ} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    {H : TriadicCube d → Mat d}
    (hH : ∀ P ∈ descendantsAtDepth Q u, matTranspose (H P) = -H P ∧ centredError b σ H P ≤ 1)
    {F : Vec d → Vec d} {B ρ : ℝ} (hρ : (3 : ℝ) ^ (Q.scale - u) ≤ ρ)
    (hF : ∀ i, HasSize (fun x ↦ F x i) B (B * ((3 : ℝ) ^ (Q.scale - u))⁻¹))
    (hF₀ : ∀ x, (∀ i, |x i - cubeCenter Q i| ≤ (3 : ℝ) ^ Q.scale / 2 - 3 / 4 * ρ) → F x = 0) :
    |volumeAverage (openCubeSet Q) (fun x ↦ vecDot (F x) (w.grad x))| ≤
      64 * d * (d + 1) * B * (Real.sqrt σ)⁻¹ * Real.sqrt (ρ / (3 : ℝ) ^ Q.scale) *
          Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) := by
  classical
  have hB : 0 ≤ B := (hF ⟨0, Nat.pos_of_neZero d⟩).nonneg
  have hρ₀ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  obtain ⟨he, he₀⟩ := gradEnergy_integrable hb w
  let L := {x : Vec d | ∃ i, (3 : ℝ) ^ Q.scale / 2 - 2 * ρ < |x i - cubeCenter Q i|}
  let β (P : TriadicCube d) : ℝ := if openCubeSet P ⊆ L then 1 else 0
  have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
      |volumeAverage (openCubeSet P) (fun x ↦ vecDot (F x) (w.grad x))| ≤
      (32 * d * B * (Real.sqrt σ)⁻¹) * (β P *
        Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w))) := by
    have hscale : P.scale = Q.scale - u := scale_eq_sub_of_mem_descendantsAtDepth hP
    by_cases hPL : openCubeSet P ⊆ L
    · have h := (layer_cell_pairing hP hb hσ w hw (hH P hP).1 (hH P hP).2
        (fun i ↦ by rw [hscale]; exact hF i)).1
      rwa [show β P = 1 from ite_eq_left hPL, one_mul]
    · obtain ⟨y, hy, hyL⟩ := Set.not_subset.1 hPL
      have hz : ∀ x ∈ openCubeSet P, vecDot (F x) (w.grad x) = 0 := by
        intro x hx
        have h₀ : F x = 0 := by
          refine hF₀ x fun i ↦ ?_
          have hyi : |y i - cubeCenter Q i| ≤ (3 : ℝ) ^ Q.scale / 2 - 2 * ρ :=
            not_lt.1 fun h ↦ hyL ⟨i, h⟩
          have h₁ := hx i
          have h₂ := hy i
          have hs : cubeScaleFactor P ≤ ρ := by
            change (3 : ℝ) ^ P.scale ≤ ρ
            rwa [hscale]
          rw [abs_le] at hyi ⊢
          constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hyi.1, hyi.2, hs, hρ₀]
        rw [h₀]; simp [vecDot]
      rw [volumeAverage, setIntegral_congr_fun (measurableSet_openCubeSet P) hz]
      simp [show β P = 0 from ite_eq_right hPL]
  have hlayer := abs_average_le_of_layer (integrable_vecDot_of_hasSize hF w.gradMemL2) he he₀
    (by positivity) hcell
  have hLm : MeasurableSet L := by
    simp only [L, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦ (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hQfin : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [openCubeSet_eq_cube]
    exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
  have hβ : descendantsAverage Q u (fun P ↦ β P ^ 2) ≤ 4 * d * (ρ / (3 : ℝ) ^ Q.scale) := by
    refine le_trans ?_ (average_boundary_layer_le Q hρ₀)
    rw [average_openCubeSet_eq_layer Q u ((integrable_const (1 : ℝ)).indicator hLm)]
    refine descendantsAverage_le_descendantsAverage Q u fun P hP ↦ ?_
    by_cases hPL : openCubeSet P ⊆ L
    · rw [show β P = 1 from ite_eq_left hPL, volumeAverage,
        setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) (measurableSet_openCubeSet P)
          fun x hx ↦ Set.indicator_of_mem (hPL hx) _]
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_openCubeSet_toReal,
        inv_mul_cancel₀ (cubeVolume_pos P).ne', one_pow]
    · rw [show β P = 0 from ite_eq_right hPL, volumeAverage]
      have h₀ : 0 ≤ ∫ x in openCubeSet P, L.indicator (fun _ ↦ (1 : ℝ)) x :=
        integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      rw [zero_pow two_ne_zero]
      exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) h₀
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : Real.sqrt (descendantsAverage Q u fun P ↦ β P ^ 2) ≤
      2 * (d + 1) * Real.sqrt (ρ / (3 : ℝ) ^ Q.scale) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, hβ.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hd₀]) (by positivity)
  refine hlayer.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
    (Real.sqrt_nonneg _)) (by positivity)).trans_eq ?_)
  ring

/-- **Steps A3 and A4 for one shell.** A field with a Hodge pair at a scale between the cells
and the cube has a small pairing with the gradient of a solution. -/
theorem hodge_shell_pairing (d : ℕ) [NeZero d] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Q : TriadicCube d) (u : ℕ) (b : CoeffField d), IsUniformlyElliptic (openCubeSet Q) b →
    ∀ σ : ℝ, 0 < σ → ∀ w : H1Function (openCubeSet Q),
    IsDivFormWeakSolutionOn b (openCubeSet Q) w 0 →
    ∀ (H : TriadicCube d → Mat d) (h : ℝ), 0 ≤ h →
    (∀ P ∈ descendantsAtDepth Q u, matTranspose (H P) = -H P ∧ (∀ i j, |H P i j| ≤ h * σ) ∧
      centredError b σ H P ≤ 1) →
    ∀ (f : Vec d → Vec d) (B ρ : ℝ), HasHodgePair f B ρ → (3 : ℝ) ^ (Q.scale - u) ≤ ρ →
    |volumeAverage (openCubeSet Q) (fun x ↦ vecDot (f x) (w.grad x))| ≤
      C * B * (Real.sqrt σ)⁻¹ * (Real.sqrt (ρ / (3 : ℝ) ^ Q.scale) +
        Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) + h) *
          Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) := by
  obtain ⟨C, hC, hcut⟩ := exists_cube_cutoff d
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
  refine ⟨64 * d * (d + 1) * (5 * (d + 1) * C), ?_, ?_⟩
  · have h₁ : (1 : ℝ) ≤ 5 * (d + 1) * C := by nlinarith only [hd₀, hC]
    have h₂ : (1 : ℝ) ≤ 64 * d * (d + 1) := by nlinarith only [hd₁]
    exact one_le_mul_of_one_le_of_one_le h₂ h₁
  intro Q u b hb σ hσ w hw H h hh hH f B ρ hf hρ
  obtain ⟨φ, S, hφ, hS, hskew, hfe, hφs, hSs, hφ', hS'⟩ := hf
  have hρ₀ : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hB : 0 ≤ B := (hφ' ⟨0, Nat.pos_of_neZero d⟩).nonneg
  obtain ⟨θ, hθ, hθc, hθU, hθs, hθ', hθ₁⟩ := hcut (cubeCenter Q) ((3 : ℝ) ^ Q.scale / 2) ρ hρ₀
    (by positivity)
  have hU := isOpenBoundedConvexDomain_openCubeSet Q
  have hθQ : tsupport θ ⊆ openCubeSet Q := by
    refine hθU.trans fun x hx i ↦ ?_
    have h := abs_lt.1 (hx i)
    have hs : cubeScaleFactor Q = (3 : ℝ) ^ Q.scale := rfl
    have hc : cubeCenter Q i = Q.index i * (3 : ℝ) ^ Q.scale := rfl
    rw [hs]; rw [hc] at h
    constructor <;> linarith only [h.1, h.2]
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hprod {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (x : Vec d) (a : Fin d) :
      fderiv ℝ (fun y ↦ θ y * g y) x (basisVec a) =
        θ x * fderiv ℝ g x (basisVec a) + g x * fderiv ℝ θ x (basisVec a) := by
    rw [fderiv_fun_mul (hθd x) (hg.differentiable (by norm_num) x)]
    simp
  set K := 5 * (d + 1) * C with hK
  have hKB : 0 ≤ K * B := by positivity
  have hCr : 0 ≤ C * B / ρ := by positivity
  have hlip {L : ℝ} (hL : L ≤ K * B / ρ) : L ≤ K * B * ((3 : ℝ) ^ (Q.scale - u))⁻¹ :=
    hL.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hρ) hKB)
  have hproduct {g : Vec d → ℝ} (hg : HasSize g (B * ρ) B) (a : Fin d) :
      HasSize (fun x ↦ g x * fderiv ℝ θ x (basisVec a)) (C * B) (2 * (C * B / ρ)) := by
    refine (hg.mul (hθ' a)).mono (le_of_eq ?_) (le_of_eq ?_)
    · field_simp
    · field_simp
      ring
  have hCB : 0 ≤ C * B := by positivity
  have hBC : B ≤ C * B := le_mul_of_one_le_left hB hC
  have hBr : B / ρ ≤ C * B / ρ := div_le_div_of_nonneg_right hBC hρ₀.le
  let G (x : Vec d) (i : Fin d) := fderiv ℝ (fun y ↦ θ y * φ y) x (basisVec i)
  let F (x : Vec d) (i : Fin d) := (1 - θ x) * f x i - φ x * fderiv ℝ θ x (basisVec i) -
    ∑ a, S a i x * fderiv ℝ θ x (basisVec a)
  let T (x : Vec d) (i : Fin d) := ∑ a, fderiv ℝ (fun y ↦ θ y * S a i y) x (basisVec a)
  have hθφ {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (hgs : HasSize g (B * ρ) B)
      (a : Fin d) (hg' : HasSize (fun x ↦ fderiv ℝ g x (basisVec a)) B (B / ρ)) :
      HasSize (fun x ↦ fderiv ℝ (fun y ↦ θ y * g y) x (basisVec a)) (2 * (C * B))
        (4 * (C * B / ρ)) := by
    simp only [hprod hg]
    refine ((hθs.mul hg').add (hproduct hgs a)).mono (by linarith only [hBC]) ?_
    have hh : C / ρ * B = C * B / ρ := by ring
    rw [hh]; linarith only [hBr]
  have hG (i : Fin d) : HasSize (fun x ↦ G x i) (K * B) (K * B * ((3 : ℝ) ^ (Q.scale - u))⁻¹) := by
    refine (hθφ hφ hφs i (hφ' i)).mono ?_ (hlip ?_)
    · rw [hK]; nlinarith only [mul_nonneg hd₀ hCB, hCB]
    · rw [hK, show 5 * (d + 1) * C * B / ρ = 5 * (d + 1) * (C * B / ρ) by ring]
      nlinarith only [mul_nonneg hd₀ hCr, hCr]
  have hfs (i : Fin d) : HasSize (fun x ↦ f x i) ((d + 1) * B) ((d + 1) * (B / ρ)) := by
    have h := (hφ' i).add (HasSize.sum Finset.univ fun a _ ↦ hS' a i a)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [hfe]
    exact h.mono (le_of_eq (by ring)) (le_of_eq (by ring))
  have hF (i : Fin d) : HasSize (fun x ↦ F x i) (K * B) (K * B * ((3 : ℝ) ^ (Q.scale - u))⁻¹) := by
    have h₁ := (((HasSize.const (1 : ℝ)).sub hθs).mul (hfs i)).sub (hproduct hφs i)
    have h₂ := h₁.sub (HasSize.sum Finset.univ fun a _ ↦ hproduct (hSs a i) a)
    rw [Finset.card_univ, Fintype.card_fin, abs_one] at h₂
    refine h₂.mono ?_ (hlip ?_)
    · rw [hK]
      nlinarith only [mul_nonneg hd₀ hCB, hCB, hBC, mul_le_mul_of_nonneg_left hBC hd₀]
    · rw [hK, show 5 * (d + 1) * C * B / ρ = 5 * (d + 1) * (C * B / ρ) by ring,
        show (0 + C / ρ) * ((d + 1) * B) = (d + 1) * (C * B / ρ) by ring]
      nlinarith only [hBr, mul_le_mul_of_nonneg_left hBr hd₀]
  have hF₀ (x : Vec d) (hx : ∀ i, |x i - cubeCenter Q i| ≤ (3 : ℝ) ^ Q.scale / 2 - 3 / 4 * ρ) :
      F x = 0 := by
    obtain ⟨h₁, h₂⟩ := hθ₁ x hx
    funext i
    simp [F, h₁, h₂]
  have hTs (a i : Fin d) := hθφ (hS a i) (hSs a i) a (hS' a i a)
  have hsplit (x : Vec d) : vecDot (f x) (w.grad x) =
      vecDot (F x) (w.grad x) + vecDot (G x) (w.grad x) + vecDot (T x) (w.grad x) := by
    simp only [vecDot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← add_mul]
    congr 1
    simp only [F, G, T, hprod hφ, hprod (hS _ _), Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hfe x i]
    ring
  have hTsize (i : Fin d) : HasSize (fun x ↦ T x i) (d * (2 * (C * B))) (d * (4 * (C * B / ρ))) := by
    have h := HasSize.sum Finset.univ fun a _ ↦ hTs a i
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hFi := integrable_vecDot_of_hasSize hF w.gradMemL2
  have hGi := integrable_vecDot_of_hasSize hG w.gradMemL2
  have hTi := integrable_vecDot_of_hasSize hTsize w.gradMemL2
  have hQfin : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [openCubeSet_eq_cube]
    exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
  have hT₀ : ∫ x in openCubeSet Q, vecDot (T x) (w.grad x) = 0 := by
    rw [← integral_cutoff_skew_divergence_eq_zero hU hθ hθc hθQ hS hskew w]
    have hi (a i : Fin d) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ θ y * S a i y) x (basisVec a) *
        w.grad x i) (volume.restrict (openCubeSet Q)) :=
      MemLp.integrable_mul (p := 2) (q := 2) (MemLp.of_bound (hTs a i).1.aestronglyMeasurable _
        (ae_of_all _ (hTs a i).2.1)) (w.gradMemL2 i)
    simp only [vecDot, T, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun a _ ↦ hi a i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun a _ ↦ hi a i
  have havg : volumeAverage (openCubeSet Q) (fun x ↦ vecDot (f x) (w.grad x)) =
      volumeAverage (openCubeSet Q) (fun x ↦ vecDot (F x) (w.grad x)) +
        volumeAverage (openCubeSet Q) (fun x ↦ vecDot (G x) (w.grad x)) := by
    simp only [hsplit]
    have hFG : IntegrableOn (fun x ↦ vecDot (F x) (w.grad x) + vecDot (G x) (w.grad x))
      (openCubeSet Q) := hFi.add hGi
    rw [volumeAverage, integral_add hFG hTi, hT₀, add_zero, integral_add hFi hGi, mul_add]
    rfl
  obtain ⟨Ψ, hΨ⟩ := exists_zeroTrace_cutoff_mul hU hθ hθc hθQ hφ
  have h₁ := layer_boundary_pairing hb hσ w hw (fun P hP ↦ ⟨(hH P hP).1, (hH P hP).2.2⟩) hρ hF hF₀
  have h₂ := layer_gradient_pairing hb hσ w hw hh hH hG Ψ hΨ
  rw [havg]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ : 0 ≤ 32 * d * (d + 1) * (K * B) * (Real.sqrt σ)⁻¹ *
      (Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) + h) *
        Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) := by positivity
  linarith only [h₃]

end QuenchedIntermittency
