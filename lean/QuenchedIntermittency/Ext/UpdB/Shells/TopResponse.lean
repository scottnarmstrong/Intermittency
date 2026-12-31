module

public import QuenchedIntermittency.Ext.UpdB.Shells.ShellPairing
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.LocalStability.Far.Equations
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.ConstantSkew

/-! # The response of a cube from the errors of its cells

The estimate which replaces the difference inequality (e.bsA.cmp) of
`sections/13-bshells.tex` (lines 45–88). The flux defect of a solution for the full field is split
over the cells, where the field is centred, and over the shells, which have Hodge pairs. This bounds
the response of the cube without a comparison of the solutions at different cutoffs.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A matrix field on a cube, centred by the matrices `H` on the cells of one layer: it varies by
`B` on each cell, and it is a sum of fields with Hodge pairs and of a field of size `A`. -/
structure LayerDecomposition (Q : TriadicCube d) (u : ℕ) (H : TriadicCube d → Mat d)
    (K : Vec d → Mat d) (s : Finset ℤ) (ρ : ℤ → ℝ) (B A : ℝ) : Prop where
  cont : ∀ a c, Continuous fun x ↦ K x a c
  skew : ∀ P ∈ descendantsAtDepth Q u, matTranspose (H P) = -H P
  osc : ∀ P ∈ descendantsAtDepth Q u, ∀ a c, ∀ x ∈ openCubeSet P, |K x a c - H P a c| ≤ B
  lip : ∀ P ∈ descendantsAtDepth Q u, ∀ a c, ∀ x ∈ openCubeSet P, ∀ y ∈ openCubeSet P,
    |K x a c - K y a c| ≤ B * ((3 : ℝ) ^ P.scale)⁻¹ * ‖x - y‖
  split : ∃ (T : ℤ → Vec d → Mat d) (R : Vec d → Mat d),
    (∀ x a c, K x a c = ∑ i ∈ s, T i x a c + R x a c) ∧
    (∀ i ∈ s, ∀ c, HasHodgePair (fun x a ↦ T i x a c) B (ρ i)) ∧
    (∀ a c, Continuous fun x ↦ R x a c) ∧
    ∀ P ∈ descendantsAtDepth Q u, ∀ a c, ∀ x ∈ openCubeSet P, |R x a c| ≤ A ∧
      ∀ y ∈ openCubeSet P, |R x a c - R y a c| ≤ A * ((3 : ℝ) ^ P.scale)⁻¹ * ‖x - y‖

theorem HasHodgePair.neg {f : Vec d → Vec d} {B ρ : ℝ} (hf : HasHodgePair f B ρ) :
    HasHodgePair (fun x ↦ -f x) B ρ := by
  obtain ⟨φ, S, hφ, hS, hskew, hfe, hφs, hSs, hφ', hS'⟩ := hf
  refine ⟨fun x ↦ -φ x, fun a b x ↦ -S a b x, hφ.neg, fun a b ↦ (hS a b).neg,
    fun a b x ↦ congrArg Neg.neg (hskew a b x), fun x b ↦ ?_, hφs.neg, fun a b ↦ (hSs a b).neg,
    fun a ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [Pi.neg_apply, fderiv_fun_neg, _root_.neg_apply, Finset.sum_neg_distrib, hfe]
    ring
  · simpa only [fderiv_fun_neg, _root_.neg_apply] using (hφ' a).neg
  · simpa only [fderiv_fun_neg, _root_.neg_apply] using (hS' a b c).neg

theorem LayerDecomposition.neg {Q : TriadicCube d} {u : ℕ} {H : TriadicCube d → Mat d}
    {K : Vec d → Mat d} {s : Finset ℤ} {ρ : ℤ → ℝ} {B A : ℝ}
    (h : LayerDecomposition Q u H K s ρ B A) :
    LayerDecomposition Q u (fun P ↦ -H P) (fun x ↦ -K x) s ρ B A := by
  obtain ⟨T, R, hK, hT, hRc, hR⟩ := h.split
  have hab (x y : ℝ) : |-x - -y| = |x - y| := by rw [neg_sub_neg, abs_sub_comm]
  refine ⟨fun a c ↦ (h.cont a c).neg, fun P hP ↦ ?_, fun P hP a c x hx ↦ ?_,
    fun P hP a c x hx y hy ↦ ?_, fun i x ↦ -T i x, fun x ↦ -R x, fun x a c ↦ ?_, fun i hi c ↦
      (hT i hi c).neg, fun a c ↦ (hRc a c).neg, fun P hP a c x hx ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · have := h.skew P hP
    change (-H P).transpose = - -H P
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg this
  · exact (hab _ _).trans_le (h.osc P hP a c x hx)
  · exact (hab _ _).trans_le (h.lip P hP a c x hx y hy)
  · simp only [Matrix.neg_apply, hK, Finset.sum_neg_distrib]
    ring
  · exact (abs_neg _).trans_le (hR P hP a c x hx).1
  · exact (hab _ _).trans_le ((hR P hP a c x hx).2 y hy)

/-- A continuous field has an integrable product with a square integrable field on a cube. -/
theorem integrable_vecDot_of_continuous {Q : TriadicCube d} {F g : Vec d → Vec d}
    (hF : Continuous F) (hg : ∀ i, MemLp (fun x ↦ g x i) 2 (volume.restrict (openCubeSet Q))) :
    IntegrableOn (fun x ↦ vecDot (F x) (g x)) (openCubeSet Q) := by
  have hdom := compare_cube_domain (latticePt Q.scale Q.index) Q.scale
  have hQ : openCubeSet Q = cube (latticePt Q.scale Q.index) Q.scale := openCubeSet_eq_cube Q
  have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [hQ]
    exact isFiniteMeasure_restrict.2 hdom.2.2.1
  have hcomp : IsCompact (closure (openCubeSet Q)) := by
    rw [hQ]
    exact hdom.1.isBoundedDomain.isBounded.isCompact_closure
  have h : Integrable (fun x ↦ ∑ i, F x i * g x i) (volume.restrict (openCubeSet Q)) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hc : Continuous fun x ↦ F x i := (continuous_apply i).comp hF
    obtain ⟨A, hA⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.integrable_mul (p := 2) (q := 2) (MemLp.of_bound hc.aestronglyMeasurable A ?_) (hg i)
    exact (ae_restrict_mem (isOpen_openCubeSet Q).measurableSet).mono fun x hx ↦
      hA x (subset_closure hx)
  exact h

/-- A matrix applied to a vector with entries in `[-1, 1]`. -/
private theorem abs_matVecMul_le {N : Mat d} {p : Vec d} (hp : ∀ c, |p c| ≤ 1) {A : ℝ}
    (a : Fin d) (hN : ∀ c, |N a c| ≤ A) : |matVecMul N p a| ≤ d * A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ A)
    fun c _ ↦ ?_).trans_eq ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hp c)).trans (hN c)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem continuous_matVecMul_const {K : Vec d → Mat d}
    (hK : ∀ a c, Continuous fun x ↦ K x a c) (p : Vec d) : Continuous fun x ↦ matVecMul (K x) p :=
  continuous_pi fun a ↦ continuous_finsetSum _ fun c _ ↦ (hK a c).mul continuous_const

/-- The centred part of the flux defect and the oscillation of the band on the cells. -/
private theorem centred_flux_defect_le [NeZero d] {Q : TriadicCube d} {u : ℕ} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    {H : TriadicCube d → Mat d} {K : Vec d → Mat d} {s : Finset ℤ} {ρ : ℤ → ℝ} {B A : ℝ}
    (hB : 0 ≤ B) (hK : LayerDecomposition Q u H K s ρ B A)
    (hE : ∀ P ∈ descendantsAtDepth Q u, centredError b σ H P ≤ 1)
    {p : Vec d} (hp : ∀ c, |p c| ≤ 1) :
    |volumeAverage (openCubeSet Q) (fun x ↦ vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)) -
      vecDot (matVecMul (K x) p) (w.grad x))| ≤
      32 * (d * (d + 1)) * Real.sqrt σ *
        (Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) + B / σ) *
          Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) := by
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hflux := compare_memVectorL2_flux hb w.grad_memVectorL2
  obtain ⟨he, he₀⟩ := gradEnergy_integrable hb w
  have hKc := continuous_matVecMul_const hK.cont p
  have hi₁ : IntegrableOn (fun x ↦ vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)))
      (openCubeSet Q) := integrable_vecDot_of_continuous continuous_const fun i ↦
    ((w.gradMemL2 i).const_mul σ).sub (hflux.eval i)
  have hi₂ : IntegrableOn (fun x ↦ vecDot (matVecMul (K x) p) (w.grad x)) (openCubeSet Q) :=
    integrable_vecDot_of_continuous hKc w.gradMemL2
  have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
      |volumeAverage (openCubeSet P) (fun x ↦
        vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)) -
          vecDot (matVecMul (K x) p) (w.grad x))| ≤
      (32 * (d * (d + 1)) * Real.sqrt σ) * ((centredError b σ H P + B / σ) *
        Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w))) := by
    have hskew := hK.skew P hP
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
    let F (x : Vec d) : Vec d := matVecMul (H P - K x) p
    have hFc : Continuous F := continuous_matVecMul_const
      (fun a c ↦ continuous_const.sub (hK.cont a c)) p
    have h₁ := (layer_cell_pairing_local hP hb hσ w hw hskew (hE P hP) (F := fun _ ↦ p) zero_le_one
      continuous_const (fun _ _ i ↦ hp i) (fun x _ y _ i ↦ by
        rw [sub_self, abs_zero]; positivity)).2
    have h₂ := (layer_cell_pairing_local hP hb hσ w hw hskew (hE P hP) (F := F) (B := d * B)
      (by positivity) hFc (fun x hx a ↦ abs_matVecMul_le hp a fun c ↦ by
        rw [Matrix.sub_apply, abs_sub_comm]; exact hK.osc P hP a c x hx) (fun x hx y hy a ↦ by
        have hh : F x a - F y a = matVecMul (K y - K x) p a := by
          simp only [F, matVecMul, Matrix.sub_apply, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hh, mul_assoc (d : ℝ), mul_assoc (d : ℝ)]
        refine abs_matVecMul_le hp a fun c ↦ ?_
        rw [Matrix.sub_apply, abs_sub_comm]
        exact hK.lip P hP a c x hx y hy)).1
    have hpt (x : Vec d) : vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)) -
          vecDot (matVecMul (K x) p) (w.grad x) =
        -vecDot p (matVecMul (b x - H P) (w.grad x) - σ • w.grad x) + vecDot (F x) (w.grad x) := by
      have hsk : vecDot (matVecMul (H P) p) (w.grad x) =
          -vecDot p (matVecMul (H P) (w.grad x)) := by
        simp only [vecDot, matVecMul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show H P j i = -H P i j from congrFun (congrFun hskew i) j]
        ring
      have hF : vecDot (F x) (w.grad x) = vecDot (matVecMul (H P) p) (w.grad x) -
          vecDot (matVecMul (K x) p) (w.grad x) := by
        simp only [F, sub_matVecMul, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hF, hsk, sub_matVecMul]
      simp only [vecDot, Pi.sub_apply, Pi.smul_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have hj₂ : IntegrableOn (fun x ↦ vecDot (F x) (w.grad x)) (openCubeSet P) :=
      (integrable_vecDot_of_continuous hFc w.gradMemL2).mono_set hsub
    have hj₁ : IntegrableOn (fun x ↦ -vecDot p (matVecMul (b x - H P) (w.grad x) - σ • w.grad x))
        (openCubeSet P) := by
      refine (((hi₁.sub hi₂).mono_set hsub).sub hj₂).congr (ae_of_all _ fun x ↦ ?_)
      have h := hpt x
      simp only [Pi.sub_apply]
      linarith only [h]
    have ha : volumeAverage (openCubeSet P) (fun x ↦
        vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)) -
          vecDot (matVecMul (K x) p) (w.grad x)) =
        -volumeAverage (openCubeSet P)
          (fun x ↦ vecDot p (matVecMul (b x - H P) (w.grad x) - σ • w.grad x)) +
        volumeAverage (openCubeSet P) (fun x ↦ vecDot (F x) (w.grad x)) := by
      simp only [hpt]
      rw [volumeAverage, integral_add hj₁ hj₂, integral_neg, mul_add, mul_neg]
      rfl
    rw [ha]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add h₁ h₂).trans ?_
    set N := Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w))
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hσs : B * (Real.sqrt σ)⁻¹ = Real.sqrt σ * (B / σ) := by
      have h := Real.mul_self_sqrt hσ.le
      field_simp
      rw [sq, h]
    have hE₀ := centredError_nonneg b σ H P
    have hx : 0 ≤ Real.sqrt σ * (centredError b σ H P * N) := by positivity
    have hy : 0 ≤ Real.sqrt σ * (B / σ * N) := by positivity
    calc
      _ = 8 * d * (Real.sqrt σ * (centredError b σ H P * N)) +
          32 * d * d * (B * (Real.sqrt σ)⁻¹) * N := by ring
      _ = 8 * d * (Real.sqrt σ * (centredError b σ H P * N)) +
          32 * d * d * (Real.sqrt σ * (B / σ * N)) := by rw [hσs]; ring
      _ ≤ 32 * (d * (d + 1)) * (Real.sqrt σ * (centredError b σ H P * N)) +
          32 * (d * (d + 1)) * (Real.sqrt σ * (B / σ * N)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hx) (mul_le_mul_of_nonneg_right ?_ hy)
        · nlinarith only [mul_nonneg hd₀ hd₀, hd₀]
        · nlinarith only [hd₀]
      _ = _ := by ring
  have hlayer := abs_average_le_of_layer (hi₁.sub hi₂) he he₀ (by positivity) hcell
  refine hlayer.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.sqrt_nonneg _)
  exact sqrt_layer_centredError_add_le Q u b σ H (div_nonneg hB hσ.le)

/-- The flux defect of a solution on a cube, from the errors of the cells of one layer. -/
theorem flux_defect_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Q : TriadicCube d) (u : ℕ) (b : CoeffField d), IsUniformlyElliptic (openCubeSet Q) b →
    ∀ σ : ℝ, 0 < σ → ∀ w : H1Function (openCubeSet Q),
    IsDivFormWeakSolutionOn b (openCubeSet Q) w 0 →
    ∀ (H : TriadicCube d → Mat d) (K : Vec d → Mat d) (s : Finset ℤ) (ρ : ℤ → ℝ) (B A h : ℝ),
    0 ≤ B → 0 ≤ A → 0 ≤ h → LayerDecomposition Q u H K s ρ B A →
    (∀ i ∈ s, (3 : ℝ) ^ (Q.scale - u) ≤ ρ i) →
    (∀ P ∈ descendantsAtDepth Q u, (∀ i j, |H P i j| ≤ h * σ) ∧ centredError b σ H P ≤ 1) →
    ∀ p : Vec d, (∀ c, |p c| ≤ 1) →
    |volumeAverage (openCubeSet Q) (fun x ↦ vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)))| ≤
      C * Real.sqrt σ *
        ((1 + s.card * (B / σ)) *
          Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) +
        B / σ * (1 + ∑ i ∈ s, Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) + s.card * h) + A / σ) *
          Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) := by
  obtain ⟨C₀, hC₀, hpair⟩ := hodge_shell_pairing d
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hC₀' := zero_le_one.trans hC₀
  let D : ℝ := 32 * (d * (d + 1))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨1 + D + d * C₀, by nlinarith only [hD, mul_nonneg hd₀ hC₀'], ?_⟩
  intro Q u b hb σ hσ w hw H K s ρ B A h hB hA hh hK hρ hH p hp
  obtain ⟨T, R, hKe, hT, hRc, hR⟩ := hK.split
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  obtain ⟨he, he₀⟩ := gradEnergy_integrable hb w
  have hflux := compare_memVectorL2_flux hb w.grad_memVectorL2
  set N := Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w)) with hN'
  set E₀ := Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hE₀ : 0 ≤ E₀ := Real.sqrt_nonneg _
  have hdiv (X : ℝ) : X * (Real.sqrt σ)⁻¹ = Real.sqrt σ * (X / σ) := by
    have h := Real.mul_self_sqrt hσ.le
    field_simp
    rw [sq, h]
  have h₁ := centred_flux_defect_le hb hσ w hw hB hK (fun P hP ↦ (hH P hP).2) hp
  -- the rest of the band
  have hRp := continuous_matVecMul_const hRc p
  have h₂ : |volumeAverage (openCubeSet Q) (fun x ↦ vecDot (matVecMul (R x) p) (w.grad x))| ≤
      D * Real.sqrt σ * (A / σ) * N := by
    have hcell (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
        |volumeAverage (openCubeSet P) (fun x ↦ vecDot (matVecMul (R x) p) (w.grad x))| ≤
        (D * Real.sqrt σ * (A / σ)) * (1 *
          Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w))) := by
      have h := (layer_cell_pairing_local hP hb hσ w hw (hK.skew P hP) (hH P hP).2
        (F := fun x ↦ matVecMul (R x) p) (B := d * A) (by positivity) hRp
        (fun x hx a ↦ abs_matVecMul_le hp a fun c ↦ (hR P hP a c x hx).1) (fun x hx y hy a ↦ by
          have hh : matVecMul (R x) p a - matVecMul (R y) p a = matVecMul (R x - R y) p a := by
            rw [sub_matVecMul]; rfl
          rw [hh, mul_assoc (d : ℝ), mul_assoc (d : ℝ)]
          exact abs_matVecMul_le hp a fun c ↦ (hR P hP a c x hx).2 y hy)).1
      refine h.trans ?_
      rw [show 32 * (d : ℝ) * (d * A) * (Real.sqrt σ)⁻¹ = 32 * (d * d) * (A * (Real.sqrt σ)⁻¹) by
        ring, hdiv, one_mul, mul_assoc D]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (Real.sqrt_nonneg _)
      dsimp only [D]
      nlinarith only [hd₀]
    have h := abs_average_le_of_layer (integrable_vecDot_of_continuous hRp w.gradMemL2) he he₀
      (by positivity) hcell
    simpa only [one_pow, descendantsAverage_const, Real.sqrt_one, one_mul] using h
  -- the shells
  have hT₁ (i : ℤ) (hi : i ∈ s) (c : Fin d) := hpair Q u b hb σ hσ w hw H h hh
    (fun P hP ↦ ⟨hK.skew P hP, (hH P hP).1, (hH P hP).2⟩) _ B (ρ i) (hT i hi c) (hρ i hi)
  have hTc (i : ℤ) (hi : i ∈ s) (c : Fin d) : Continuous fun x ↦ fun a ↦ T i x a c := by
    obtain ⟨φ, S, -, -, -, hfe, -, -, hφ', hS'⟩ := hT i hi c
    refine continuous_pi fun a ↦ ?_
    simp only [hfe]
    exact (hφ' a).1.add (continuous_finsetSum _ fun e _ ↦ (hS' e a e).1)
  let g (i : ℤ) (c : Fin d) (x : Vec d) := vecDot (fun a ↦ T i x a c) (w.grad x)
  have hgi (i : ℤ) (hi : i ∈ s) (c : Fin d) : IntegrableOn (g i c) (openCubeSet Q) :=
    integrable_vecDot_of_continuous (hTc i hi c) w.gradMemL2
  have hpt (x : Vec d) : vecDot (matVecMul (K x) p) (w.grad x) =
      ∑ i ∈ s, ∑ c, p c * g i c x + vecDot (matVecMul (R x) p) (w.grad x) := by
    have hh (M : Mat d) : vecDot (matVecMul M p) (w.grad x) =
        ∑ c, p c * ∑ a, M a c * w.grad x a := by
      simp only [vecDot, matVecMul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hh, hh, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    simp only [g, vecDot, hKe, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hsumi : IntegrableOn (fun x ↦ ∑ i ∈ s, ∑ c, p c * g i c x) (openCubeSet Q) :=
    integrable_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun c _ ↦ (hgi i hi c).const_mul _
  have hRi := integrable_vecDot_of_continuous (Q := Q) hRp w.gradMemL2
  have hKi := integrable_vecDot_of_continuous (Q := Q) (continuous_matVecMul_const hK.cont p)
    w.gradMemL2
  have hpi : IntegrableOn (fun x ↦ vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)))
      (openCubeSet Q) := integrable_vecDot_of_continuous continuous_const fun i ↦
    ((w.gradMemL2 i).const_mul σ).sub (hflux.eval i)
  have hsum : volumeAverage (openCubeSet Q)
      (fun x ↦ vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x))) =
      volumeAverage (openCubeSet Q) (fun x ↦
        vecDot p (σ • w.grad x - matVecMul (b x) (w.grad x)) -
          vecDot (matVecMul (K x) p) (w.grad x)) +
      (∑ i ∈ s, ∑ c, p c * volumeAverage (openCubeSet Q) (g i c) +
        volumeAverage (openCubeSet Q) (fun x ↦ vecDot (matVecMul (R x) p) (w.grad x))) := by
    have hK' : ∫ x in openCubeSet Q, vecDot (matVecMul (K x) p) (w.grad x) =
        ∑ i ∈ s, ∑ c, p c * (∫ x in openCubeSet Q, g i c x) +
          ∫ x in openCubeSet Q, vecDot (matVecMul (R x) p) (w.grad x) := by
      simp only [hpt]
      rw [integral_add hsumi hRi, integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun c _ ↦
        (hgi i hi c).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum _ fun c _ ↦ (hgi i hi c).const_mul _]
      exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
    simp only [volumeAverage]
    rw [integral_sub hpi hKi, hK']
    simp only [mul_sub, mul_add, Finset.mul_sum]
    have hc : ∀ i ∈ s, ∑ c, (volume (openCubeSet Q)).toReal⁻¹ *
        (p c * ∫ x in openCubeSet Q, g i c x) =
        ∑ c, p c * ((volume (openCubeSet Q)).toReal⁻¹ * ∫ x in openCubeSet Q, g i c x) :=
      fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [Finset.sum_congr rfl hc]
    ring
  have h₃ : |∑ i ∈ s, ∑ c, p c * volumeAverage (openCubeSet Q) (g i c)| ≤
      d * C₀ * Real.sqrt σ * (B / σ) *
        (∑ i ∈ s, Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) + s.card * E₀ + s.card * h) * N := by
    have hterm (i : ℤ) (hi : i ∈ s) : |∑ c, p c * volumeAverage (openCubeSet Q) (g i c)| ≤
        d * C₀ * Real.sqrt σ * (B / σ) * N *
          (Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) + E₀ + h) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦ ?_).trans_eq
        (b := ∑ _c : Fin d, C₀ * B * (Real.sqrt σ)⁻¹ *
          (Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) + E₀ + h) * N) ?_)
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hp c)).trans (hT₁ i hi c)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc C₀, hdiv]
        ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₃ h₂))).trans ?_)
  set S := ∑ i ∈ s, Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hBσ : 0 ≤ B / σ := div_nonneg hB hσ.le
  have hAσ : 0 ≤ A / σ := div_nonneg hA hσ.le
  have hn : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  let X := (1 + s.card * (B / σ)) * E₀ + B / σ * (1 + S + s.card * h) + A / σ
  have hX₁ : E₀ + B / σ + A / σ ≤ X := by
    have : 0 ≤ s.card * (B / σ) * E₀ + B / σ * (S + s.card * h) := by positivity
    dsimp only [X]; linarith only [this]
  have hX₂ : B / σ * (S + s.card * E₀ + s.card * h) ≤ X := by
    have : 0 ≤ E₀ + B / σ + A / σ := by positivity
    dsimp only [X]; linarith only [this]
  have hX : 0 ≤ X := le_trans (by positivity) hX₁
  calc
    _ = Real.sqrt σ * N * (D * (E₀ + B / σ + A / σ) +
        d * C₀ * (B / σ * (S + s.card * E₀ + s.card * h))) := by dsimp only [D]; ring
    _ ≤ Real.sqrt σ * N * (D * X + d * C₀ * X) := by gcongr
    _ ≤ Real.sqrt σ * N * ((1 + D + d * C₀) * X) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hX]
    _ = _ := by dsimp only [X]; ring

/-- One of the two responses in the error of a cube is bounded by the flux defects. -/
private theorem responseJ_le_of_flux_defect {Q : TriadicCube d} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ X : ℝ} (hσ : 0 < σ) {e : Vec d}
    (hX : ∀ w : H1Function (openCubeSet Q), IsDivFormWeakSolutionOn b (openCubeSet Q) w 0 →
      |volumeAverage (openCubeSet Q)
        (fun x ↦ vecDot e (σ • w.grad x - matVecMul (b x) (w.grad x)))| ≤
        Real.sqrt σ * X * Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w))) :
    ResponseJ (openCubeSet Q) ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) b ≤ X ^ 2 := by
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  refine Real.sSup_le ?_ (sq_nonneg X)
  rintro m ⟨v, rfl⟩
  let w := v.toH1
  have hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0 := fun φ ↦ by
    rw [v.isHarmonic.2 φ]
    simp [vecDot]
  have h := hX w hw
  obtain ⟨he, he₀⟩ := gradEnergy_integrable hb w
  have hflux := compare_memVectorL2_flux hb w.grad_memVectorL2
  have hpi : IntegrableOn (fun x ↦ vecDot e (σ • w.grad x - matVecMul (b x) (w.grad x)))
      (openCubeSet Q) := integrable_vecDot_of_continuous continuous_const fun i ↦
    ((w.gradMemL2 i).const_mul σ).sub (hflux.eval i)
  have hpt (x : Vec d) : scalarResponseIntegrand (openCubeSet Q) b ((Real.sqrt σ)⁻¹ • e)
      (Real.sqrt σ • e) v x = -(1 / 2) * gradEnergy b w x +
        (Real.sqrt σ)⁻¹ * vecDot e (σ • w.grad x - matVecMul (b x) (w.grad x)) := by
    have hσs : (Real.sqrt σ)⁻¹ * σ = Real.sqrt σ := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    have h₁ : vecDot e (σ • w.grad x - matVecMul (b x) (w.grad x)) =
        σ * vecDot e (w.grad x) - vecDot e (matVecMul (b x) (w.grad x)) := by
      simp only [vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [scalarResponseIntegrand, vecDot_matVecMul_symmPart, vecDot_smul_left, vecDot_smul_left, h₁,
      mul_sub, ← mul_assoc _ σ, hσs]
    change -(1 / 2 * gradEnergy b w x) - _ + _ = _
    ring
  have havg : volumeAverage (openCubeSet Q) (scalarResponseIntegrand (openCubeSet Q) b
      ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) v) =
      -(1 / 2) * volumeAverage (openCubeSet Q) (gradEnergy b w) +
        (Real.sqrt σ)⁻¹ * volumeAverage (openCubeSet Q)
          (fun x ↦ vecDot e (σ • w.grad x - matVecMul (b x) (w.grad x))) := by
    rw [show scalarResponseIntegrand (openCubeSet Q) b ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) v =
      _ from funext hpt]
    simp only [volumeAverage]
    rw [integral_add (he.const_mul _) (hpi.const_mul _), integral_const_mul, integral_const_mul]
    ring
  rw [havg]
  have hE : 0 ≤ volumeAverage (openCubeSet Q) (gradEnergy b w) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae he₀)
  set N := Real.sqrt (volumeAverage (openCubeSet Q) (gradEnergy b w))
  have hN : N ^ 2 = volumeAverage (openCubeSet Q) (gradEnergy b w) := Real.sq_sqrt hE
  have h₁ : (Real.sqrt σ)⁻¹ * volumeAverage (openCubeSet Q)
      (fun x ↦ vecDot e (σ • w.grad x - matVecMul (b x) (w.grad x))) ≤ X * N := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (inv_nonneg.2 hs.le)).trans_eq ?_
    rw [mul_assoc, inv_mul_cancel_left₀ hs.ne']
  rw [← hN]
  nlinarith only [h₁, sq_nonneg (N - X), sq_nonneg X]

/-- **The response of a cube from the errors of its cells.** The field `b` is centred on the
cells of one layer by the matrices `H`, and the band `K` which is centred there is decomposed
into shells with Hodge pairs and a remainder. -/
theorem coarseJ_le_of_layer (d : ℕ) [NeZero d] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Q : TriadicCube d) (u : ℕ) (b : CoeffField d), IsUniformlyElliptic (openCubeSet Q) b →
    ∀ σ : ℝ, 0 < σ →
    ∀ (H : TriadicCube d → Mat d) (K : Vec d → Mat d) (s : Finset ℤ) (ρ : ℤ → ℝ) (B A h : ℝ),
    0 ≤ B → 0 ≤ A → 0 ≤ h → LayerDecomposition Q u H K s ρ B A →
    (∀ i ∈ s, (3 : ℝ) ^ (Q.scale - u) ≤ ρ i) →
    (∀ P ∈ descendantsAtDepth Q u, (∀ i j, |H P i j| ≤ h * σ) ∧ centredError b σ H P ≤ 1) →
    Real.sqrt (coarseJ (openCubeSet Q) b σ) ≤
      C * ((1 + s.card * (B / σ)) *
          Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) +
        B / σ * (1 + ∑ i ∈ s, Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) + s.card * h) + A / σ) := by
  obtain ⟨C, hC, hdefect⟩ := flux_defect_le d
  refine ⟨C, hC, ?_⟩
  intro Q u b hb σ hσ H K s ρ B A h hB hA hh hK hρ hH
  have hC₀ := zero_le_one.trans hC
  have hBσ : 0 ≤ B / σ := div_nonneg hB hσ.le
  have hAσ : 0 ≤ A / σ := div_nonneg hA hσ.le
  set X := (1 + s.card * (B / σ)) *
      Real.sqrt (descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2) +
    B / σ * (1 + ∑ i ∈ s, Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) + s.card * h) + A / σ with hXe
  have hX : 0 ≤ X := by
    have : 0 ≤ ∑ i ∈ s, Real.sqrt (ρ i / (3 : ℝ) ^ Q.scale) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    dsimp only [X]
    positivity
  have hb' := compare_isUniformlyElliptic_adjoint hb
  have hadj (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
      centredError (adjointCoeffField b) σ (fun P ↦ -H P) P = centredError b σ H P := by
    have hs := hK.skew P hP
    have hbP := compare_isUniformlyElliptic_mono hb (openCubeSet_subset_of_mem_descendantsAtDepth hP)
    have hfin : IsFiniteMeasure (volume.restrict (openCubeSet P)) := by
      rw [openCubeSet_eq_cube]
      exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
    have hc : IsUniformlyElliptic (openCubeSet P) (centredField b (H P)) := by
      have h := hbP.add_constant_skew (H := -H P) (by
        change (-H P).transpose = -(-H P)
        rw [Matrix.transpose_neg, show (H P).transpose = -H P from hs])
      have he : centredField b (H P) = fun x ↦ b x + -H P := funext fun x ↦ sub_eq_add_neg _ _
      rwa [he]
    rw [openCubeSet_eq_cube, ← compare_rotCube_one] at hc
    have h := LocalStability.far_homogErrorS_transpose (one_mem _) hc
      (by norm_num : (0 : ℝ) < 1 / 32) hσ
    refine Eq.trans ?_ h
    refine congrArg (fun a ↦ homogErrorS (1 / 32) 1 _ _ a σ) (funext fun x ↦ ?_)
    change (b x).transpose - -H P = (b x - H P).transpose
    rw [Matrix.transpose_sub, show (H P).transpose = -H P from hs]
  have hJ : coarseJ (openCubeSet Q) b σ ≤ (C * X) ^ 2 := by
    refine Real.sSup_le ?_ (sq_nonneg _)
    rintro m ⟨e, he, rfl⟩
    have he' (c : Fin d) : |e c| ≤ 1 :=
      (PiLp.norm_apply_le (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d)) c).trans_eq he
    refine max_le (responseJ_le_of_flux_defect hb hσ fun w hw ↦ ?_)
      (responseJ_le_of_flux_defect hb' hσ fun w hw ↦ ?_)
    · refine (hdefect Q u b hb σ hσ w hw H K s ρ B A h hB hA hh hK hρ hH e he').trans_eq ?_
      rw [← hXe]
      ring
    · refine (hdefect Q u _ hb' σ hσ w hw _ _ s ρ B A h hB hA hh hK.neg hρ (fun P hP ↦
        ⟨fun i j ↦ (abs_neg _).trans_le ((hH P hP).1 i j), (hadj P hP).trans_le (hH P hP).2⟩)
          e he').trans_eq ?_
      have hav : descendantsAverage Q u
          (fun P ↦ centredError (adjointCoeffField b) σ (fun P ↦ -H P) P ^ 2) =
          descendantsAverage Q u fun P ↦ centredError b σ H P ^ 2 := by
        unfold descendantsAverage
        exact congrArg _ (Finset.sum_congr rfl fun P hP ↦ by rw [hadj P hP])
      rw [hav, ← hXe]
      ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hJ⟩

end QuenchedIntermittency
