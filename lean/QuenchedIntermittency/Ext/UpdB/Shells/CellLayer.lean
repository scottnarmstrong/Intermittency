module

public import QuenchedIntermittency.Ext.UpdB.Shells.CellPairing
public import QuenchedIntermittency.Ext.UpdB.Shells.Cutoffs
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.Perturb.ConstantSkew

/-! # Pairings summed over a layer of cells

The duality bounds of `CellPairing` on the cells of one layer, for a coefficient
field which is centred on each cell by a constant antisymmetric matrix, and the
volume of the boundary layer in Step A4.3 of `sections/13-bshells.tex` (line 72).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The energy density of a function for a coefficient field. -/
@[expose] def gradEnergy {U : Set (Vec d)} (b : CoeffField d) (w : H1Function U) (x : Vec d) : ℝ :=
  vecDot (w.grad x) (matVecMul (b x) (w.grad x))

/-- The coefficient field centred on a cell by a constant matrix. -/
@[expose] def centredField (b : CoeffField d) (H : Mat d) : CoeffField d := fun x ↦ b x - H

/-- The error of a cell for the centred field. -/
@[expose] noncomputable def centredError [NeZero d] (b : CoeffField d) (σ : ℝ)
    (H : TriadicCube d → Mat d) (P : TriadicCube d) : ℝ :=
  homogErrorS (1 / 32) 1 (latticePt P.scale P.index) P.scale (centredField b (H P)) σ

theorem centredError_nonneg [NeZero d] (b : CoeffField d) (σ : ℝ)
    (H : TriadicCube d → Mat d) (P : TriadicCube d) : 0 ≤ centredError b σ H P :=
  homogErrorS_nonneg (by norm_num) _ _ _ _ _

/-- The energy density of a uniformly elliptic field is integrable and nonnegative. -/
theorem gradEnergy_integrable {Q : TriadicCube d} {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) (w : H1Function (openCubeSet Q)) :
    IntegrableOn (gradEnergy b w) (openCubeSet Q) ∧
      ∀ᵐ x ∂volume.restrict (openCubeSet Q), 0 ≤ gradEnergy b w x := by
  have hflux := compare_memVectorL2_flux hb w.grad_memVectorL2
  have hi : Integrable (fun x ↦ ∑ i, w.grad x i * matVecMul (b x) (w.grad x) i)
      (volume.restrict (openCubeSet Q)) :=
    integrable_finsetSum _ fun i _ ↦ MemLp.integrable_mul (w.gradMemL2 i) (hflux.eval i)
  refine ⟨hi, ?_⟩
  obtain ⟨lam, hlam, hco⟩ := hb.2
  exact hco.mono fun x hx ↦ (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hx _)

/-- The duality bounds on one cell of a layer, for the field centred on this cell
and a test field with bounds on this cell. -/
theorem layer_cell_pairing_local [NeZero d] {Q P : TriadicCube d} {u : ℕ}
    (hP : P ∈ descendantsAtDepth Q u) {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    {H : TriadicCube d → Mat d} (hH : matTranspose (H P) = -H P)
    (hE : centredError b σ H P ≤ 1) {F : Vec d → Vec d} {B : ℝ} (hB : 0 ≤ B) (hF : Continuous F)
    (hFB : ∀ x ∈ openCubeSet P, ∀ i, |F x i| ≤ B)
    (hFL : ∀ x ∈ openCubeSet P, ∀ y ∈ openCubeSet P, ∀ i,
      |F x i - F y i| ≤ B * ((3 : ℝ) ^ P.scale)⁻¹ * ‖x - y‖) :
    |volumeAverage (openCubeSet P) (fun x ↦ vecDot (F x) (w.grad x))| ≤
        32 * d * B * (Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w)) ∧
      |volumeAverage (openCubeSet P) (fun x ↦ vecDot (F x)
          (matVecMul (b x - H P) (w.grad x) - σ • w.grad x))| ≤
        8 * d * B * Real.sqrt σ * centredError b σ H P *
          Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w)) := by
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hP
  have hbP := compare_isUniformlyElliptic_mono hb hsub
  have hfin : IsFiniteMeasure (volume.restrict (openCubeSet P)) := by
    rw [openCubeSet_eq_cube]
    exact isFiniteMeasure_restrict.2 (compare_cube_domain _ _).2.2.1
  let v : H1Function (openCubeSet P) := w.restrictToOpenSubcube hP
  have hv : IsDivFormWeakSolutionOn b (openCubeSet P) v 0 := isDivFormWeakSolutionOn_descendant hP hb w hw
  have hc : IsUniformlyElliptic (openCubeSet P) (centredField b (H P)) := by
    have h := hbP.add_constant_skew (H := -H P) (by
      change (-H P).transpose = -(-H P)
      rw [Matrix.transpose_neg, show (H P).transpose = -H P from hH])
    have he : centredField b (H P) = fun x ↦ b x + -H P := funext fun x ↦ sub_eq_add_neg _ _
    rwa [he]
  have hvc : IsDivFormWeakSolutionOn (centredField b (H P)) (openCubeSet P) v 0 :=
    FirstOrder.isDivFormWeakSolutionOn_sub_const_skew (isOpenBoundedConvexDomain_openCubeSet P) hbP hH hv
  have h := harmonic_cell_pairing hc hσ v hvc hE hB hF hFB hFL
  have he : (fun x ↦ vecDot (v.grad x) (matVecMul (centredField b (H P) x) (v.grad x))) =
      gradEnergy b w := by
    funext x
    change vecDot (w.grad x) (matVecMul (b x - H P) (w.grad x)) = _
    have hs : vecDot (w.grad x) (matVecMul (b x) (w.grad x) - matVecMul (H P) (w.grad x)) =
        vecDot (w.grad x) (matVecMul (b x) (w.grad x)) -
          vecDot (w.grad x) (matVecMul (H P) (w.grad x)) := by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hk : skewPart (H P) = H P := by
      ext i j
      have hij : H P j i = -H P i j := congrFun (congrFun hH i) j
      simp only [skewPart, hij]
      ring
    have h₀ := vecDot_matVecMul_skewPart_self_eq_zero (H P) (w.grad x)
    rw [hk] at h₀
    rw [sub_matVecMul, hs, h₀, sub_zero]
    rfl
  rw [he] at h
  exact h

/-- The duality bounds on one cell of a layer, for the field centred on this cell. -/
theorem layer_cell_pairing [NeZero d] {Q P : TriadicCube d} {u : ℕ}
    (hP : P ∈ descendantsAtDepth Q u) {b : CoeffField d}
    (hb : IsUniformlyElliptic (openCubeSet Q) b) {σ : ℝ} (hσ : 0 < σ)
    (w : H1Function (openCubeSet Q)) (hw : IsDivFormWeakSolutionOn b (openCubeSet Q) w 0)
    {H : TriadicCube d → Mat d} (hH : matTranspose (H P) = -H P)
    (hE : centredError b σ H P ≤ 1) {F : Vec d → Vec d} {B : ℝ}
    (hF : ∀ i, HasSize (fun x ↦ F x i) B (B * ((3 : ℝ) ^ P.scale)⁻¹)) :
    |volumeAverage (openCubeSet P) (fun x ↦ vecDot (F x) (w.grad x))| ≤
        32 * d * B * (Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w)) ∧
      |volumeAverage (openCubeSet P) (fun x ↦ vecDot (F x)
          (matVecMul (b x - H P) (w.grad x) - σ • w.grad x))| ≤
        8 * d * B * Real.sqrt σ * centredError b σ H P *
          Real.sqrt (volumeAverage (openCubeSet P) (gradEnergy b w)) :=
  layer_cell_pairing_local hP hb hσ w hw hH hE (hF ⟨0, Nat.pos_of_neZero d⟩).nonneg
    (continuous_pi fun i ↦ (hF i).1) (fun x _ i ↦ (hF i).2.1 x) fun x _ y _ i ↦ (hF i).2.2 x y

/-- The Cauchy–Schwarz inequality for the cells of a layer. -/
theorem layer_mul_sqrt_mean_le (Q : TriadicCube d) (u : ℕ) {e : Vec d → ℝ}
    (he : IntegrableOn e (openCubeSet Q)) (he₀ : ∀ᵐ x ∂volume.restrict (openCubeSet Q), 0 ≤ e x)
    (β : TriadicCube d → ℝ) :
    descendantsAverage Q u (fun P ↦ β P * Real.sqrt (volumeAverage (openCubeSet P) e)) ≤
      Real.sqrt (descendantsAverage Q u (fun P ↦ β P ^ 2)) *
        Real.sqrt (volumeAverage (openCubeSet Q) e) := by
  have hP (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q u) :
      0 ≤ volumeAverage (openCubeSet P) e :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae
      (ae_restrict_of_ae_restrict_of_subset (openCubeSet_subset_of_mem_descendantsAtDepth hP) he₀))
  rw [average_openCubeSet_eq_layer Q u he]
  have h := Real.sum_mul_le_sqrt_mul_sqrt (descendantsAtDepth Q u) β
    (fun P ↦ Real.sqrt (volumeAverage (openCubeSet P) e))
  rw [Finset.sum_congr rfl fun P h ↦ Real.sq_sqrt (hP P h)] at h
  have hn : (0 : ℝ) ≤ ((descendantsAtDepth Q u).card : ℝ)⁻¹ := by positivity
  change ((descendantsAtDepth Q u).card : ℝ)⁻¹ * ∑ P ∈ descendantsAtDepth Q u, _ ≤
    Real.sqrt (((descendantsAtDepth Q u).card : ℝ)⁻¹ * ∑ P ∈ descendantsAtDepth Q u, β P ^ 2) *
      Real.sqrt (((descendantsAtDepth Q u).card : ℝ)⁻¹ * ∑ P ∈ descendantsAtDepth Q u,
        volumeAverage (openCubeSet P) e)
  rw [Real.sqrt_mul hn, Real.sqrt_mul hn, mul_mul_mul_comm, Real.mul_self_sqrt hn]
  exact mul_le_mul_of_nonneg_left h hn

/-- The part of a cube at distance less than `2ρ` from its boundary has a small volume. -/
theorem average_boundary_layer_le (Q : TriadicCube d) {ρ : ℝ} (hρ : 0 < ρ) :
    volumeAverage (openCubeSet Q) ({x : Vec d | ∃ i, (3 : ℝ) ^ Q.scale / 2 - 2 * ρ <
      |x i - cubeCenter Q i|}.indicator fun _ ↦ 1) ≤ 4 * d * (ρ / (3 : ℝ) ^ Q.scale) := by
  classical
  let T : ℝ := (3 : ℝ) ^ Q.scale
  have hT : 0 < T := by dsimp only [T]; positivity
  let c := cubeCenter Q
  let L := {x : Vec d | ∃ i, T / 2 - 2 * ρ < |x i - c i|}
  let S (i : Fin d) (s : Set ℝ) : Set (Vec d) :=
    Set.univ.pi (Function.update (fun j ↦ Set.Ioo (c j - T / 2) (c j + T / 2)) i s)
  have hvol (i : Fin d) (p q : ℝ) (hpq : q - p = 2 * ρ) :
      volume (S i (Set.Ioo p q)) = ENNReal.ofReal (2 * ρ * T ^ (d - 1)) := by
    rw [volume_pi_pi]
    have h : (fun j ↦ volume (Function.update (fun j ↦ Set.Ioo (c j - T / 2) (c j + T / 2)) i
        (Set.Ioo p q) j)) = Function.update (fun _ ↦ ENNReal.ofReal T) i
          (ENNReal.ofReal (2 * ρ)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self, Real.volume_Ioo, hpq]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, Real.volume_Ioo]
        congr 1
        ring
    rw [show (∏ j, volume (Function.update (fun j ↦ Set.Ioo (c j - T / 2) (c j + T / 2)) i
        (Set.Ioo p q) j)) = ∏ j, Function.update (fun _ ↦ ENNReal.ofReal T) i
          (ENNReal.ofReal (2 * ρ)) j from Finset.prod_congr rfl fun j _ ↦ congrFun h j,
      Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton, ENNReal.ofReal_mul (p := 2 * ρ) (by positivity), ENNReal.ofReal_pow hT.le]
  have hsub : L ∩ openCubeSet Q ⊆ ⋃ i : Fin d, (S i (Set.Ioo (c i + T / 2 - 2 * ρ) (c i + T / 2)) ∪
      S i (Set.Ioo (c i - T / 2) (c i - T / 2 + 2 * ρ))) := by
    rintro x ⟨⟨i, hi⟩, hx⟩
    have hx' (j : Fin d) : c j - T / 2 < x j ∧ x j < c j + T / 2 := by
      have h := hx j
      have hs : cubeScaleFactor Q = T := rfl
      rw [hs] at h
      have hcj : c j = Q.index j * T := rfl
      rw [hcj]
      constructor <;> linarith only [h.1, h.2]
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have hmem {s : Set ℝ} (hs : x i ∈ s) : x ∈ S i s := by
      intro j _
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hx' j
    rcases lt_abs.1 hi with h | h
    · exact Or.inl (hmem ⟨by linarith only [h], (hx' i).2⟩)
    · exact Or.inr (hmem ⟨(hx' i).1, by linarith only [h]⟩)
  have hmeas : volume (L ∩ openCubeSet Q) ≤ ENNReal.ofReal (4 * d * ρ * T ^ (d - 1)) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ ↦ (measure_union_le _ _).trans_eq
      (congrArg₂ (· + ·) (hvol i _ _ (by ring)) (hvol i _ _ (by ring)))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hL : MeasurableSet L := by
    simp only [L, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i ↦ (isOpen_lt continuous_const (by fun_prop)).measurableSet
  rw [volumeAverage, integral_indicator_const _ hL, measureReal_restrict_apply hL, smul_eq_mul,
    mul_one, openCubeSet_eq_cube, (compare_cube_domain _ _).2.2.2, ← openCubeSet_eq_cube,
    measureReal_def, inv_mul_le_iff₀ (by positivity)]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas).trans_eq ?_
  change _ = T ^ d * (4 * d * (ρ / T))
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [show T ^ d = T ^ (d - 1) * T by rw [← pow_succ]; congr 1; omega]
    field_simp

end QuenchedIntermittency
