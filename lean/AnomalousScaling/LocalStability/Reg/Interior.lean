module

public import AnomalousScaling.LocalStability.Reg.DerivativeContrast
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import AnomalousScaling.LocalStability.Reg.InteriorWindow
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-!
# Interior regularity

AZ Lemma 12.3, `l.loc.reg` (12:130–143). The dimension-only threshold in the
harmonic comparison chooses the local radius. The volume ratio costs (d/2)
powers of (1+B), and the half-Hölder seminorm costs a further half power.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization Homogenization.Book.Ch02 MeasureTheory Metric
open Algsuperdiff.Frozen.Section24 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

private theorem reg_continuousOn_of_windows [NeZero d]
    {L σ : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ)
    {W : Set (Vec d)} (hW : IsOpen W) {b : CoeffField d} {u : H1Function W} {f : Vec d → ℝ}
    (hb : ContinuousOn b W)
    (hs : ∀ z ∈ W, ∃ s : ℝ, σ ≤ s ∧ symmPart (b z) = s • (1 : Mat d))
    (hLips : ∀ z ∈ W, ∀ x ∈ W, ‖matrixToHilbertOperator (b x - b z)‖ ≤ σ * L * dist x z)
    (hu : IsScalarForcedWeakSolution b W f u) (hf : MemScalarLInfOn W f) :
    ∃ g : Vec d → Vec d, ContinuousOn g W ∧ g =ᵐ[volume.restrict W] u.grad := by
  classical
  obtain ⟨η, _, hη, _, hwindow⟩ := exists_regRepresentative_onInterior (d := d)
  have hlocal (x : Vec d) (hx : x ∈ W) :
      ∃ r > 0, euclideanBall x r ⊆ W ∧
        ∃ v : Vec d → Vec d, ContinuousOn v (euclideanBall x r) ∧
          v =ᵐ[volume.restrict (euclideanBall x r)] u.grad := by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 hW x hx
    let r := min (R / 2) (η / (1 + L))
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have h2r : ball x (2 * r) ⊆ W :=
      (ball_subset_ball (by have := min_le_left (R / 2) (η / (1 + L)); dsimp [r]; linarith)).trans hsub
    have hrη : L * r ≤ η := by
      have h := min_le_right (R / 2) (η / (1 + L))
      change r ≤ _ at h
      rw [le_div_iff₀ (by positivity : 0 < 1 + L)] at h
      linarith
    have hsubset : ball x r ⊆ W := (ball_subset_ball (by linarith)).trans h2r
    have hmargin (y : Vec d) (hy : y ∈ ball x r) : ball y r ⊆ ball x (2 * r) :=
      ball_subset_ball' (by have := mem_ball.1 hy; linarith)
    obtain ⟨g, hg, hae, _, _⟩ := hwindow x hr (show r ≤ 2 * r by linarith)
      isOpen_ball hmargin hσ hL hrη (hb.mono h2r) (fun z hz ↦ hs z (hsubset hz))
      (fun z hz y hy ↦ hLips z (hsubset hz) y (h2r hy))
      (hu.restrictSubset isOpen_ball h2r) (hf.mono_measure (Measure.restrict_mono h2r le_rfl))
    have hball := euclideanBall_subset_metricBall (x₀ := x) hr
    exact ⟨r, hr, hball.trans hsubset, g, hg.mono hball, ae_restrict_of_ae_restrict_of_subset hball hae⟩
  have hcoord (i : Fin d) : ∃ g : Vec d → ℝ, ContinuousOn g W ∧
      g =ᵐ[volume.restrict W] fun x ↦ u.grad x i := by
    apply exists_continuousOn_representative_of_local hW
    intro x hx
    obtain ⟨r, hr, hsub, v, hv, hvae⟩ := hlocal x hx
    exact ⟨r, hr, hsub, fun y ↦ v y i, (continuous_apply i).comp_continuousOn hv,
      hvae.mono fun y hy ↦ congrFun hy i⟩
  choose g hgc hga using hcoord
  refine ⟨fun x i ↦ g i x, continuousOn_pi.2 hgc, ?_⟩
  exact (ae_all_iff.2 hga).mono fun _ hx ↦ funext hx

private theorem reg_radius_bound {d : ℕ} {ℓ ε B C Q F : ℝ}
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hF : 0 ≤ F) :
    let R := ε * ℓ / (1 + B)
    let G := ((5 * ℓ / 2) / R) ^ ((d : ℝ) / 2) * Q + R * F
    C * G + Real.sqrt ℓ * (C * (G / Real.sqrt R)) ≤
      C * ((5 / (2 * ε) : ℝ) ^ ((d : ℝ) / 2)) * (1 + (Real.sqrt ε)⁻¹) *
        (1 + B) ^ (((d : ℝ) + 1) / 2) * (Q + ℓ * F) := by
  intro R G
  let X := 1 + B
  let A := (5 / (2 * ε) : ℝ) ^ ((d : ℝ) / 2)
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 1 ≤ A := Real.one_le_rpow (by
    rw [le_div_iff₀ (by positivity : 0 < 2 * ε)]; linarith) (by positivity)
  have hle : R ≤ ℓ :=
    (div_le_self (mul_nonneg hε.le hℓ.le) hX).trans (mul_le_of_le_one_left hℓ.le hε₁)
  have hvol : ((5 * ℓ / 2) / R) ^ ((d : ℝ) / 2) = A * X ^ ((d : ℝ) / 2) := by
    rw [show (5 * ℓ / 2) / R = (5 / (2 * ε)) * X by
      dsimp only [R, X]; field_simp [hℓ.ne', hε.ne', hX₀.ne'],
      Real.mul_rpow (by positivity) hX₀.le]
  have hGX : G ≤ A * X ^ ((d : ℝ) / 2) * (Q + ℓ * F) := by
    have hAX : 1 ≤ A * X ^ ((d : ℝ) / 2) := one_le_mul_of_one_le_of_one_le hA
      (Real.one_le_rpow hX (by positivity))
    dsimp only [G]
    rw [hvol, mul_add]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hle hF).trans
      (le_mul_of_one_le_left (by positivity) hAX))
  have hsqrt : Real.sqrt ℓ / Real.sqrt R = Real.sqrt X * (Real.sqrt ε)⁻¹ := by
    rw [← Real.sqrt_div hℓ.le, show ℓ / R = X / ε by
      dsimp only [R, X]; field_simp [hℓ.ne', hε.ne', hX₀.ne'],
      Real.sqrt_div hX₀.le, div_eq_mul_inv]
  have hcoef : 1 + Real.sqrt ℓ / Real.sqrt R ≤ (1 + (Real.sqrt ε)⁻¹) * Real.sqrt X := by
    rw [hsqrt]
    have h := Real.sqrt_le_sqrt hX
    rw [Real.sqrt_one] at h
    linarith
  have hsplit : X ^ ((d : ℝ) / 2) * Real.sqrt X = X ^ (((d : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX₀]
    congr 1
    ring
  calc
    _ = C * G * (1 + Real.sqrt ℓ / Real.sqrt R) := by ring
    _ ≤ (C * (A * X ^ ((d : ℝ) / 2) * (Q + ℓ * F))) *
        ((1 + (Real.sqrt ε)⁻¹) * Real.sqrt X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hGX hC) hcoef (by positivity) (by positivity)
    _ = _ := by
      rw [show C * (A * X ^ ((d : ℝ) / 2) * (Q + ℓ * F)) *
          ((1 + (Real.sqrt ε)⁻¹) * Real.sqrt X) =
            C * A * (1 + (Real.sqrt ε)⁻¹) * (X ^ ((d : ℝ) / 2) * Real.sqrt X) *
              (Q + ℓ * F) by ring, hsplit]

/-- **AZ Lemma 12.3 (`l.loc.reg`).** Interior gradient regularity for a scalar symmetric
part and a Lipschitz skew part. The sup-balls of radii `5 * 3^l / 2` and `3 * 3^l / 2`
are the concentric dilations `5U` and `3U` of `AnomalousScaling.cube c l`. -/
theorem l_loc_reg (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (c : Vec d) (l : ℤ) (σ : ℝ), 0 < σ →
        let ℓ := (3 : ℝ) ^ l
        let W := ball c (5 * ℓ / 2)
        let V := ball c (3 * ℓ / 2)
        ∀ (b : CoeffField d) (α : Vec d → ℝ) (K : Vec d → Mat d),
        (∀ x ∈ W, b x = σ • (α x • (1 : Mat d) + K x)) →
        (∀ x ∈ W, α x ∈ Set.Icc (1 / 2 : ℝ) 2) →
        (∀ x ∈ W, matTranspose (K x) = -K x) →
        (∃ A : ℝ≥0, LipschitzOnWith A α W) →
        (∃ N : ℝ≥0, LipschitzOnWith N K W) →
        ∀ (u : H1Function W) (f : Vec d → ℝ),
        MemScalarLInfOn W f → IsScalarForcedWeakSolution b W f u →
        let B := ℓ * ((essSup (fun x ↦ ENNReal.ofReal (euclideanNorm
            (fun i ↦ fderiv ℝ α x (basisVec i)))) (volume.restrict W)).toReal +
          (essSup (fun x ↦ ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x)))
            (volume.restrict W)).toReal)
        ∃ g : Vec d → Vec d, ContinuousOn g W ∧ g =ᵐ[volume.restrict W] u.grad ∧
          eLpNorm (fun x ↦ vecNorm (g x)) ⊤ (volume.restrict V) +
            ENNReal.ofReal (Real.sqrt ℓ) * holderHalfSup V g ≤
            ENNReal.ofReal (C * (1 + B) ^ (((d : ℝ) + 1) / 2) *
              (vectorNormalizedL2On W u.grad + ℓ * (σ⁻¹ * scalarLInfSizeOn W f))) := by
  obtain ⟨η, C₀, hη, hC, hwindow⟩ := exists_regRepresentative_onInterior (d := d)
  let D := 2 * (d : ℝ) ^ 3
  let ε := min 1 (η / (1 + D))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  refine ⟨(2 * C₀) * ((5 / (2 * ε) : ℝ) ^ ((d : ℝ) / 2)) * (1 + (Real.sqrt ε)⁻¹),
    by positivity, ?_⟩
  intro c l σ hσ ℓ W V b α K hcoef hα hsk hαlip hKlip u f hf hu B
  have hℓ : 0 < ℓ := zpow_pos (by norm_num) _
  have hWd : IsOpenBoundedConvexDomain W :=
    ⟨isOpen_ball, isBounded_ball.isBoundedDomain, convex_ball _ _⟩
  obtain ⟨A, hA⟩ := hαlip
  obtain ⟨N, hN⟩ := hKlip
  obtain ⟨_, _, ha, hk⟩ := reg_coefficientLipschitz_of_fderiv hWd
    ⟨c, mem_ball_self (by positivity)⟩ hA hN
  let a := (essSup (fun x ↦ ENNReal.ofReal (euclideanNorm
    (fun i ↦ fderiv ℝ α x (basisVec i)))) (volume.restrict W)).toReal
  let k := (essSup (fun x ↦ ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x)))
    (volume.restrict W)).toReal
  have ha₀ : 0 ≤ a := ENNReal.toReal_nonneg
  have hk₀ : 0 ≤ k := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := mul_nonneg hℓ.le (add_nonneg ha₀ hk₀)
  let L := D * (a + k)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let R := ε * ℓ / (1 + B)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRℓ : R ≤ ℓ := (div_le_self (by positivity) (by linarith : 1 ≤ 1 + B)).trans
    (mul_le_of_le_one_left hℓ.le hε₁)
  have hLR : L * R ≤ η := by
    have h := min_le_right 1 (η / (1 + D))
    change ε ≤ _ at h
    rw [le_div_iff₀ (by positivity : 0 < 1 + D)] at h
    have hDε : D * ε ≤ η := by nlinarith
    have hswap : L * R = D * ε * (B / (1 + B)) := by
      change D * (a + k) * (ε * ℓ / (1 + B)) = D * ε * (ℓ * (a + k) / (1 + B))
      ring
    rw [hswap]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))).trans hDε
  have hb : ContinuousOn b W := by
    have hc : ContinuousOn (fun x ↦ σ • (α x • (1 : Mat d) + K x)) W :=
      (continuousOn_const : ContinuousOn (fun _ : Vec d ↦ σ) W).smul
        ((hA.continuousOn.smul (continuousOn_const (c := (1 : Mat d)))).add hN.continuousOn)
    exact hc.congr (fun x hx ↦ hcoef x hx)
  have hs (z : Vec d) (hz : z ∈ W) :
      ∃ s : ℝ, σ / 2 ≤ s ∧ symmPart (b z) = s • (1 : Mat d) := by
    refine ⟨σ * α z, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left (hα z hz).1 hσ.le
      linarith
    · rw [hcoef z hz, symmPart_smul, ← smul_smul]
      congr 1
      exact DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl (hsk z hz)
  have hLip (z : Vec d) (hz : z ∈ W) (x : Vec d) (hx : x ∈ W) :
      ‖matrixToHilbertOperator (b x - b z)‖ ≤ (σ / 2) * L * dist x z := by
    have hαdist := ha.dist_le_mul x hx z hz
    change dist (α x) (α z) ≤ ((Real.toNNReal ((d : ℝ) * a) : ℝ≥0) : ℝ) * dist x z at hαdist
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hαdist
    have hKD (i j : Fin d) : |K x i j - K z i j| ≤ ((d : ℝ) * k) * dist x z := by
      have h := (hk i j).dist_le_mul x hx z hz
      change dist (K x i j) (K z i j) ≤ ((Real.toNNReal ((d : ℝ) * k) : ℝ≥0) : ℝ) * dist x z at h
      rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    have hentry (i j : Fin d) : |(b x - b z) i j| ≤ σ * ((d : ℝ) * (a + k) * dist x z) := by
      change |b x i j - b z i j| ≤ _
      rw [hcoef x hx, hcoef z hz]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [← mul_sub, abs_mul, abs_of_nonneg hσ.le]
      apply mul_le_mul_of_nonneg_left _ hσ.le
      by_cases hij : i = j
      · subst j
        simp only [Matrix.one_apply_eq, mul_one]
        rw [show α x + K x i i - (α z + K z i i) =
          (α x - α z) + (K x i i - K z i i) by ring]
        exact (abs_add_le _ _).trans ((add_le_add hαdist (hKD i i)).trans_eq (by ring))
      · simp only [Matrix.one_apply_ne hij, mul_zero, zero_add]
        exact (hKD i j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha₀) (Nat.cast_nonneg d)) dist_nonneg)
    have hnorm : ‖matrixToHilbertOperator (b x - b z)‖ = matrixOperatorNorm (b x - b z) := by
      unfold matrixOperatorNorm
      congr 1
    rw [hnorm]
    refine (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans
      ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_)
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, σ * ((d : ℝ) * (a + k) * dist x z) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [L, D]
        ring
  have hVsub : V ⊆ W := ball_subset_ball (show 3 * ℓ / 2 ≤ 5 * ℓ / 2 by linarith)
  have hmargin (z : Vec d) (hz : z ∈ V) : ball z R ⊆ W := by
    have hz' : dist z c < 3 * ℓ / 2 := mem_ball.1 hz
    exact ball_subset_ball' (show R + dist z c ≤ 5 * ℓ / 2 by linarith)
  obtain ⟨g₀, hg₀, hae₀, hsup, hhol⟩ := hwindow c hR
    (by linarith : R ≤ 5 * ℓ / 2) isOpen_ball hmargin (by positivity : 0 < σ / 2)
    hL hLR hb (fun z hz ↦ hs z (hVsub hz)) (fun z hz ↦ hLip z (hVsub hz)) hu hf
  obtain ⟨g, hg, hae⟩ := reg_continuousOn_of_windows hL (by positivity : 0 < σ / 2)
    isOpen_ball hb hs hLip hu hf
  have hgV : g =ᵐ[volume.restrict V] u.grad := ae_restrict_of_ae_restrict_of_subset hVsub hae
  have hEq : Set.EqOn g g₀ V := Measure.eqOn_open_of_ae_eq (hgV.trans hae₀.symm)
    isOpen_ball (hg.mono hVsub) hg₀
  let F := σ⁻¹ * scalarLInfSizeOn W f
  let G := ((5 * ℓ / 2) / R) ^ ((d : ℝ) / 2) * vectorNormalizedL2On W u.grad + R * F
  have hF : 0 ≤ F := mul_nonneg (inv_nonneg.mpr hσ.le) ENNReal.toReal_nonneg
  have hQ : 0 ≤ vectorNormalizedL2On W u.grad := normalizedL2On_nonneg _ _
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hG' : ((5 * ℓ / 2) / R) ^ ((d : ℝ) / 2) * vectorNormalizedL2On W u.grad +
      R * ((σ / 2)⁻¹ * scalarLInfSizeOn W f) ≤ 2 * G := by
    have h : (σ / 2)⁻¹ = 2 * σ⁻¹ := by field_simp
    rw [h]
    dsimp only [G, F]
    nlinarith only [mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (5 * ℓ / 2) / R) ((d : ℝ) / 2))
      hQ]
  let C₁ := 2 * C₀
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hnorm (x : Vec d) : euclideanNorm x = vecNorm x := by
    unfold euclideanNorm
    rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  have hsup' (x : Vec d) (hx : x ∈ V) : vecNorm (g x) ≤ C₁ * G := by
    rw [hEq hx, ← hnorm]
    exact (hsup x hx).trans ((mul_le_mul_of_nonneg_left hG' hC).trans_eq (by dsimp [C₁]; ring))
  have hhol' (x : Vec d) (hx : x ∈ V) (y : Vec d) (hy : y ∈ V) :
      vecNorm (g x - g y) ≤ C₁ * (G / Real.sqrt R) * Real.sqrt (vecNorm (x - y)) := by
    rw [hEq hx, hEq hy, ← hnorm, ← hnorm]
    refine (hhol x hx y hy).trans ?_
    rw [hnorm]
    have he : C₀ * (2 * G / Real.sqrt R) = C₁ * (G / Real.sqrt R) := by
      dsimp [C₁]
      ring
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG' (Real.sqrt_nonneg R)) hC).trans_eq he)
      (Real.sqrt_nonneg _)
  refine ⟨g, hg, hae, ?_⟩
  have hsupNorm : eLpNorm (fun x ↦ vecNorm (g x)) ⊤ (volume.restrict V) ≤
      ENNReal.ofReal (C₁ * G) := by
    have hc : Continuous (fun x : Vec d ↦ vecNorm x) := by
      simp only [← hnorm, euclideanNorm]
      exact Continuous.sqrt (by unfold vecNormSq vecDot; fun_prop)
    have hm : AEStronglyMeasurable (fun x ↦ vecNorm (g x)) (volume.restrict V) :=
      (hc.comp_continuousOn (hg.mono hVsub)).aestronglyMeasurable isOpen_ball.measurableSet
    rw [eLpNorm_exponent_top hm]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _)] using hsup' x hx
  have hholder : holderHalfSup V g ≤ ENNReal.ofReal (C₁ * (G / Real.sqrt R)) := by
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow]
    by_cases h : Real.sqrt (vecNorm (x - y)) = 0
    · rw [h, div_zero]; positivity
    · exact (div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h))).2 (hhol' x hx y hy)
  refine (add_le_add hsupNorm (mul_le_mul_right hholder _)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (reg_radius_bound (d := d) hℓ hε hε₁ hB hC₁ hQ hF)

end

end AnomalousScaling.LocalStability.Reg
