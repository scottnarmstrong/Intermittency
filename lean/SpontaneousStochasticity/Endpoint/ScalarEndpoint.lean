module

public import SpontaneousStochasticity.Endpoint.FluxConvergence
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
import SpontaneousStochasticity.Endpoint.CommutatorRegimes
import SpontaneousStochasticity.Endpoint.EndpointSeries
import SpontaneousStochasticity.Endpoint.SubcriticalConvergence
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # The endpoint commutator sum for each scalar coefficient and derivative direction -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function Filter MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal Convolution ContDiff SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

private theorem commutator_sub_right (n : ℕ) {b : E → ℝ} (hb : Continuous b)
    {f g : E → ℂ} (hf : Continuous f) (hg : Continuous g) (x : E) :
    dyadicCommutator n b (fun y => f y - g y) x =
      dyadicCommutator n b f x - dyadicCommutator n b g x := by
  let k := fun y : E => dyadicMollifier n (x - y) * (b y - b x)
  have hc : Continuous k :=
    ((dyadicMollifier_contDiff n).continuous.comp (continuous_const.sub continuous_id)).mul
      (hb.sub continuous_const)
  have hs : HasCompactSupport k :=
    ((hasCompactSupport_dyadicMollifier n).comp_homeomorph (Homeomorph.subLeft x)).mul_right
  change (∫ y, k y • (f y - g y) ∂volume) =
    (∫ y, k y • f y ∂volume) - ∫ y, k y • g y ∂volume
  simp_rw [smul_sub]
  exact integral_sub ((hc.smul hf).integrable_of_hasCompactSupport hs.smul_right)
    ((hc.smul hg).integrable_of_hasCompactSupport hs.smul_right)

private theorem commutator_continuous (n : ℕ) {b : E → ℝ} (hb : Continuous b)
    {g : E → ℂ} (hg : Continuous g) : Continuous (dyadicCommutator n b g) := by
  rw [show dyadicCommutator n b g =
    (fun x => dyadicSmooth n (fun y => b y • g y) x - b x • dyadicSmooth n g x) from
    funext (dyadicCommutator_eq n hb hg.locallyIntegrable)]
  exact (contDiff_dyadicSmooth_of_locallyIntegrable n (hb.smul hg).locallyIntegrable).continuous.sub
    (hb.smul (contDiff_dyadicSmooth_of_locallyIntegrable n hg.locallyIntegrable).continuous)

private theorem commutator_piece_eLpNorm_le {n : ℕ} {b : E → ℝ} (hb : Continuous b)
    {g : E → ℂ} (hg : Continuous g) {A : ℝ}
    (h : (∫⁻ x, ‖dyadicCommutator n b g x‖ₑ ^ (2 : ℕ) ∂volume) ≤ ENNReal.ofReal A ^ (2 : ℕ)) :
    eLpNorm (dyadicCommutator n b g) 2 volume ≤ ENNReal.ofReal A := by
  rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (commutator_continuous n hb hg).aestronglyMeasurable,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ENNReal.rpow_le_rpow_iff (by norm_num)] at h
  exact h

private theorem norm_toReal_eLpNorm_eq_of_ae {f : E → ℂ} {g : L²}
    (h : (g : E → ℂ) =ᵐ[volume] f) : (eLpNorm f 2 volume).toReal = ‖g‖ := by
  rw [← eLpNorm_congr_ae h, Lp.norm_def]

private theorem scalar_endpoint_limit_bound {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    {b : E → ℝ} (hb : Continuous b) (A : ℝ) (hA : 0 ≤ A)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus gamma l)
    (u : L²) (m : E) (S G : ℕ → L²) (F : ℕ → E → ℂ)
    (hS : ∀ l, (S l : E → ℂ) =ᵐ[volume] dyadicSmooth l u)
    (hG : ∀ l, (G l : E → ℂ) =ᵐ[volume] fun x => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) x m)
    (hF : ∀ n : ℕ, ∀ x : E, Tendsto (fun l : ℕ => dyadicCommutator n b
      (fun y => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) y m) x) atTop (𝓝 (F n x)))
    (hpieces :
      let w := fun n : ℕ => if n = 0 then S 0 else S n - S (n - 1)
      let g := fun n : ℕ => if n = 0 then G 0 else G n - G (n - 1)
      let a := fun n : ℕ => (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) *
        (‖w n‖ + (2 : ℝ)⁻¹ ^ n * ‖g n‖)
      let c := fun n : ℕ => (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * ‖G n‖
      Summable (fun n => (a n ^ (2 : ℕ) + c n ^ (2 : ℕ)) / Real.sqrt (1 + (n : ℝ)))) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ a : ℕ → ℝ, (∀ l, 0 ≤ a l) ∧
      Summable (fun l : ℕ => a l ^ (2 : ℕ) / Real.sqrt (1 + (l : ℝ))) ∧
      ∀ n, MemLp (F n) 2 volume ∧ eLpNorm (F n) 2 volume ≤ ENNReal.ofReal
        (C * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
          ∑' l, endpointKernel gamma (endpointLag n l) * a l) := by
  let U (l : ℕ) := dyadicSmooth l (u : E → ℂ)
  let g (l : ℕ) (x : E) := fderiv ℝ (U l) x m
  let w (l : ℕ) := if l = 0 then U 0 else fun x => U l x - U (l - 1) x
  let W (l : ℕ) := if l = 0 then S 0 else S l - S (l - 1)
  let G' (l : ℕ) := if l = 0 then G 0 else G l - G (l - 1)
  let gw (l : ℕ) (x : E) := fderiv ℝ (w l) x m
  let a (l : ℕ) : ℝ := (2 : ℝ) ^ ((1 - gamma / 2) * (l : ℝ)) *
    (‖W l‖ + (2 : ℝ)⁻¹ ^ l * ‖G' l‖)
  have hU (l : ℕ) : ContDiff ℝ 1 (U l) :=
    (contDiff_dyadicSmooth_of_locallyIntegrable l
      ((Lp.memLp u).locallyIntegrable (by norm_num))).of_le (by simp)
  have hw (l : ℕ) : ContDiff ℝ 1 (w l) := by
    unfold w
    split
    · exact hU 0
    · exact (hU l).sub (hU (l - 1))
  have hg (l : ℕ) : Continuous (g l) :=
    ((hU l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgw (l : ℕ) : Continuous (gw l) :=
    ((hw l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgw₁ {l : ℕ} (hl : l ≠ 0) (x : E) : gw l x = g l x - g (l - 1) x := by
    unfold gw w g
    rw [ite_eq_right hl]
    change fderiv ℝ (U l - U (l - 1)) x m = _
    rw [fderiv_sub ((hU l).differentiable one_ne_zero x)
      ((hU (l - 1)).differentiable one_ne_zero x), sub_apply]
  have hgw₀ : gw 0 = g 0 := by unfold gw w g; rw [ite_eq_left rfl]
  have hW (l : ℕ) : (W l : E → ℂ) =ᵐ[volume] w l := by
    unfold W w
    split
    · exact hS _
    · exact (Lp.coeFn_sub _ _).trans ((hS _).sub (hS _))
  have hG' (l : ℕ) : (G' l : E → ℂ) =ᵐ[volume] gw l := by
    by_cases hl : l = 0
    · subst l
      simpa only [G', ite_eq_left rfl, hgw₀] using hG 0
    · unfold G'
      rw [ite_eq_right hl]
      filter_upwards [Lp.coeFn_sub (G l) (G (l - 1)), hG l, hG (l - 1)] with x h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃, hgw₁ hl]
  have hha (l : ℕ) : 0 ≤ a l := by dsimp [a]; positivity
  have hsa : Summable (fun l : ℕ => a l ^ (2 : ℕ) / Real.sqrt (1 + (l : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun l => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      (fun l => ?_) hpieces
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg ((2 : ℝ) ^ (-gamma * (l : ℝ) / 2) * ‖G l‖))) (Real.sqrt_nonneg _)
  obtain ⟨C, hC, hcPiece⟩ := exists_lintegral_endpoint_commutator_piece_le m
  let Tn (n : ℕ) := C * A * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ))
  have hTn (n : ℕ) : 0 ≤ Tn n := by unfold Tn; positivity
  have hfBound (n l : ℕ) : eLpNorm (dyadicCommutator n b (gw l)) 2 volume ≤
      ENNReal.ofReal (Tn n * (endpointKernel gamma (endpointLag n l) * a l)) := by
    have H := hcPiece gamma hγ hγ' b hb A hA hmod (w l) (hw l)
      (MemLp.ae_eq (hW l) (Lp.memLp (W l))) (MemLp.ae_eq (hG' l) (Lp.memLp (G' l))) n l
    dsimp only at H
    rw [norm_toReal_eLpNorm_eq_of_ae (hW l), norm_toReal_eLpNorm_eq_of_ae (hG' l)] at H
    exact commutator_piece_eLpNorm_le hb (hgw l)
      (H.trans_eq (by unfold Tn a; congr 2; ring))
  have htel (n : ℕ) (N : ℕ) (x : E) :
      ∑ l ∈ Finset.range (N + 1), dyadicCommutator n b (gw l) x =
        dyadicCommutator n b (g N) x := by
    induction N with
    | zero =>
      rw [show 0 + 1 = 1 by rfl, Finset.sum_range_one, hgw₀]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show gw (N + 1) = fun y => g (N + 1) y - g N y from
        funext fun y => by rw [hgw₁ (Nat.succ_ne_zero N)]; rfl,
        commutator_sub_right n hb (hg _) (hg _) x]
      abel
  obtain ⟨hsKernel, _⟩ := summable_endpoint_weighted_convolution hγ a hha hsa
  have hnF (n : ℕ) : MemLp (F n) 2 volume ∧
      eLpNorm (F n) 2 volume ≤ ENNReal.ofReal
        (Tn n * ∑' l, endpointKernel gamma (endpointLag n l) * a l) := by
    apply eLpNorm_le_of_tendsto_partial_sum
      (fun l => dyadicCommutator n b (gw l)) (F n)
      (fun l => (commutator_continuous n hb (hgw l)).measurable)
      (K := Tn n) (a := fun l => endpointKernel gamma (endpointLag n l) * a l)
    · intro x
      apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [htel] using hF n x
    · exact hTn n
    · intro l
      exact mul_nonneg (by unfold endpointKernel; positivity) (hha l)
    · exact hsKernel n
    · exact hfBound n
  exact ⟨C * A, mul_nonneg hC hA, a, hha, hsa, hnF⟩

private theorem scalar_endpoint_mixed_products {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (u : L²) (hu : MemLogarithmicEndpoint gamma u) (F : ℕ → E → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (a : ℕ → ℝ) (hha : ∀ l, 0 ≤ a l)
    (hsa : Summable (fun l : ℕ => a l ^ (2 : ℕ) / Real.sqrt (1 + (l : ℝ))))
    (hnF : ∀ n, eLpNorm (F n) 2 volume ≤ ENNReal.ofReal
        (C * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
          ∑' l, endpointKernel gamma (endpointLag n l) * a l))
    (p : E) :
    let g := fun (n : ℕ) (x : E) => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x p
    (∀ n, MemLp (g n) 2 volume) ∧ Summable (fun n : ℕ => (eLpNorm (F n) 2 volume).toReal *
        (eLpNorm (g n) 2 volume).toReal / (1 + (n : ℝ))) := by
  let N := fun n => (eLpNorm (F n) 2 volume).toReal
  have hN (n : ℕ) : N n ≤ C * (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * Real.sqrt (1 + (n : ℝ)) *
      ∑' l, endpointKernel gamma (endpointLag n l) * a l :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (tsum_nonneg fun l =>
        mul_nonneg (by unfold endpointKernel; positivity) (hha l))) (hnF n)
  obtain ⟨_Sp, Gp, _, hGp, hpiecesp⟩ :=
    exists_dyadic_piece_square_sum hγ (hγ'.trans (by norm_num)) u hu p
  let c (l : ℕ) : ℝ := (2 : ℝ) ^ (-gamma * (l : ℝ) / 2) * ‖Gp l‖
  have hhc (l : ℕ) : 0 ≤ c l := by dsimp [c]; positivity
  have hsc : Summable (fun l : ℕ => c l ^ (2 : ℕ) / Real.sqrt (1 + (l : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun l => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
      (fun l => ?_) hpiecesp
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Real.sqrt_nonneg _)
  refine ⟨fun n => MemLp.ae_eq (hGp n) (Lp.memLp (Gp n)), ?_⟩
  have hsum := summable_endpoint_commutator_product hγ a c N C
    hC hha hhc (fun _ => ENNReal.toReal_nonneg) hsa hsc hN
  apply hsum.congr
  intro n
  have he : (2 : ℝ) ^ (gamma * (n : ℝ) / 2) * c n = ‖Gp n‖ := by
    unfold c
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show gamma * (n : ℝ) / 2 + -gamma * (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [he, ← norm_toReal_eLpNorm_eq_of_ae (hGp n)]


/-- The localized calculation works entry by entry. This scalar version of
the critical commutator bound returns the Sobolev product together with the
summability needed for the test integral. -/
theorem exists_scalar_endpoint_commutator_sum {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (b : E → ℝ) (hb : Continuous b) (A B₀ : ℝ) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀)
    (hbounded : ∀ x, ‖b x‖ ≤ B₀)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus gamma l)
    (u : L²) (hu : MemLogarithmicEndpoint gamma u) (m : E) :
    let θ := 3 * gamma / 4
    ∃ (T : L² →L[ℂ] L²) (J : 𝓢'(E, ℂ)) (z : L²),
        B (-θ) (lineDerivOp m (ι₂ u)) = ι₂ z ∧
        (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
          (∀ᵐ y ∂volume, g y = b y • f y) → B θ (ι₂ g) = ι₂ x → T t = x) ∧
        B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T z) ∧
        let F := fun (n : ℕ) (x : E) => dyadicSmoothDistribution n J x -
          b x • fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m
        (∀ n, MemLp (F n) 2 volume) ∧
        ∀ p : E,
          let g := fun (n : ℕ) (x : E) => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x p
          (∀ n, MemLp (g n) 2 volume) ∧
          Summable (fun n : ℕ => (eLpNorm (F n) 2 volume).toReal *
            (eLpNorm (g n) 2 volume).toReal / (1 + (n : ℝ))) := by
  let θ := 3 * gamma / 4
  let β := 7 * gamma / 8
  have hθ : 0 < θ := by unfold θ; linarith
  have hθ₁ : gamma / 2 < θ := by unfold θ; linarith
  have hθβ : θ < β := by unfold θ β; linarith
  have hβ : β < gamma := by unfold β; linarith
  have hβ₁ : β ≤ 1 := hβ.le.trans hγ'
  obtain ⟨M, hM, hbs, hbh⟩ :=
    exists_holder_bound_of_endpointModulus (hθ.trans hθβ) hβ b A B₀ hA hB₀ hbounded hmod
  obtain ⟨S, G, hS, hG, hpieces⟩ :=
    exists_dyadic_piece_square_sum hγ (hγ'.trans (by norm_num)) u hu m
  obtain ⟨S', V, v, hS', hv, hV', hlim⟩ :=
    exists_dyadicSmooth_tendsto_bessel_of_lt hu (s := 1 - θ) (by linarith)
  have hV (l : ℕ) : B (1 - θ) (ι₂ (S l)) = ι₂ (V l) := by
    rw [Lp.ext ((hS l).trans (hS' l).symm)]
    exact hV' l
  obtain ⟨T, J, z, hz, hT, hJ, hF⟩ :=
    exists_dyadicCommutator_distribution_limit hθ hθβ hβ₁ b hb M hM hbs hbh m u v S G V
      hv hS hG hV hlim
  refine ⟨T, J, z, hz, hT, hJ, ?_⟩
  let F (n : ℕ) (x : E) := dyadicSmoothDistribution n J x -
    b x • fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m
  obtain ⟨C, hC, a, ha, hsa, hnorm⟩ :=
    scalar_endpoint_limit_bound hγ hγ' hb A hA hmod u m S G F hS hG hF hpieces
  exact ⟨fun n => (hnorm n).1,
    scalar_endpoint_mixed_products hγ hγ' u hu F C hC a ha hsa (fun n => (hnorm n).2)⟩

end SpontaneousStochasticity.Endpoint
