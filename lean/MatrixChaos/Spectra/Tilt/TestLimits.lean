module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Tilt.Increments
import MatrixChaos.Spectra.Tilt.Convergence
import MatrixChaos.Spectra.Tilt.SpatialMoments
import MatrixChaos.Energy.Sub.SpatialIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! Almost-sure and (L^s) convergence of each bounded Borel test (`12-spectra.tex:86`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

/-- Each bounded Borel test on a bounded support has an (L^s) limit. -/
theorem tilt_test_tendsto_of_qrLog_brownian {d : ℕ} (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ}
    (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hv : energyExponent d σS2 β < 2 * d)
    {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ) :
    haveI : NeZero d := ⟨by omega⟩
    let v := energyExponent d σS2 β
    have hv0 : 0 < v := by unfold v energyExponent tensorB; positivity
    ∀ (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d,
      s * qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d),
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
        ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (hX : IsSepNoise P X σS2 σΩ2 k₀),
      ∀ (_ : ∀ (hd : 2 ≤ d) (_hS : 0 < σS2) (_hΩ : 0 ≤ σΩ2)
            {φ : EuclideanSpace ℝ (Fin d) → ℝ} (_hk₀ : SatisfiesK2 k₀ 1 φ)
            (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (_hβ : β ≠ 0)
            (_hv : energyExponent d σS2 β < 2 * d)
            {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
            (hE' : IsSmoothContVersion hX β E') (x : EuclideanSpace ℝ (Fin d))
            {Ξ : Matrix (Fin d) (Fin d) ℝ} (hΞ : Ξ ∈ Matrix.orthogonalGroup (Fin d) ℝ),
            let v := energyExponent d σS2 β
            let S : Matrix (Fin d) (Fin d) ℝ :=
              Matrix.of fun i j => spectraK d hd v * (projSumZero d (Pi.single j 1)) i
            let G := fun t ω => detOneFlow σS2 σΩ2 β E' t ω x * Ξ
            have hG : ∀ t ω, (G t ω).det ≠ 0 := fun t ω =>
              detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ) t ω x
            let L : ℝ≥0 → Ω → Fin d → ℝ := fun t ω => qrLog (G t ω) (hG t ω)
            IsDriftedBrownian L (qrDrift d hd v) S P ∧
            (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω ∈ sumZero d) ∧
            (∀ n : ℕ,
              (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
                let B := bandFlow σS2 σΩ2 β E' n (n + t) ω x (le_add_of_nonneg_right t.2)
                  (detOneFlow_det_ne_zero hE' n ω x)
                let O := qrFrame (G n ω) (hG n ω)
                have hBO : (B * O).det ≠ 0 := by
                  have hB : B.det ≠ 0 := by
                    dsimp [B, bandFlow]
                    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
                    exact mul_ne_zero (detOneFlow_det_ne_zero hE' _ ω x)
                      (inv_ne_zero (detOneFlow_det_ne_zero hE' n ω x))
                  rw [Matrix.det_mul]
                  exact mul_ne_zero hB ((Matrix.UnitaryGroup.det_isUnit
                    ⟨O, qrFrame_mem_orthogonalGroup (G n ω) (hG n ω)⟩).ne_zero)
                L (n + t) ω - L n ω = qrLog (B * O) hBO) ∧
              Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => L (n + t) ω - L n ω) inferInstance)
                (augmentedFiltration P X (fun t => measurable_pi_iff.2 (hX.measurable t)) n) P ∧
              IsDriftedBrownian (fun t ω => L (n + t) ω - L n ω) (qrDrift d hd v) S P) ∧
            ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
              (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x)⁻¹)⁻¹ ≤ Real.exp (L t ω i) ∧
              Real.exp (L t ω i) ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x) ∧
              |L t ω i| ≤ ((d : ℝ) - 1) * Real.log (matrixOpNorm (detOneFlow σS2 σΩ2 β E' t ω x))),
      ∀ (θ : Fin d → ℝ) (hθmem : θ ∈ Θ)
        (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        ∀ (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
        have hθ : θ ∈ sumZero d := (hΘD θ hθmem).choose
        let V := EuclideanSpace ℝ (Fin d)
        let weights := fun E' (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) ω x =>
          tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
            (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
        ∀ E' (hE' : IsSmoothContVersion hX β E'),
          let w := weights E' hE'
          ∀ f : V → ℝ, Measurable f → (∃ c, ∀ x, |f x| ≤ c) →
            Bornology.IsBounded (Function.support f) →
            let U := fun (j : ℕ) ω => ∫ x, f x * w j ω x
            (∀ j : ℕ, MemLp (U j) (ENNReal.ofReal s) P) ∧
              ∃ L : Ω → ℝ, MemLp L (ENNReal.ofReal s) P ∧
                (∀ᵐ ω ∂P, Tendsto (fun j => U j ω) atTop (𝓝 (L ω))) ∧
                Tendsto (fun j => eLpNorm (fun ω => U j ω - L ω) (ENNReal.ofReal s) P)
                  atTop (𝓝 0) := by
  classical
  intro v hv0 hΘD φ hk Ω _ P _ X hX hQR θ hθmem Ξ hΞm hΞ hθ V weights E' hE' w f hfm hfb hfs U
  let Iθ := qrRate d hd v hv0 (tiltPoint d hd v θ hθ)
  obtain ⟨C, hC, hinc⟩ :=
    tilt_measures_increments_of_qrLog_brownian hd hS hΩ hβ k₀ hv hs1 hs2 hΘ hΘD
  obtain ⟨b, hb⟩ := hfb
  let c := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  let A := Function.support f
  let g (x : V) := f x / c
  have hA : MeasurableSet A := measurableSet_support hfm
  have hgm : Measurable g := hfm.div_const c
  have hg (x : V) : |g x| ≤ A.indicator 1 x := by
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, g, abs_div, abs_of_pos hc]
      exact (div_le_one hc).2 ((hb x).trans (le_max_left _ _))
    · have hfx : f x = 0 := Function.notMem_support.1 hx
      simp only [g, hfx, zero_div, abs_zero, Set.indicator_of_notMem hx, le_refl]
  let : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfs.measure_lt_top (μ := volume)⟩
  have hL (x : V) := (hQR hd hS hΩ hk hX hβ hv hE' x (hΞ x)).1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hp : 1 ≤ ENNReal.ofReal s := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs1.le
  have hF (t : ℝ≥0) : MemLp (fun p : Ω × V => f p.2 * w t p.1 p.2)
      (ENNReal.ofReal s) (P.prod (volume.restrict A)) :=
    memLp_weighted_tiltWeight hE' hL t hs0 hfm hb
  have hFmeas (t : ℝ≥0) : Measurable (fun p : Ω × V => f p.2 * w t p.1 p.2) :=
    (hfm.comp measurable_snd).mul (measurable_tiltWeight hE' t)
  have he (t : ℝ≥0) (ω : Ω) : ∫ x in A, f x * w t ω x = ∫ x, f x * w t ω x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      by rw [Function.notMem_support.1 hx, zero_mul]
  have hU (j : ℕ) : MemLp (U j) (ENNReal.ofReal s) P :=
    (Energy.memLp_spatialIntegral hs1.le (hFmeas j) (hF j)).1.ae_eq (.of_forall (he j))
  refine ⟨hU, exists_tendsto_of_tilt_summable_increments hp hU ?_⟩
  let a := (s - 1) * (d - s * Iθ)
  have ha : 0 < a := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr (hΘD θ hθmem).choose_spec)
  let r := Real.exp (-a / s)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hs0)
  let M := (c ^ s * (C * (volume A).toReal)) ^ s⁻¹
  let B (j : ℕ) : ℝ≥0 := ⟨M * r ^ j, by dsimp only [M, r]; positivity⟩
  have hB : ∑' j, (B j : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.2
      ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left M)
  refine ne_top_of_le_ne_top hB (ENNReal.tsum_le_tsum fun j => ?_)
  let u := fun ω => ∫ x, g x * (w (j + 1 : ℕ) ω x - w j ω x)
  obtain ⟨_, hi, hbound⟩ := hinc φ hk P X hX hQR θ hθmem Ξ hΞm hΞ E' hE'
    A hA hfs g hgm hg j
  have hJ (t : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun x => f x * w t ω x) A :=
    ((hF t).integrable hp).prod_right_ae
  have heq : U (j + 1) - U j =ᵐ[P] fun ω => c * u ω := by
    filter_upwards [hJ j, hJ (j + 1 : ℕ)] with ω hj hj'
    change (∫ x, f x * w (j + 1 : ℕ) ω x) - (∫ x, f x * w j ω x) = c * u ω
    have huA : ∫ x in A, g x * (w (j + 1 : ℕ) ω x - w j ω x) = u ω :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp only [g, Function.notMem_support.1 hx, zero_div, zero_mul]
    rw [← he (j + 1 : ℕ) ω, ← he j ω, ← integral_sub hj' hj, ← huA, ← integral_const_mul]
    refine setIntegral_congr_fun hA fun x _ => ?_
    dsimp only [g, Pi.sub_apply]
    field_simp
  have hDb : (∫ ω, |U (j + 1) ω - U j ω| ^ s ∂P) ≤
      c ^ s * (C * (volume A).toReal * Real.exp (-a * j)) := by
    have H (ω : Ω) : |c * u ω| ^ s = c ^ s * |u ω| ^ s := by
      rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    have hi' : Integrable (fun ω => |u ω| ^ s) P := hi
    have hiB : (∫ ω, |u ω| ^ s ∂P) ≤ C * (volume A).toReal * Real.exp (-a * j) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
        at hbound
      have hB : ENNReal.ofReal (∫ ω, |u ω| ^ s ∂P) ≤
          ENNReal.ofReal (C * (volume A).toReal * Real.exp (-a * j)) := by
        simpa only [a, neg_mul] using hbound
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB
    have heq' : (fun ω => |U (j + 1) ω - U j ω| ^ s) =ᵐ[P] fun ω => c ^ s * |u ω| ^ s :=
      heq.mono fun ω hω => (congrArg (fun z : ℝ => |z| ^ s) hω).trans (H ω)
    rw [integral_congr_ae heq', integral_const_mul]
    exact mul_le_mul_of_nonneg_left hiB (by positivity)
  have hLp := (hU (j + 1)).sub (hU j)
  have hnorm : (eLpNorm (U (j + 1) - U j) (ENNReal.ofReal s) P).toReal ≤ M * r ^ j := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by simp [hs0]) ENNReal.ofReal_ne_top
      hLp.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      hDb (inv_nonneg.mpr hs0.le)).trans_eq ?_
    rw [show c ^ s * (C * (volume A).toReal * Real.exp (-a * ↑j)) =
      (c ^ s * (C * (volume A).toReal)) * Real.exp (-a * ↑j) by ring,
      Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
    dsimp only [M, r]
    rw [← Real.rpow_natCast, ← Real.exp_mul, div_eq_mul_inv]
    congr 2
    ring
  exact (ENNReal.toReal_le_toReal hLp.eLpNorm_ne_top ENNReal.coe_ne_top).mp hnorm

end MatrixChaos.Spectra
