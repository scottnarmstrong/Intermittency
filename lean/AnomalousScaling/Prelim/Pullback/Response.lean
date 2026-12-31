module

public import AnomalousScaling.Prelim.Pullback.Field
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Measurability.Stability
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.Topology.Order.Compact

/-!
# Measurability of `J`, `𝔍` and `ℰ_s`

AZ, `sections/05-preliminaries.tex:29-48`: on fields with symmetric part `ν I` and the uniform
topology on a bounded convex domain, `J(U,p,q;a)` is continuous in `(a,p,q)` and `𝔍(U;a,σ)` is
continuous in `a`.  Hence `J`, `𝔍`, `ℰ_s` of a random field with continuous realizations are
measurable for every `σ`-algebra for which the field is.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace AnomalousScaling

variable {d : ℕ}

/-- `|Dq| ≤ dδ |q|` for a matrix with entries bounded by `δ`. -/
private theorem norm_ofVec_matVecMul_le {D : Mat d} {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ i j, |D i j| ≤ δ) (q : Vec d) :
    ‖HilbertVec.ofVec (matVecMul D q)‖ ≤ d * δ * ‖HilbertVec.ofVec q‖ := by
  have hsq : ∀ v : Vec d, ‖HilbertVec.ofVec v‖ ^ 2 = ∑ i, v i ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, HilbertVec.inner_def]
    simp only [vecDot, sq]
  have hrow : ∀ i, (matVecMul D q i) ^ 2 ≤ d * δ ^ 2 * ∑ j, q j ^ 2 := fun i ↦ by
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D i) q).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine (Finset.sum_le_sum fun j _ ↦ sq_le_sq' (abs_le.1 (hD i j)).1
      (abs_le.1 (hD i j)).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, hsq, hsq]
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Harmonic functions of `b` are close to harmonic functions of a nearby field `c`. -/
private theorem exists_aHarmonic_near [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hD : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    {ν : ℝ} (hν : 0 < ν) {b c : CoeffField d}
    (hc : ∀ x i j, c x i j + c x j i = 2 * ν * (1 : Mat d) i j)
    (hbe : IsUniformlyElliptic U b) (hce : IsUniformlyElliptic U c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbc : ∀ x ∈ U, ∀ i j, |c x i j - b x i j| ≤ δ) (u : AHarmonicFunction b U) :
    ∃ v : AHarmonicFunction c U,
      ‖v.toH1.gradToHilbertVectorL2 - u.toH1.gradToHilbertVectorL2‖ ≤
        d * δ / ν * ‖u.toH1.gradToHilbertVectorL2‖ := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hD.2.1.measure_lt_top.ne
  set g := u.toH1.grad with hg
  have hgm : ∀ i, MemLp (fun x ↦ g x i) 2 (volume.restrict U) := u.toH1.gradMemL2
  have hflux : ∀ (a : CoeffField d), IsUniformlyElliptic U a → ∀ (p : Vec d → Vec d),
      (∀ i, MemLp (fun x ↦ p x i) 2 (volume.restrict U)) →
      ∀ i, MemLp (fun x ↦ matVecMul (a x) (p x) i) 2 (volume.restrict U) := fun a ha p hp i ↦
    memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (hp j)
  have hFm : MemLp (fun x ↦ matVecMul (c x - b x) (g x)) 2 (volume.restrict U) :=
    MemLp.of_eval fun i ↦ memLp_finsetSum _ fun j _ ↦
      ((hce.1 i j).sub (hbe.1 i j)).fun_mul (hgm j)
  have hFm' : MemLp (fun x ↦ HilbertVec.ofVec (matVecMul (c x - b x) (g x))) 2
      (volume.restrict U) := (HilbertVec.ofVecL d).comp_memLp' hFm
  set F : HilbertVectorL2 U := hFm'.toLp _ with hFdef
  have hF : ∀ᵐ x ∂volume.restrict U,
      hilbertVectorL2ToVectorL2 F x = matVecMul (c x - b x) (g x) := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 F, hFm'.coeFn_toLp] with x h1 h2
    rw [h1, hFdef, h2, HilbertVec.toVec_ofVec]
  set z := solutionZeroTrace U hD c hce 0 (hilbertVectorL2ToVectorL2 F) with hz
  have hzsol : IsWeakSolution U c 0 (hilbertVectorL2ToVectorL2 F) z :=
    (eq_solution_iff U hD c hce 0 _ z).1 rfl
  obtain ⟨h, -, hh⟩ := ZeroTraceSobolev.exists_h10Function hU z
  have hGh : ∀ᵐ x ∂volume.restrict U,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x = h.toH1Function.grad x := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z),
      h.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, ← hh, h2]
    rfl
  let w : H1Function U := u.toH1 + h.toH1Function
  have hwg : ∀ x, w.grad x = g x + h.toH1Function.grad x := fun _ ↦ rfl
  have hharm : IsAHarmonicGradient c U w.grad := by
    refine ⟨w.isPotentialOn, fun φ ↦ ?_⟩
    have hpair : ∀ (p q : Vec d → Vec d), (∀ i, MemLp (fun x ↦ p x i) 2 (volume.restrict U)) →
        (∀ i, MemLp (fun x ↦ q x i) 2 (volume.restrict U)) →
        Integrable (fun x ↦ vecDot (p x) (q x)) (volume.restrict U) := fun p q hp hq ↦
      integrable_finsetSum _ fun i _ ↦ (hp i).integrable_mul (hq i)
    set V := φ.toH1Function.grad with hV
    have hVm : ∀ i, MemLp (fun x ↦ V x i) 2 (volume.restrict U) := φ.toH1Function.gradMemL2
    have hhm : ∀ i, MemLp (fun x ↦ h.toH1Function.grad x i) 2 (volume.restrict U) :=
      h.toH1Function.gradMemL2
    have hweak : ∫ x in U, vecDot (matVecMul (c x) (h.toH1Function.grad x)) (V x) =
        -∫ x in U, vecDot (matVecMul (c x - b x) (g x)) (V x) := by
      have h1 := hzsol (ZeroTraceSobolev.ofH10Function φ)
      have hφ : ∀ᵐ x ∂volume.restrict U, hilbertVectorL2ToVectorL2
          (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)) x = V x := by
        filter_upwards [coeFn_hilbertVectorL2ToVectorL2
            (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function φ)),
          φ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2
        rw [h1, ZeroTraceSobolev.gradient_ofH10Function, h2]
        rfl
      refine Eq.trans (integral_congr_ae ?_) (h1.trans (congrArg _ (integral_congr_ae ?_)))
      · filter_upwards [hGh, hφ] with x h2 h3
        rw [zero_add, h2, h3]
      · filter_upwards [hF, hφ] with x h2 h3
        rw [h2, h3]
    have hb0 : ∫ x in U, vecDot (matVecMul (b x) (g x)) (V x) = 0 := u.isHarmonic.2 φ
    have hsplit : (fun x ↦ vecDot (matVecMul (c x) (w.grad x)) (V x)) = fun x ↦
        vecDot (matVecMul (b x) (g x)) (V x) + vecDot (matVecMul (c x - b x) (g x)) (V x) +
          vecDot (matVecMul (c x) (h.toH1Function.grad x)) (V x) := by
      funext x
      have hflx : matVecMul (c x) (w.grad x) = matVecMul (b x) (g x) +
          matVecMul (c x - b x) (g x) + matVecMul (c x) (h.toH1Function.grad x) := by
        change (c x).mulVec (g x + h.toH1Function.grad x) =
          (b x).mulVec (g x) + (c x - b x).mulVec (g x) + (c x).mulVec (h.toH1Function.grad x)
        rw [Matrix.mulVec_add, Matrix.sub_mulVec, add_sub_cancel]
      rw [hflx]
      exact (add_dotProduct _ _ _).trans (congrArg (· + _) (add_dotProduct _ _ _))
    have i1 := hpair _ _ (hflux b hbe g hgm) hVm
    have i2 := hpair _ _ (fun i ↦ (memLp_pi_iff.1 hFm) i) hVm
    have i3 := hpair _ _ (hflux c hce _ hhm) hVm
    rw [hsplit, integral_add (i1.fun_add i2) i3, integral_add i1 i2, hb0, hweak]
    ring
  refine ⟨⟨w, hharm⟩, ?_⟩
  have hdiff : w.gradToHilbertVectorL2 - u.toH1.gradToHilbertVectorL2 =
      ZeroTraceSobolev.gradient z := by
    rw [← hh]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub w.gradToHilbertVectorL2 u.toH1.gradToHilbertVectorL2,
      w.coeFn_gradToHilbertVectorL2, u.toH1.coeFn_gradToHilbertVectorL2,
      h.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
    exact (congrArg (· - HilbertVec.ofVec (g x)) (map_add (HilbertVec.ofVecL d) _ _)).trans
      (add_sub_cancel_left _ _)
  change ‖w.gradToHilbertVectorL2 - u.toH1.gradToHilbertVectorL2‖ ≤ _
  rw [hdiff]
  have hFG : ‖F‖ ≤ d * δ * ‖u.toH1.gradToHilbertVectorL2‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hFm'.coeFn_toLp, u.toH1.coeFn_gradToHilbertVectorL2,
      ae_restrict_mem hD.1.measurableSet] with x h1 h2 hx
    rw [hFdef, h1, h2]
    exact norm_ofVec_matVecMul_le hδ (hbc x hx) _
  refine (norm_gradient_le_of_weakSolution hce hν (ae_of_all _ fun x ζ ↦
    (vecDot_matVecMul_of_add_swap (hc x) ζ).ge) hzsol).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hFG hν.le

private noncomputable def responseForcing (p q : Vec d) (a : CoeffField d) (x : Vec d) :
    HilbertVec d :=
  HilbertVec.ofVec (q - matVecMul (matTranspose (a x)) p)

/-- For a field with symmetric part `ν I`, the response functional is
`|U|⁻¹ (-ν/2 ‖∇u‖² + ⟨q - aᵗp, ∇u⟩)`. -/
private theorem volumeAverage_response_eq {U : Set (Vec d)} {ν : ℝ} {a : CoeffField d}
    (ha : ∀ x i j, a x i j + a x j i = 2 * ν * (1 : Mat d) i j) (p q : Vec d)
    (f : HilbertVectorL2 U) (hf : ∀ᵐ x ∂volume.restrict U, f x = responseForcing p q a x)
    (u : AHarmonicFunction a U) :
    volumeAverage U (scalarResponseIntegrand U a p q u) =
      (volume U).toReal⁻¹ * (-(ν / 2) * ‖u.toH1.gradToHilbertVectorL2‖ ^ 2 +
        ⟪f, u.toH1.gradToHilbertVectorL2⟫) := by
  set G := u.toH1.gradToHilbertVectorL2 with hG
  have hGx := u.toH1.coeFn_gradToHilbertVectorL2
  unfold volumeAverage
  refine congrArg _ ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul,
    ← integral_add ((L2.integrable_inner G G).const_mul _) (L2.integrable_inner f G)]
  refine integral_congr_ae ?_
  filter_upwards [hGx, hf] with x h1 h2
  rw [h1, h2]
  have hsymm : symmPart (a x) = ν • (1 : Mat d) := by
    ext i j
    simp only [symmPart, Matrix.smul_apply, smul_eq_mul]
    linarith only [ha x i j]
  have hdot : ∀ v w : Vec d, ⟪HilbertVec.ofVec v, HilbertVec.ofVec w⟫ = vecDot v w :=
    fun v w ↦ by
      rw [HilbertVec.inner_def]
  have h3 : vecDot p (matVecMul (a x) (u.toH1.grad x)) =
      vecDot (matVecMul (matTranspose (a x)) p) (u.toH1.grad x) :=
    (Matrix.dotProduct_mulVec _ _ _).trans (by rw [← Matrix.mulVec_transpose]; rfl)
  have h4 : matVecMul (ν • (1 : Mat d)) (u.toH1.grad x) = ν • u.toH1.grad x := by
    change (ν • (1 : Mat d)).mulVec _ = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [scalarResponseIntegrand, responseForcing, hilbertifyVecField, hsymm, h4, hdot, h3]
  rw [show vecDot (u.toH1.grad x) (ν • u.toH1.grad x) =
      ν * vecDot (u.toH1.grad x) (u.toH1.grad x) from dotProduct_smul _ _ _,
    show ∀ v w : Vec d, vecDot (q - v) w = vecDot q w - vecDot v w from
      fun v w ↦ sub_dotProduct _ _ _]
  ring

/-- The one-sided comparison of `J` for two fields (and two pairs of slopes). -/
private theorem responseJ_le_add [NeZero d] {U : Set (Vec d)} (hU : IsOpenBoundedConvexDomain U)
    (hD : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    {b c : CoeffField d} (hb : ∀ x i j, b x i j + b x j i = 2 * ν * (1 : Mat d) i j)
    (hc : ∀ x i j, c x i j + c x j i = 2 * ν * (1 : Mat d) i j)
    (hbe : IsUniformlyElliptic U b) (hce : IsUniformlyElliptic U c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbc : ∀ x ∈ U, ∀ i j, |c x i j - b x i j| ≤ δ) (p q p' q' : Vec d)
    (f f' : HilbertVectorL2 U) (hf : ∀ᵐ x ∂volume.restrict U, f x = responseForcing p q b x)
    (hf' : ∀ᵐ x ∂volume.restrict U, f' x = responseForcing p' q' c x) {E : ℝ}
    (hE : 2 * ‖f‖ / ν ≤ E) :
    ResponseJ U p q b ≤ ResponseJ U p' q' c + (volume U).toReal⁻¹ *
      (ν / 2 * (2 * (d * δ / ν) + (d * δ / ν) ^ 2) * E ^ 2 +
        ‖f' - f‖ * E + ‖f'‖ * (d * δ / ν) * E) := by
  set V := (volume U).toReal⁻¹ with hVdef
  have hV : 0 ≤ V := inv_nonneg.2 ENNReal.toReal_nonneg
  set κ := d * δ / ν with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have hbdd : BddAbove (responseJValueSet U p' q' c) := by
    refine ⟨V * (‖f'‖ ^ 2 / (2 * ν)), ?_⟩
    rintro m ⟨v, rfl⟩
    rw [volumeAverage_response_eq hc p' q' f' hf' v]
    refine mul_le_mul_of_nonneg_left ?_ hV
    set G := v.toH1.gradToHilbertVectorL2
    have h1 := real_inner_le_norm f' G
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * ν by positivity),
      sq_nonneg (ν * ‖G‖ - ‖f'‖)]
  have hR : 0 ≤ ResponseJ U p' q' c + V *
      (ν / 2 * (2 * κ + κ ^ 2) * E ^ 2 + ‖f' - f‖ * E + ‖f'‖ * κ * E) :=
    add_nonneg (responseJ_nonneg ..) (mul_nonneg hV (by positivity))
  refine Real.sSup_le ?_ hR
  rintro m ⟨u, rfl⟩
  rcases le_or_gt (volumeAverage U (scalarResponseIntegrand U b p q u)) 0 with hm | hm
  · exact hm.trans hR
  obtain ⟨v, hv⟩ := exists_aHarmonic_near hU hD hν hc hbe hce hδ hbc u
  set G := u.toH1.gradToHilbertVectorL2 with hG
  set H := v.toH1.gradToHilbertVectorL2 - G with hH
  have hvG : v.toH1.gradToHilbertVectorL2 = G + H := by rw [hH]; abel
  rw [volumeAverage_response_eq hb p q f hf u] at hm ⊢
  have hv' : volumeAverage U (scalarResponseIntegrand U c p' q' v) ≤ ResponseJ U p' q' c :=
    le_csSup hbdd ⟨v, rfl⟩
  rw [volumeAverage_response_eq hc p' q' f' hf' v, hvG] at hv'
  have hGE : ‖G‖ ≤ E := by
    refine le_trans ?_ hE
    rw [le_div_iff₀ hν]
    have h1 := real_inner_le_norm f G
    have h2 : 0 < -(ν / 2) * ‖G‖ ^ 2 + ⟪f, G⟫ := pos_of_mul_pos_right hm hV
    rcases (norm_nonneg G).lt_or_eq with h0 | h0
    · refine le_of_mul_le_mul_right ?_ h0
      nlinarith only [h1, h2]
    · rw [← h0, zero_mul]
      positivity
  have hHE : ‖H‖ ≤ κ * E := hv.trans (mul_le_mul_of_nonneg_left hGE hκ)
  have key : -(ν / 2) * ‖G‖ ^ 2 + ⟪f, G⟫ ≤
      -(ν / 2) * ‖G + H‖ ^ 2 + ⟪f', G + H⟫ +
        (ν / 2 * (2 * κ + κ ^ 2) * E ^ 2 + ‖f' - f‖ * E + ‖f'‖ * κ * E) := by
    have h1 : ⟪G, H⟫ ≤ E * (κ * E) :=
      (real_inner_le_norm G H).trans (mul_le_mul hGE hHE (norm_nonneg _) hE0)
    have h2 : ‖H‖ ^ 2 ≤ (κ * E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hHE 2
    have h3 : -⟪f' - f, G⟫ ≤ ‖f' - f‖ * E :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hGE (norm_nonneg _)))
    have h4 : -⟪f', H⟫ ≤ ‖f'‖ * (κ * E) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hHE (norm_nonneg _)))
    rw [norm_add_sq_real, inner_add_right]
    rw [inner_sub_left] at h3
    have h5 := mul_le_mul_of_nonneg_left (show 2 * ⟪G, H⟫ + ‖H‖ ^ 2 ≤
        (2 * κ + κ ^ 2) * E ^ 2 by nlinarith only [h1, h2]) (show 0 ≤ ν / 2 by positivity)
    linarith only [h3, h4, h5]
  refine (mul_le_mul_of_nonneg_left key hV).trans ?_
  rw [mul_add]
  exact add_le_add hv' le_rfl

private theorem memLp_responseForcing {ν : ℝ} {K : Set (Vec d)} [CompactSpace K]
    (hK : MeasurableSet K) (b : SkewField ν K) (hν : 0 < ν) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) (p q : Vec d) :
    MemLp (responseForcing p q (skewExt b)) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have ha := isUniformlyElliptic_skewExt hν hK b hU
  have h : MemLp (fun x ↦ q - matVecMul (matTranspose (skewExt b x)) p) 2 (volume.restrict U) :=
    MemLp.of_eval fun i ↦ (memLp_const (q i)).sub
      (memLp_finsetSum _ fun j _ ↦ ((ha.1 j i).mono_exponent le_top).mul_const _)
  exact (HilbertVec.ofVecL d).comp_memLp' h

/-- The forcing `q - aᵗp` depends continuously on `(a, p, q)` in `L²(U)`. -/
private theorem tendsto_responseForcing_toLp {U : Set (Vec d)} (hUm : MeasurableSet U)
    [IsFiniteMeasure (volume.restrict U)] {ν : ℝ} [CompactSpace (closure U)]
    (f : SkewField ν (closure U) × Vec d × Vec d → HilbertVectorL2 U)
    (hfae : ∀ w, ∀ᵐ x ∂volume.restrict U,
      f w x = responseForcing w.2.1 w.2.2 (skewExt w.1) x)
    (z : SkewField ν (closure U) × Vec d × Vec d) : Tendsto f (𝓝 z) (𝓝 (f z)) := by
  have hM : ∀ x ∈ closure U, ∀ i j, |skewExt z.1 x i j| ≤ ‖z.1.1‖ := fun x hx i j ↦ by
    simp only [skewExt, dite_eq_left hx]
    exact (norm_le_pi_norm (z.1.1 ⟨x, hx⟩ i) j).trans
      ((norm_le_pi_norm (z.1.1 ⟨x, hx⟩) i).trans (z.1.1.norm_coe_le_norm _))
  set B : SkewField ν (closure U) × Vec d × Vec d → ℝ := fun w ↦
    (d : ℝ) * (‖w.2.2 - z.2.2‖ + d * (dist w.1 z.1 * ‖w.2.1‖) +
      d * (‖z.1.1‖ * ‖w.2.1 - z.2.1‖)) with hB
  have hBc : Continuous B := by
    have h1 : Continuous fun w : SkewField ν (closure U) × Vec d × Vec d ↦ dist w.1 z.1 :=
      continuous_fst.dist continuous_const
    fun_prop
  have hB0 : B z = 0 := by simp [hB]
  have hle : ∀ w, ‖f w - f z‖ ≤
      (volume.restrict U).real Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * B w := by
    intro w
    refine (Lp.norm_le_of_ae_bound (C := B w) (by positivity) ?_).trans_eq (by rfl)
    filter_upwards [Lp.coeFn_sub (f w) (f z), hfae w, hfae z,
      ae_restrict_mem hUm] with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3]
    have hsub : responseForcing w.2.1 w.2.2 (skewExt w.1) x -
          responseForcing z.2.1 z.2.2 (skewExt z.1) x =
        HilbertVec.ofVec ((w.2.2 - matVecMul (matTranspose (skewExt w.1 x)) w.2.1) -
          (z.2.2 - matVecMul (matTranspose (skewExt z.1 x)) z.2.1)) :=
      (map_sub (HilbertVec.ofVecL d) _ _).symm
    rw [hsub]
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    have hx' := subset_closure hx
    have hsplit : w.2.2 - matVecMul (matTranspose (skewExt w.1 x)) w.2.1 -
          (z.2.2 - matVecMul (matTranspose (skewExt z.1 x)) z.2.1) =
        (w.2.2 - z.2.2) -
          matVecMul (matTranspose (skewExt w.1 x - skewExt z.1 x)) w.2.1 -
          matVecMul (matTranspose (skewExt z.1 x)) (w.2.1 - z.2.1) := by
      change w.2.2 - (skewExt w.1 x).transpose.mulVec w.2.1 -
            (z.2.2 - (skewExt z.1 x).transpose.mulVec z.2.1) =
          (w.2.2 - z.2.2) - (skewExt w.1 x - skewExt z.1 x).transpose.mulVec w.2.1 -
            (skewExt z.1 x).transpose.mulVec (w.2.1 - z.2.1)
      rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]
      abel
    have hmv : ∀ (A : Mat d) (δ : ℝ), 0 ≤ δ → (∀ i j, |A i j| ≤ δ) → ∀ v : Vec d,
        ‖matVecMul A v‖ ≤ d * (δ * ‖v‖) := by
      intro A δ hδ hA v
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ * ‖v‖)
        fun j _ ↦ ?_).trans_eq (by simp))
      rw [norm_mul]
      exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hδ
    refine (le_of_eq (congrArg _ hsplit)).trans ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_))
    · exact hmv _ _ dist_nonneg
        (fun i j ↦ abs_skewExt_sub_le w.1 z.1 x j i) _
    · exact hmv _ _ (norm_nonneg _) (fun i j ↦ hM x hx' j i) _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
  have h := (hBc.tendsto z).const_mul
    ((volume.restrict U).real Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹)
  rwa [hB0, mul_zero] at h
/-- **`J` is continuous** in the field (uniform topology) and the two slopes. -/
theorem continuous_responseJ_skewExt [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    [CompactSpace (closure U)] :
    Continuous fun z : SkewField ν (closure U) × Vec d × Vec d ↦
      ResponseJ U z.2.1 z.2.2 (skewExt z.1) := by
  have hbd : Bornology.IsBounded U := hU.isBoundedDomain.isBounded
  have hD : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := ⟨hU.isOpen, hbd, hne⟩
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hbd.measure_lt_top.ne
  have hK : MeasurableSet (closure U) := isClosed_closure.measurableSet
  have hf : ∀ z : SkewField ν (closure U) × Vec d × Vec d,
      MemLp (responseForcing z.2.1 z.2.2 (skewExt z.1)) 2 (volume.restrict U) := fun z ↦
    memLp_responseForcing hK z.1 hν hbd _ _
  set f : SkewField ν (closure U) × Vec d × Vec d → HilbertVectorL2 U :=
    fun z ↦ (hf z).toLp _ with hfdef
  have hfae : ∀ z, ∀ᵐ x ∂volume.restrict U,
      f z x = responseForcing z.2.1 z.2.2 (skewExt z.1) x := fun z ↦ (hf z).coeFn_toLp
  rw [continuous_iff_continuousAt]
  intro z
  have hfc := tendsto_responseForcing_toLp hU.isOpen.measurableSet f hfae z
  set δ : SkewField ν (closure U) × Vec d × Vec d → ℝ := fun w ↦ dist w.1 z.1 with hδ
  set E : SkewField ν (closure U) × Vec d × Vec d → ℝ := fun w ↦
    2 * max ‖f w‖ ‖f z‖ / ν with hEdef
  set Θ : SkewField ν (closure U) × Vec d × Vec d → ℝ := fun w ↦ (volume U).toReal⁻¹ *
    (ν / 2 * (2 * (d * δ w / ν) + (d * δ w / ν) ^ 2) * E w ^ 2 +
      ‖f w - f z‖ * E w + max ‖f w‖ ‖f z‖ * (d * δ w / ν) * E w) with hΘ
  have hΘ0 : Tendsto Θ (𝓝 z) (𝓝 0) := by
    have hδ0 : Tendsto δ (𝓝 z) (𝓝 0) := by
      have h : Continuous δ := continuous_fst.dist continuous_const
      simpa [hδ] using h.tendsto z
    have hκ : Tendsto (fun w ↦ (d : ℝ) * δ w / ν) (𝓝 z) (𝓝 0) := by
      simpa using (hδ0.const_mul (d : ℝ)).div_const ν
    have hmax : Tendsto (fun w ↦ max ‖f w‖ ‖f z‖) (𝓝 z) (𝓝 ‖f z‖) := by
      simpa using hfc.norm.max (tendsto_const_nhds (x := ‖f z‖))
    have hE : Tendsto E (𝓝 z) (𝓝 (2 * ‖f z‖ / ν)) := (hmax.const_mul 2).div_const ν
    have hsub : Tendsto (fun w ↦ ‖f w - f z‖) (𝓝 z) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hfc
    have h := (((((hκ.const_mul 2).add (hκ.pow 2)).const_mul (ν / 2)).mul (hE.pow 2)).add
      (hsub.mul hE) |>.add ((hmax.mul hκ).mul hE)).const_mul (volume U).toReal⁻¹
    simpa using h
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun w ↦ ?_) hΘ0
  have hae := fun w ↦ isUniformlyElliptic_skewExt hν hK w hbd
  have h1 := responseJ_le_add hU hD hν (skewExt_add_swap w.1) (skewExt_add_swap z.1)
    (hae w.1) (hae z.1) (δ := δ w) dist_nonneg
    (fun x _ i j ↦ (abs_sub_comm _ _).le.trans (abs_skewExt_sub_le w.1 z.1 x i j))
    w.2.1 w.2.2 z.2.1 z.2.2 (f w) (f z) (hfae w) (hfae z) (E := E w)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) two_pos.le) hν.le)
  have h2 := responseJ_le_add hU hD hν (skewExt_add_swap z.1) (skewExt_add_swap w.1)
    (hae z.1) (hae w.1) (δ := δ w) dist_nonneg
    (fun x _ i j ↦ abs_skewExt_sub_le w.1 z.1 x i j)
    z.2.1 z.2.2 w.2.1 w.2.2 (f z) (f w) (hfae z) (hfae w) (E := E w)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) two_pos.le) hν.le)
  rw [norm_sub_rev (f z)] at h1
  have hV : 0 ≤ (volume U).toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hE0 : 0 ≤ E w := div_nonneg (mul_nonneg two_pos.le ((norm_nonneg _).trans
    (le_max_left _ _))) hν.le
  have hδ0 : 0 ≤ δ w := dist_nonneg
  have hmono : ∀ F : ℝ, F ≤ max ‖f w‖ ‖f z‖ → (volume U).toReal⁻¹ *
      (ν / 2 * (2 * (d * δ w / ν) + (d * δ w / ν) ^ 2) * E w ^ 2 +
        ‖f w - f z‖ * E w + F * (d * δ w / ν) * E w) ≤ Θ w := fun F hF ↦
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF (by positivity)) hE0)) hV
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h := h2.trans (add_le_add le_rfl (hmono _ (le_max_left _ _)))
    linarith only [h]
  · have h := h1.trans (add_le_add le_rfl (hmono _ (le_max_right _ _)))
    linarith only [h]

/-- **`𝔍` is continuous** in the field (uniform topology). -/
theorem continuous_coarseJ_skewExt [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    [CompactSpace (closure U)] (σ : ℝ) :
    Continuous fun b : SkewField ν (closure U) ↦ coarseJ U (skewExt b) σ := by
  have : LocallyCompactSpace (closure U) := isClosed_closure.locallyCompactSpace
  -- the transposed field
  have htm : ∀ b : SkewField ν (closure U), Continuous fun x i j ↦ b.1 x j i := fun b ↦
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp b.1.continuous)
  let T : SkewField ν (closure U) → SkewField ν (closure U) := fun b ↦
    ⟨⟨fun x i j ↦ b.1 x j i, htm b⟩, fun x i j ↦ by
      have h1 : (1 : Mat d) j i = (1 : Mat d) i j := by
        rw [← Matrix.transpose_apply (1 : Mat d), Matrix.transpose_one]
      exact h1 ▸ b.2 x j i⟩
  have hT : Continuous T := by
    refine Continuous.subtype_mk ?_ _
    let τ : C(Fin d → Fin d → ℝ, Fin d → Fin d → ℝ) :=
      ⟨fun A i j ↦ A j i, continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp (continuous_apply j)⟩
    exact (ContinuousMap.continuous_postcomp τ).comp continuous_subtype_val
  have hadj : ∀ b, adjointCoeffField (skewExt b) = skewExt (T b) := by
    intro b
    funext x
    by_cases hx : x ∈ closure U
    · simp only [adjointCoeffField, skewExt, dite_eq_left hx]
      rfl
    · simp only [adjointCoeffField, skewExt, dite_eq_right hx]
      change (ν • (1 : Mat d)).transpose = _
      rw [Matrix.transpose_smul, Matrix.transpose_one]
  set S : Set (Vec d) := {e | vecNorm e = 1} with hS
  have hSc : IsCompact S := by
    have hvc : Continuous fun e : Vec d ↦ vecNorm e :=
      continuous_norm.comp (PiLp.continuous_toLp 2 _)
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hvc continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun e he ↦ ?_⟩)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    exact (PiLp.norm_apply_le (WithLp.toLp 2 e) i).trans he.le
  have hJ := continuous_responseJ_skewExt hU hne hν
  have h : ∀ b : SkewField ν (closure U), coarseJ U (skewExt b) σ = sSup ((fun e ↦
      max (ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) (skewExt b))
        (ResponseJ U ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) (skewExt (T b)))) '' S) := by
    intro b
    refine congrArg sSup (Set.ext fun m ↦ ?_)
    simp only [coarseJValueSet, hadj, Set.mem_image, Set.mem_ofPred_eq, hS, eq_comm]
  simp only [h]
  refine hSc.continuous_sSup ?_
  have h1 : Continuous fun w : SkewField ν (closure U) × Vec d ↦
      (w.1, (Real.sqrt σ)⁻¹ • w.2, Real.sqrt σ • w.2) := by fun_prop
  have h2 : Continuous fun w : SkewField ν (closure U) × Vec d ↦
      (T w.1, (Real.sqrt σ)⁻¹ • w.2, Real.sqrt σ • w.2) :=
    (hT.comp continuous_fst).prodMk (by fun_prop)
  exact (hJ.comp h1).max (hJ.comp h2)

section Families

variable {Ω : Type*} [MeasurableSpace Ω] [NeZero d] {ν : ℝ} {A : Ω → CoeffField d}

/-- `J(U,p,q;A ω)` is measurable if the values of `A` on `closure U` are. -/
theorem measurable_responseJ_of (hν : 0 < ν) {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ A ω x i j) (p q : Vec d) :
    Measurable fun ω ↦ ResponseJ U p q (A ω) :=
  (stronglyMeasurable_of_continuous_skew hU.isBoundedDomain.isBounded hAc hAs hAm
    (fun a ↦ ResponseJ U p q a)
    (fun _ _ h ↦ responseJ_congr_ae ((ae_restrict_iff' hU.isOpen.measurableSet).2
      (ae_of_all _ fun _ hx ↦ h hx)) p q)
    ((continuous_responseJ_skewExt hU hne hν).comp
      (continuous_id.prodMk (continuous_const (y := (p, q)))))).measurable

/-- `𝔍(U;A ω,σ)` is measurable if the values of `A` on `closure U` are. -/
theorem measurable_coarseJ_of (hν : 0 < ν) {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty)
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure U, ∀ i j, Measurable fun ω ↦ A ω x i j) (σ : ℝ) :
    Measurable fun ω ↦ coarseJ U (A ω) σ :=
  (stronglyMeasurable_of_continuous_skew hU.isBoundedDomain.isBounded hAc hAs hAm
    (fun a ↦ coarseJ U a σ)
    (fun _ _ h ↦ coarseJ_congr_ae ((ae_restrict_iff' hU.isOpen.measurableSet).2
      (ae_of_all _ fun _ hx ↦ h hx)) σ)
    (continuous_coarseJ_skewExt hU hne hν σ)).measurable

/-- `ℰ_s(R(x+□_l);A ω,σ)` is measurable if the values of `A` on the closures of the triadic
subcubes are (`s, σ > 0`). -/
theorem measurable_homogErrorS_of (hν : 0 < ν) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ)
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ n : ℕ, ∀ Q ∈ triadicSubcubes R x l (l - n), ∀ y ∈ closure Q, ∀ i j,
      Measurable fun ω ↦ A ω y i j)
    (ha : ∀ ω, IsUniformlyElliptic (rotCube R x l) (A ω)) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    Measurable fun ω ↦ homogErrorS s R x l (A ω) σ := by
  have hsq : Measurable fun ω ↦ homogErrorS s R x l (A ω) σ ^ 2 := by
    have h : (fun ω ↦ homogErrorS s R x l (A ω) σ ^ 2) = fun ω ↦ ∑' n : ℕ,
        (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * n) *
          sSup ((fun Q ↦ coarseJ Q (A ω) σ) '' triadicSubcubes R x l (l - n)) :=
      funext fun ω ↦ (hasSum_homogErrorS_sq hR (ha ω) hs hσ).tsum_eq.symm
    rw [h]
    refine Measurable.tsum fun n ↦ Measurable.const_mul ?_ _
    set Z := (finite_cellIndex d (l - n) l).toFinset
    set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦
      rotCube R (x + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n) with hQ
    have himage : triadicSubcubes R x l (l - n) = Q '' (cellIndex d (l - n) l) := by
      ext U
      simp only [triadicSubcubes, Set.mem_ofPred_eq, Set.mem_image, hQ, eq_comm]
    have hm : ∀ z ∈ cellIndex d (l - n) l, Measurable fun ω ↦ coarseJ (Q z) (A ω) σ := by
      intro z hz
      refine measurable_coarseJ_of hν (isOpenBoundedConvexDomain_rotCube hR _ _)
        (rotCube_isDomain hR _ _).2.2 hAc hAs (fun y hy i j ↦ ?_) σ
      exact hAm n (Q z) (himage ▸ Set.mem_image_of_mem Q hz) y hy i j
    simp only [himage, Set.image_image]
    exact Measurable.sSup (finite_cellIndex d (l - n) l).countable
      (f := fun z ω ↦ coarseJ (Q z) (A ω) σ) hm
  have h : (fun ω ↦ homogErrorS s R x l (A ω) σ) =
      fun ω ↦ Real.sqrt (homogErrorS s R x l (A ω) σ ^ 2) :=
    funext fun ω ↦ (Real.sqrt_sq (homogErrorS_nonneg hs ..)).symm
  rw [h]
  exact hsq.sqrt

end Families

end AnomalousScaling
