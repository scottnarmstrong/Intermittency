module

public import AnomalousScaling.Ext.Statements.FractionalMorrey
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AnomalousScaling.Ext.Statements.SeminormAdditivity
import Homogenization.Sobolev.Fractional.EuclideanWspNegativeLocalization
import Homogenization.Sobolev.Fractional.GagliardoLeBesov

/-!
# Subadditivity of `‖·‖_{W^{-s,p}}` over the subcubes

Display (C.11) of ABK26 on the printed ranges `s ∈ (0, 1]` and `p ∈ [1, ∞)`, for scalar functions
`g ∈ L^p`, with the endpoints `s = 1` and `p = 1`.

* `sobolevTestENorm Q s q` is the full normalized norm `‖·‖_{W^{s,q}(Q)}` of ABK26, Section 1, with
  its four cases (`s < 1` or `s = 1`, `q < ∞` or `q = ∞`), and `negSobolevENorm Q s q` is the dual
  norm, a supremum over smooth functions in the open cube. For `g ∈ L^p` and `1/p + 1/q = 1` every
  pairing in the supremum is the integral of an integrable function.
* The estimate holds with the constant `3^{s(m-n)}`; the printed factor `2 d^{(d+sp')/(2p')} ≥ 1` is
  not needed.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The Hölder seminorm `[f]_{C^{0,s}}` on the open cube. -/
@[expose] noncomputable def holderESeminorm (Q : TriadicCube d) (s : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ openCubeSet Q, ⨆ y ∈ openCubeSet Q,
    ‖f x - f y‖ₑ * ENNReal.ofReal (euclideanDist x y) ^ (-s)

/-- The length `|∇f|` of the classical gradient. -/
@[expose] noncomputable def gradLength (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  vecNorm fun i ↦ fderiv ℝ f x (basisVec i)

/-- The full normalized norm `‖f‖_{W^{s,q}(Q)}` of ABK26 for a smooth function, `s ∈ (0, 1]` and
`q ∈ [1, ∞]`; `|Q|^{-s/d}` is the power `-s` of the side. -/
@[expose] noncomputable def sobolevTestENorm (Q : TriadicCube d) (s : ℝ) (q : ℝ≥0∞)
    (f : Vec d → ℝ) : ℝ≥0∞ :=
  if s = 1 then
    if q = ∞ then
      eLpNorm (gradLength f) ∞ (normalizedCubeMeasure Q) +
        ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) * eLpNorm f ∞ (normalizedCubeMeasure Q)
    else
      (eLpNorm (gradLength f) q (normalizedCubeMeasure Q) ^ q.toReal +
        (ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) *
          eLpNorm f q (normalizedCubeMeasure Q)) ^ q.toReal) ^ (1 / q.toReal)
  else
    if q = ∞ then
      holderESeminorm Q s f +
        ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) * eLpNorm f ∞ (normalizedCubeMeasure Q)
    else
      fractionalESeminorm Q s q.toReal f +
        ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) * eLpNorm f q (normalizedCubeMeasure Q)

/-- The dual norm `‖g‖_{W^{-s,p}(Q)}` of ABK26, where `q = p'` is the conjugate exponent: the
supremum of `|⨍_Q g f|` over the functions `f`, smooth in the open cube, with
`‖f‖_{W^{s,q}(Q)} ≤ 1`. -/
@[expose] noncomputable def negSobolevENorm (Q : TriadicCube d) (s : ℝ) (q : ℝ≥0∞)
    (g : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ (f : Vec d → ℝ) (_ : ContDiffOn ℝ (⊤ : ℕ∞) f (openCubeSet Q))
    (_ : sobolevTestENorm Q s q f ≤ 1), ‖∫ x, g x * f x ∂normalizedCubeMeasure Q‖ₑ

/-! ### The test norms -/

private theorem ofReal_side_rpow {Q R : TriadicCube d} {j : ℕ} (hR : R ∈ descendantsAtDepth Q j)
    (s : ℝ) : ENNReal.ofReal (cubeScaleFactor R ^ (-s)) =
      ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) * ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) := by
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  rw [← ENNReal.ofReal_mul (by positivity), cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hR,
    Real.div_rpow hQ.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3 ^ j),
    div_inv_eq_mul, mul_comm]

private theorem one_le_factor (j : ℕ) {s : ℝ} (hs : 0 < s) :
    1 ≤ ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) :=
  ENNReal.one_le_ofReal.2 (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hs.le)

section Smooth

variable {Q : TriadicCube d} {f : Vec d → ℝ}

private theorem aestronglyMeasurable_smooth (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (openCubeSet Q)) :
    AEStronglyMeasurable f (volume.restrict (cubeSet Q)) := by
  rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  exact hf.continuousOn.aestronglyMeasurable (measurableSet_openCubeSet Q)

private theorem aestronglyMeasurable_gradLength
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (openCubeSet Q)) :
    AEStronglyMeasurable (gradLength f) (volume.restrict (cubeSet Q)) := by
  rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_openCubeSet Q)
  have h : ContinuousOn (fderiv ℝ f) (openCubeSet Q) :=
    hf.continuousOn_fderiv_of_isOpen (isOpen_openCubeSet Q) (by simp)
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous.norm).comp_continuousOn
    (continuousOn_pi.2 fun i ↦ h.clm_apply continuousOn_const)

end Smooth

private theorem ae_descendant {Q R : TriadicCube d} {j : ℕ} (hR : R ∈ descendantsAtDepth Q j) :
    normalizedCubeMeasure R ≪ normalizedCubeMeasure Q := by
  have hv : ENNReal.ofReal (cubeVolume Q)⁻¹ ≠ 0 := by
    simpa using cubeVolume_pos Q
  exact (Measure.smul_absolutelyContinuous).trans
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (cubeSet_subset_of_mem_descendantsAtDepth hR) le_rfl)).trans
      (Measure.absolutelyContinuous_smul hv))

/-- The test norms of the subcubes, `q = ∞`. -/
private theorem sobolevTestENorm_top_le {Q R : TriadicCube d} {j : ℕ}
    (hR : R ∈ descendantsAtDepth Q j) {s : ℝ} (hs : 0 < s) (f : Vec d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (cubeSet Q)))
    (hf' : AEStronglyMeasurable (gradLength f) (volume.restrict (cubeSet Q))) :
    sobolevTestENorm R s ∞ f ≤
      ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) * sobolevTestENorm Q s ∞ f := by
  have hK := one_le_factor j hs
  have hess : ∀ {h : Vec d → ℝ}, AEStronglyMeasurable h (volume.restrict (cubeSet Q)) →
      eLpNorm h ∞ (normalizedCubeMeasure R) ≤ eLpNorm h ∞ (normalizedCubeMeasure Q) := by
    intro h hh
    rw [eLpNorm_exponent_top (aestronglyMeasurable_descendant hR hh),
      eLpNorm_exponent_top (show AEStronglyMeasurable h (normalizedCubeMeasure Q) from
        hh.smul_measure _)]
    exact eLpNormEssSup_mono_measure _ (ae_descendant hR)
  have hhol : holderESeminorm R s f ≤ holderESeminorm Q s f := by
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hR
    exact iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
      le_iSup₂_of_le x (hsub hx) (le_iSup₂_of_le y (hsub hy) le_rfl)
  unfold sobolevTestENorm
  simp only [↓reduceIte, ofReal_side_rpow hR s]
  split_ifs
  · rw [mul_add, mul_assoc]
    exact add_le_add ((hess hf').trans (le_mul_of_one_le_left' hK))
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hess hf)))
  · rw [mul_add, mul_assoc]
    exact add_le_add (hhol.trans (le_mul_of_one_le_left' hK))
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hess hf)))

/-- The test norms of the subcubes, `q < ∞`. -/
private theorem average_sobolevTestENorm_le (Q : TriadicCube d) (j : ℕ) {s : ℝ} (hs : 0 < s)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ∞) (f : Vec d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (cubeSet Q)))
    (hf' : AEStronglyMeasurable (gradLength f) (volume.restrict (cubeSet Q))) :
    descendantsENNAverage Q j (fun R ↦ sobolevTestENorm R s q f ^ q.toReal) ^ (1 / q.toReal) ≤
      ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) * sobolevTestENorm Q s q f := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq hq1
  have hr : 0 < q.toReal := by linarith
  have hr' : 0 ≤ 1 / q.toReal := by positivity
  set K := ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) with hKdef
  have hK : 1 ≤ K := one_le_factor j hs
  set l := ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) with hl
  have hflat : descendantsENNAverage Q j (fun R ↦ (ENNReal.ofReal (cubeScaleFactor R ^ (-s)) *
      eLpNorm f q (normalizedCubeMeasure R)) ^ q.toReal) =
        (K * (l * eLpNorm f q (normalizedCubeMeasure Q))) ^ q.toReal := by
    rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ← descendantsENNAverage_eLpNorm_rpow Q j hq0 hq hf, ← descendantsENNAverage_mul_left]
    have hR : ∀ R ∈ descendantsAtDepth Q j, (ENNReal.ofReal (cubeScaleFactor R ^ (-s)) *
        eLpNorm f q (normalizedCubeMeasure R)) ^ q.toReal =
          (K * l) ^ q.toReal * eLpNorm f q (normalizedCubeMeasure R) ^ q.toReal := fun R hR ↦ by
      rw [ofReal_side_rpow hR s, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    exact le_antisymm (descendantsENNAverage_mono fun R h ↦ (hR R h).le)
      (descendantsENNAverage_mono fun R h ↦ (hR R h).ge)
  unfold sobolevTestENorm
  simp only [hq, ↓reduceIte]
  split_ifs
  · simp only [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
    rw [descendantsENNAverage_add, hflat, descendantsENNAverage_eLpNorm_rpow Q j hq0 hq hf',
      ENNReal.mul_rpow_of_nonneg K _ hr.le]
    calc _ ≤ (K ^ q.toReal * (eLpNorm (gradLength f) q (normalizedCubeMeasure Q) ^ q.toReal +
          (l * eLpNorm f q (normalizedCubeMeasure Q)) ^ q.toReal)) ^ (1 / q.toReal) := by
          rw [mul_add]
          gcongr
          exact le_mul_of_one_le_left' (ENNReal.one_le_rpow hK hr)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr', ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne',
            ENNReal.rpow_one]
  · refine (descendantsENNAverage_minkowski Q j hr1 _ _).trans ?_
    rw [hflat, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one, mul_add]
    gcongr
    refine (ENNReal.rpow_le_rpow
      (descendantsENNAverage_fractionalESeminorm_rpow_le Q j s hr f) hr').trans ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    exact le_mul_of_one_le_left' hK

/-- The flat part of the test norm. -/
private theorem flat_le_sobolevTestENorm (Q : TriadicCube d) (s : ℝ) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (f : Vec d → ℝ) :
    ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) * eLpNorm f q (normalizedCubeMeasure Q) ≤
      sobolevTestENorm Q s q f := by
  unfold sobolevTestENorm
  split_ifs with h1 h2 h2
  · rw [h2]
    exact le_add_self
  · have hr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' h2
    calc _ = ((ENNReal.ofReal (cubeScaleFactor Q ^ (-s)) *
          eLpNorm f q (normalizedCubeMeasure Q)) ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow le_add_self (by positivity)
  · rw [h2]
    exact le_add_self
  · exact le_add_self

private theorem eLpNorm_ne_top_of_test (Q : TriadicCube d) (s : ℝ) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    {f : Vec d → ℝ} (h : sobolevTestENorm Q s q f ≠ ∞) :
    eLpNorm f q (normalizedCubeMeasure Q) ≠ ∞ := by
  intro htop
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  have := flat_le_sobolevTestENorm Q s hq1 f
  rw [htop, ENNReal.mul_top (by simpa using Real.rpow_pos_of_pos hQ _)] at this
  exact h (top_le_iff.1 this)

/-- Homogeneity of the test norm. -/
private theorem sobolevTestENorm_const_mul_le (Q : TriadicCube d) (s : ℝ) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) {f : Vec d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (openCubeSet Q)) (c : ℝ) :
    sobolevTestENorm Q s q (fun x ↦ c * f x) ≤ ‖c‖ₑ * sobolevTestENorm Q s q f := by
  have hval : ∀ q, eLpNorm (fun x ↦ c * f x) q (normalizedCubeMeasure Q) =
      ‖c‖ₑ * eLpNorm f q (normalizedCubeMeasure Q) := fun q ↦ eLpNorm_const_smul c f q _
  have hgrad : ∀ q, eLpNorm (gradLength fun x ↦ c * f x) q (normalizedCubeMeasure Q) =
      ‖c‖ₑ * eLpNorm (gradLength f) q (normalizedCubeMeasure Q) := by
    intro q
    rw [← enorm_norm c, ← eLpNorm_const_smul ‖c‖ (gradLength f)]
    refine eLpNorm_congr_ae ?_
    have hae : ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ openCubeSet Q := by
      refine Measure.ae_smul_measure ?_ _
      rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact ae_restrict_mem (measurableSet_openCubeSet Q)
    filter_upwards [hae] with x hx
    have hdiff : DifferentiableAt ℝ f x :=
      (hf.contDiffAt ((isOpen_openCubeSet Q).mem_nhds hx)).differentiableAt (by simp)
    have hv : (fun i ↦ fderiv ℝ (fun x ↦ c * f x) x (basisVec i)) =
        c • fun i ↦ fderiv ℝ f x (basisVec i) := by
      rw [fderiv_const_mul hdiff c]
      rfl
    simp only [gradLength, Pi.smul_apply, smul_eq_mul]
    rw [hv]
    exact norm_smul c (WithLp.toLp 2 (fun i ↦ fderiv ℝ f x (basisVec i)) :
      EuclideanSpace ℝ (Fin d))
  unfold sobolevTestENorm
  split_ifs with h1 h2 h2
  · rw [hval, hgrad]
    exact le_of_eq (by ring)
  · have hr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' h2
    rw [hval, hgrad, mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      ENNReal.mul_rpow_of_nonneg ‖c‖ₑ _ hr.le, ← mul_add,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  · rw [hval, mul_add, mul_left_comm]
    gcongr
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    rw [← mul_sub, enorm_mul, mul_assoc]
    gcongr
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  · have hr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' h2
    rw [hval, mul_add, mul_left_comm]
    gcongr
    refine le_of_eq ?_
    simp only [fractionalESeminorm, ← mul_sub, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
      mul_assoc]
    rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- The pairing is at most the product of the dual norm and the test norm. -/
private theorem enorm_pairing_le (Q : TriadicCube d) (s : ℝ) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (g : Vec d → ℝ) {f : Vec d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (openCubeSet Q))
    (hfin : sobolevTestENorm Q s q f ≠ ∞) :
    ‖∫ x, g x * f x ∂normalizedCubeMeasure Q‖ₑ ≤
      negSobolevENorm Q s q g * sobolevTestENorm Q s q f := by
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  rcases eq_or_ne (sobolevTestENorm Q s q f) 0 with h0 | h0
  · have hflat := flat_le_sobolevTestENorm Q s hq1 f
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hflat
    have hz : eLpNorm f q (normalizedCubeMeasure Q) = 0 := hflat.resolve_left (by
      simpa using Real.rpow_pos_of_pos hQ _)
    have hae := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq1).ne').1 hz
    rw [integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx]), enorm_zero]
    exact bot_le
  · set T := sobolevTestENorm Q s q f
    have hT : 0 < T.toReal := ENNReal.toReal_pos h0 hfin
    have hc : ‖T.toReal⁻¹‖ₑ = T⁻¹ := by
      rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hT,
        ENNReal.ofReal_toReal hfin]
    have hle : ‖∫ x, g x * (T.toReal⁻¹ * f x) ∂normalizedCubeMeasure Q‖ₑ ≤
        negSobolevENorm Q s q g := by
      refine le_iSup₂_of_le (fun x ↦ T.toReal⁻¹ * f x) (contDiffOn_const.mul hf)
        (le_iSup_of_le ?_ le_rfl)
      refine (sobolevTestENorm_const_mul_le Q s hq1 hf _).trans ?_
      rw [hc]
      exact (ENNReal.inv_mul_cancel h0 hfin).le
    have hpull : ∫ x, g x * (T.toReal⁻¹ * f x) ∂normalizedCubeMeasure Q =
        T.toReal⁻¹ * ∫ x, g x * f x ∂normalizedCubeMeasure Q := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hpull, enorm_mul, hc] at hle
    calc _ = T⁻¹ * ‖∫ x, g x * f x ∂normalizedCubeMeasure Q‖ₑ * T := by
          rw [mul_right_comm, ENNReal.inv_mul_cancel h0 hfin, one_mul]
      _ ≤ _ := by gcongr

/-- **ABK26, (C.11)**, for `s ∈ (0, 1]`, `p ∈ [1, ∞)`, `q = p'` and `g ∈ L^p(Q)`, with the better
constant `3^{sj}`, `j = m - n`:
`‖g‖_{W^{-s,p}(Q)} ≤ 3^{s(m-n)} (⨍_R ‖g‖_{W^{-s,p}(R)}^p)^{1/p}`. -/
theorem negSobolevENorm_le_descendantsENNAverage (Q : TriadicCube d) (j : ℕ) {s p : ℝ}
    (hs : 0 < s) (_hs1 : s ≤ 1) (hp : 1 ≤ p) {q : ℝ≥0∞}
    (hpq : ENNReal.HolderConjugate (ENNReal.ofReal p) q) {g : Vec d → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (normalizedCubeMeasure Q)) :
    negSobolevENorm Q s q g ≤ ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) *
      descendantsENNAverage Q j (fun R ↦ negSobolevENorm R s q g ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q (ENNReal.ofReal p)
  set K := ENNReal.ofReal (((3 : ℝ) ^ j) ^ s) with hK
  have hKtop : K ≠ ∞ := ENNReal.ofReal_ne_top
  refine iSup₂_le fun f hf ↦ iSup_le fun hf1 ↦ ?_
  have hm := aestronglyMeasurable_smooth hf
  have hm' := aestronglyMeasurable_gradLength hf
  have hfR : ∀ R ∈ descendantsAtDepth Q j, ContDiffOn ℝ (⊤ : ℕ∞) f (openCubeSet R) :=
    fun R hR ↦ hf.mono (openCubeSet_subset_of_mem_descendantsAtDepth hR)
  have hfq : MemLp f q (normalizedCubeMeasure Q) :=
    (eLpNorm_ne_top_of_test Q s hq1 (ne_top_of_le_ne_top ENNReal.one_ne_top hf1)).lt_top
  have hint : IntegrableOn (fun x ↦ g x * f x) (cubeSet Q) :=
    integrableOn_of_integrable_normalizedCubeMeasure Q (hg.integrable_mul hfq)
  have hsplit : ‖∫ x, g x * f x ∂normalizedCubeMeasure Q‖ₑ ≤
      descendantsENNAverage Q j fun R ↦ ‖∫ x, g x * f x ∂normalizedCubeMeasure R‖ₑ := by
    have h := negativeLocalization_descendantsAverage_abs_le Q j
      fun R ↦ cubeAverage R fun x ↦ g x * f x
    rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _ hint] at h
    simpa only [cubeAverage_eq_integral_normalizedCubeMeasure, ← Real.enorm_eq_ofReal_abs] using h
  have hpair : (∀ R ∈ descendantsAtDepth Q j, sobolevTestENorm R s q f ≠ ∞) →
      ‖∫ x, g x * f x ∂normalizedCubeMeasure Q‖ₑ ≤
        descendantsENNAverage Q j fun R ↦ negSobolevENorm R s q g * sobolevTestENorm R s q f :=
    fun h ↦ hsplit.trans (descendantsENNAverage_mono fun R hR ↦
      enorm_pairing_le R s hq1 g (hfR R hR) (h R hR))
  rcases hp.eq_or_lt with rfl | hp1
  · obtain rfl : q = ∞ := by
      rw [ENNReal.ofReal_one] at hpq
      exact (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    have hT : ∀ R ∈ descendantsAtDepth Q j, sobolevTestENorm R s ∞ f ≤ K := fun R hR ↦
      (sobolevTestENorm_top_le hR hs f hm hm').trans (mul_le_of_le_one_right' hf1)
    refine (hpair fun R hR ↦ ne_top_of_le_ne_top hKtop (hT R hR)).trans ?_
    simp only [ENNReal.rpow_one, div_one]
    rw [← descendantsENNAverage_mul_left]
    refine descendantsENNAverage_mono fun R hR ↦ ?_
    rw [mul_comm]
    gcongr
    exact hT R hR
  · have hq : q ≠ ∞ := by
      rintro rfl
      have h1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ (ENNReal.ofReal p)).1 rfl
      rw [ENNReal.ofReal_eq_one] at h1
      exact hp1.ne' h1
    have hr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq
    have hreal : p.HolderConjugate q.toReal := by
      have := ENNReal.HolderConjugate.toReal (p := ENNReal.ofReal p) (q := q)
        (by rwa [ENNReal.toReal_ofReal hp0.le])
      rwa [ENNReal.toReal_ofReal hp0.le] at this
    have hT := (average_sobolevTestENorm_le Q j hs hq1 hq f hm hm').trans
      (mul_le_of_le_one_right' hf1)
    have havg : descendantsENNAverage Q j (fun R ↦ sobolevTestENorm R s q f ^ q.toReal) ≠ ∞ := by
      intro h
      rw [h, ENNReal.top_rpow_of_pos (by positivity)] at hT
      exact hKtop (top_le_iff.1 hT)
    refine (hpair fun R hR h ↦ ne_top_of_descendantsENNAverage_ne_top havg hR
      (by rw [h, ENNReal.top_rpow_of_pos hr])).trans
        ((descendantsENNAverage_holder Q j hreal _ _).trans ?_)
    rw [mul_comm]
    gcongr

end AnomalousScaling
