module

public import AnomalousScaling.Weighted.Defs.Continuity
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Homogeneity
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy
import Mathlib.Analysis.MeanInequalities

/-!
# The affine decomposition on a window

AZ Lemma `l.wt.affine` (`sections/08-weighted.tex:258-272`): with `ξ = ∇ℓ(u, W_v)`,
`𝒞_v(∇u)^{1/p} ≤ min{|ξ|,t} S°_v^{1/p}`
`+ ((|ξ|-t)_+ (12^{-1/2} + χ_v) + E(u,W_v) + |ξ| χ_v + C_δ δ_l(W_v;g)) S*_v^{1/p}`.

All three affine solutions of the proof are multiples of the one solution `Φ` with the slope
`ξ/|ξ|`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (coordBox)
open scoped ENNReal Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- `‖ℓ_ξ - ℓ_ξ(Rx)‖_{L̲²(R(x+□_l))} ≤ 12^{-1/2} 3^l |ξ|`. -/
private theorem wtAffine_normalizedL2On_linear (V : Window d) (ξ : Vec d) :
    normalizedL2On V.carrier
        (fun y ↦ vecDot ξ y - vecDot ξ (matVecMul (V.rot : Mat d) V.centre)) ≤
      (√12)⁻¹ * (3 : ℝ) ^ V.scale * vecNorm ξ := by
  set η := matVecMul (matTranspose (V.rot : Mat d)) ξ with hη
  have h3 : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
  have hbox : openCubeSet (originCube d V.scale) =
      coordBox (fun _ ↦ -((3 : ℝ) ^ V.scale / 2)) fun _ ↦ (3 : ℝ) ^ V.scale / 2 := by
    ext x
    rw [mem_openCubeSet_originCube_iff,
      Algsuperdiff.Section4.Provider.ExcessDecay.mem_coordBox_iff]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
  have hpull : ∀ z, vecDot ξ (matVecMul (V.rot : Mat d) (z + V.centre)) -
      vecDot ξ (matVecMul (V.rot : Mat d) V.centre) = affineEval 0 η z := fun z ↦ by
    rw [affineEval, zero_add, show matVecMul (V.rot : Mat d) (z + V.centre) =
        matVecMul (V.rot : Mat d) z + matVecMul (V.rot : Mat d) V.centre from
        Matrix.mulVec_add _ _ _,
      show ∀ v w, vecDot ξ (v + w) = vecDot ξ v + vecDot ξ w from dotProduct_add ξ,
      add_sub_cancel_right, ← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem V.rot.2) ξ,
      matVecMul_transpose_matVecMul V.rot.2, ← hη]
  have h : normalizedL2On V.carrier
      (fun y ↦ vecDot ξ y - vecDot ξ (matVecMul (V.rot : Mat d) V.centre)) =
        normalizedL2On (openCubeSet (originCube d V.scale)) (affineEval 0 η) := by
    have hpre := preimage_rigid_rotCube V.rot.2 V.centre 0 V.scale
    rw [add_zero, cube_zero_eq] at hpre
    have hav := volumeAverage_comp_rigid V.rot.2 V.centre V.carrier
      fun y ↦ (vecDot ξ y - vecDot ξ (matVecMul (V.rot : Mat d) V.centre)) ^ 2
    rw [show V.carrier = rotCube (V.rot : Mat d) V.centre V.scale from rfl, hpre] at hav
    simp only [hpull] at hav
    exact congrArg Real.sqrt hav.symm
  have hnorm : vecNorm η = vecNorm ξ :=
    vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem V.rot.2) ξ
  rw [h, hbox, Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_coordBox_affineEval
    (fun _ ↦ by linarith only [h3])]
  have hc : affineEval 0 η (Algsuperdiff.Section4.Provider.ExcessDecay.boxCenter
      (fun _ ↦ -((3 : ℝ) ^ V.scale / 2)) fun _ ↦ (3 : ℝ) ^ V.scale / 2) = 0 := by
    rw [affineEval, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Algsuperdiff.Section4.Provider.ExcessDecay.boxCenter_apply]
    ring
  have hsum : (0 : ℝ) ^ 2 + ∑ i, η i ^ 2 *
      (((3 : ℝ) ^ V.scale / 2 - -((3 : ℝ) ^ V.scale / 2)) ^ 2 / 12) =
        ((3 : ℝ) ^ V.scale * vecNorm η) ^ 2 / 12 := by
    rw [mul_pow, vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot, Finset.mul_sum, Finset.sum_div,
      zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hc, hsum, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg h3.le (vecNorm_nonneg _)), hnorm]
  exact le_of_eq (by ring)

/-- `(u - a Φ, g) ∈ 𝒜_V(a)` if `(u, g) ∈ 𝒜_V(a)` and `Φ` solves the equation without forcing. -/
private theorem wtAffine_admissible_sub {V : Window d} {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) {u Φ : H1Function V.carrier} {g : Vec d → Vec d}
    (hu : IsAdmissiblePair V a u g)
    (hΦ : IsDivFormWeakSolutionOn a V.carrier Φ (fun _ ↦ 0)) (s : ℝ) :
    IsAdmissiblePair V a (u - s • Φ) g := by
  refine ⟨hu.1, fun φ ↦ ?_⟩
  have hint : ∀ w : H1Function V.carrier, Integrable
      (fun y ↦ vecDot (matVecMul (a y) (w.grad y)) (φ.toH1Function.grad y))
      (volume.restrict V.carrier) := fun w ↦ by
    refine integrable_finsetSum _ fun i _ ↦
      MemLp.integrable_mul (p := 2) (q := 2) ?_ (φ.toH1Function.gradMemL2 i)
    exact memLp_finsetSum _ fun j _ ↦ (ha.1 i j).fun_mul (w.gradMemL2 j)
  have hpt : ∀ y, vecDot (matVecMul (a y) ((u - s • Φ).grad y)) (φ.toH1Function.grad y) =
      vecDot (matVecMul (a y) (u.grad y)) (φ.toH1Function.grad y) -
        s * vecDot (matVecMul (a y) (Φ.grad y)) (φ.toH1Function.grad y) := fun y ↦ by
    change dotProduct ((a y).mulVec ((u - s • Φ).grad y)) _ = _
    rw [show (u - s • Φ).grad y = u.grad y - s • Φ.grad y by
        rw [H1Function.sub_grad]
        rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct]
    rfl
  have h0 : ∫ y in V.carrier,
      vecDot (matVecMul (a y) (Φ.grad y)) (φ.toH1Function.grad y) = 0 := by
    rw [hΦ φ]
    simp [vecDot]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (hint u) ((hint Φ).const_mul s), integral_const_mul, h0, mul_zero, sub_zero]
  exact hu.2 φ

/-- Minkowski's inequality for `𝒞_V^{1/p}`. -/
private theorem wtAffine_cellMoment_add_le {n : ℤ} {V : Window d} (hn : n + 2 ≤ V.scale)
    (e' : Vec d) {p : ℝ} (hp : 1 ≤ p) (u v : H1Function V.carrier) :
    windowCellMoment n e' p V (u + v).grad ^ (1 / p) ≤
      windowCellMoment n e' p V u.grad ^ (1 / p) +
        windowCellMoment n e' p V v.grad ^ (1 / p) := by
  have hfin := finite_cellIndex_window (d := d) (show n ≤ V.scale - 2 by lia)
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 (isDomain_window V).2.1.measure_lt_top.ne
  set Q : (Fin d → ℤ) → Set (Vec d) := fun z ↦
    rotCube (V.rot : Mat d) (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n with hQ
  set A : (Vec d → Vec d) → (Fin d → ℤ) → ℝ := fun G z ↦
    vecDot (matVecMul (V.rot : Mat d) e') (volumeAverageVec (Q z) G) with hA
  have hadd : ∀ z ∈ cellIndex d n (V.scale - 2), A (u + v).grad z = A u.grad z + A v.grad z := by
    intro z hz
    have hint : ∀ (w : H1Function V.carrier) (i : Fin d),
        Integrable (fun y ↦ w.grad y i) (volume.restrict (Q z)) := fun w i ↦
      ((w.gradMemL2 i).integrable one_le_two).mono_measure
        (Measure.restrict_mono (cell_subset_carrier hn hz) le_rfl)
    have havg : volumeAverageVec (Q z) (u + v).grad =
        volumeAverageVec (Q z) u.grad + volumeAverageVec (Q z) v.grad := by
      funext i
      change volumeAverage (Q z) (fun y ↦ u.grad y i + v.grad y i) =
        volumeAverage (Q z) (fun y ↦ u.grad y i) + volumeAverage (Q z) fun y ↦ v.grad y i
      simp only [volumeAverage, integral_add (hint u i) (hint v i), mul_add]
    simp only [hA, havg]
    exact dotProduct_add _ _ _
  have hsum : ∀ G : Vec d → Vec d, windowCellMoment n e' p V G ^ (1 / p) =
      (∑ z ∈ hfin.toFinset, |A G z| ^ p) ^ (1 / p) /
        ((cellIndex d n (V.scale - 2)).ncard : ℝ) ^ (1 / p) := fun G ↦ by
    rw [windowCellMoment, finsum_mem_eq_finite_toFinset_sum _ hfin,
      Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Nat.cast_nonneg _)]
  rw [hsum, hsum, hsum, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hadd z (hfin.mem_toFinset.1 hz)]]
  exact Real.Lp_add_le _ _ _ hp

/-- The splitting of a solution in the proof of `l.wt.affine`: with `ξ = ∇ℓ(u, W_v)`,
`u = min{|ξ|,t} Φ + ũ`, where `Φ` is the affine solution of a unit slope and the pair `(ũ, g)` is
admissible, of normalized size at most
`(|ξ|-t)_+ (12^{-1/2} + χ_v) + E(u,W_v) + |ξ| χ_v + C_δ δ_l(W_v;g)`. -/
theorem exists_affine_splitting [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {V : Window d}
    {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) {u : H1Function V.carrier}
    {g : Vec d → Vec d} (hu : IsAdmissiblePair V a u g) {c : ℝ} {ξ : Vec d}
    (hmin : IsAffineMinimizer V.carrier u.toFun c ξ) (t : ℝ) :
    ∃ (eh : Vec d) (Φ v : H1Function V.carrier), vecNorm eh = 1 ∧
      Φ.toFun =ᵐ[volume.restrict V.carrier] (fun x ↦ vecDot eh x +
        ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier (isDomain_window V) a ha eh 0) x) ∧
      Φ.grad =ᵐ[volume.restrict V.carrier]
        solutionGrad V.carrier (isDomain_window V) a ha eh 0 ∧
      v = u - min (vecNorm ξ) t • Φ ∧ IsAdmissiblePair V a v g ∧
      normalizedSize σbar Cδ V.scale V.carrier v.toFun g ≤
        ENNReal.ofReal (max (vecNorm ξ - t) 0) *
              (ENNReal.ofReal (√12)⁻¹ + defectObservable V a) +
            ENNReal.ofReal (affineExcess V.carrier u.toFun) +
            ENNReal.ofReal (vecNorm ξ) * defectObservable V a +
            ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier g := by
  have hdom := isDomain_window V
  have hconv : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  have hvol : 0 < (volume V.carrier).toReal := ENNReal.toReal_pos
    (hdom.1.measure_pos volume hdom.2.2).ne' hdom.2.1.measure_lt_top.ne
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-V.scale) := zpow_pos three_pos _
  -- the unit slope `ê` of `ξ`
  set N := vecNorm ξ with hN
  have hN0 : 0 ≤ N := vecNorm_nonneg _
  obtain ⟨eh, heh, hξ⟩ : ∃ eh : Vec d, vecNorm eh = 1 ∧ ξ = N • eh := by
    have hsmul : ∀ (s : ℝ) (v : Vec d), vecNorm (s • v) = |s| * vecNorm v := fun s v ↦ by
      simp only [vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    rcases eq_or_ne N 0 with h0 | h0
    · refine ⟨Pi.single 0 1, ?_, ?_⟩
      · rw [vecNorm, PiLp.toLp_single, PiLp.norm_single, norm_one]
      · have : WithLp.toLp 2 ξ = 0 := norm_eq_zero.1 h0
        rw [h0, zero_smul]
        exact (WithLp.toLp_eq_zero 2).1 this
    · refine ⟨N⁻¹ • ξ, ?_, (smul_inv_smul₀ h0 _).symm⟩
      rw [hsmul, abs_of_nonneg (inv_nonneg.2 hN0), ← hN, inv_mul_cancel₀ h0]
  -- the affine solution `Φ = F(W_V, ê, 0; a)`
  set w := ZeroTraceSobolev.toL2 (solutionZeroTrace V.carrier hdom a ha eh 0) with hw
  obtain ⟨Φ, -, hΦfun, hΦgrad, hΦsol⟩ := exists_h1_of_isWeakSolution hconv
    ((eq_solution_iff _ hdom a ha eh 0 _).1 rfl)
  have hΦ0 : IsDivFormWeakSolutionOn a V.carrier Φ (fun _ ↦ 0) := fun φ ↦ by
    refine (hΦsol φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V.carrier)] with x hx
    rw [hx, Pi.zero_apply]
  set a₁ := min N t with ha₁
  set a₂ := max (N - t) 0 with ha₂
  have ha₂0 : 0 ≤ a₂ := le_max_right _ _
  have h12 : a₁ + a₂ = N := by
    rcases le_total N t with h | h
    · rw [ha₁, ha₂, min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
    · rw [ha₁, ha₂, min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  set v : H1Function V.carrier := u - a₁ • Φ with hv
  have hvadm : IsAdmissiblePair V a v g := wtAffine_admissible_sub ha hu hΦ0 a₁
  -- the oscillation of `ũ = u - a₁ Φ`
  set m := vecDot eh (matVecMul (V.rot : Mat d) V.centre) with hm
  set χ := (3 : ℝ) ^ (-V.scale) * normalizedL2On V.carrier w with hχdef
  have hχ : ENNReal.ofReal χ ≤ defectObservable V a := by
    rw [defectObservable_eq ha]
    exact le_iSup₂_of_le eh heh le_rfl
  have hχ0 : 0 ≤ χ := mul_nonneg h3.le (normalizedL2On_nonneg _ _)
  set E := affineExcess V.carrier u.toFun with hE
  have hE0 : 0 ≤ E := affineExcess_nonneg _ _
  have hosc : cubeOscillation V.carrier V.scale v.toFun ≤
      a₂ * ((√12)⁻¹ + χ) + E + N * χ := by
    have hlin : ∀ (ζ : Vec d) (k : ℝ),
        MemLp (fun y ↦ vecDot ζ y - k) 2 (volume.restrict V.carrier) := fun ζ k ↦ by
      have hc : Continuous fun y : Vec d ↦ vecDot ζ y - k :=
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).sub
          continuous_const
      obtain ⟨C, hC⟩ := hdom.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
      exact MemLp.of_bound hc.aestronglyMeasurable C
        ((ae_restrict_mem hdom.1.measurableSet).mono fun x hx ↦ hC x (subset_closure hx))
    have hwL : MemLp (fun y ↦ w y) 2 (volume.restrict V.carrier) := Lp.memLp w
    set f₁ : Vec d → ℝ := fun y ↦ u.toFun y - affineEval c ξ y with hf₁
    have hf₁L : MemLp f₁ 2 (volume.restrict V.carrier) := by
      refine (u.memL2.sub (hlin ξ (-c))).ae_eq (.of_forall fun y ↦ ?_)
      simp only [hf₁, affineEval, Pi.sub_apply]
      ring
    set f₂ : Vec d → ℝ := fun y ↦ (-N) * w y with hf₂
    have hf₂L : MemLp f₂ 2 (volume.restrict V.carrier) := hwL.const_mul _
    set f₃ : Vec d → ℝ := fun y ↦ a₂ * (vecDot eh y - m) with hf₃
    have hf₃L : MemLp f₃ 2 (volume.restrict V.carrier) := (hlin eh m).const_mul _
    set f₄ : Vec d → ℝ := fun y ↦ a₂ * w y with hf₄
    have hf₄L : MemLp f₄ 2 (volume.restrict V.carrier) := hwL.const_mul _
    have hsplit : (fun y ↦ v.toFun y - (c + a₂ * m)) =ᵐ[volume.restrict V.carrier]
        fun y ↦ f₁ y + f₂ y + (f₃ y + f₄ y) := by
      filter_upwards [hΦfun] with y hy
      have hvy : v.toFun y = u.toFun y - a₁ * Φ.toFun y := by
        rw [hv, H1Function.sub_toFun]
        rfl
      have hdot : vecDot ξ y = N * vecDot eh y := by
        conv_lhs => rw [hξ]
        exact smul_dotProduct _ _ _
      simp only [hvy, hy, hf₁, hf₂, hf₃, hf₄, affineEval, hdot, ← hw, ← h12]
      ring
    have hnorm : ∀ (s : ℝ) (f : Vec d → ℝ),
        normalizedL2On V.carrier (fun y ↦ s * f y) = |s| * normalizedL2On V.carrier f :=
      fun s f ↦ by
        have h : volumeAverage V.carrier (fun y ↦ (s * f y) ^ 2) =
            s ^ 2 * volumeAverage V.carrier fun y ↦ f y ^ 2 := by
          simp only [mul_pow, volumeAverage, integral_const_mul]
          ring
        rw [normalizedL2On, normalizedL2On, h, Real.sqrt_mul (sq_nonneg s),
          Real.sqrt_sq_eq_abs]
    have hmean := Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_sub_volumeAverage_le
      hdom.1.measurableSet hvol hdom.2.1.measure_lt_top.ne (v.memL2.integrable one_le_two)
      v.memL2.integrable_sq (c + a₂ * m)
    have hcongr : normalizedL2On V.carrier (fun y ↦ v.toFun y - (c + a₂ * m)) =
        normalizedL2On V.carrier fun y ↦ f₁ y + f₂ y + (f₃ y + f₄ y) := by
      unfold normalizedL2On volumeAverage
      refine congrArg (fun s ↦ √((volume V.carrier).toReal⁻¹ * s)) (integral_congr_ae ?_)
      filter_upwards [hsplit] with y hy
      rw [hy]
    have h12L : MemLp (fun y ↦ f₁ y + f₂ y) 2 (volume.restrict V.carrier) := hf₁L.add hf₂L
    have h34L : MemLp (fun y ↦ f₃ y + f₄ y) 2 (volume.restrict V.carrier) := hf₃L.add hf₄L
    have htri := (normalizedL2On_add_le h12L h34L).trans
      (add_le_add (normalizedL2On_add_le hf₁L hf₂L) (normalizedL2On_add_le hf₃L hf₄L))
    have e₂ : normalizedL2On V.carrier f₂ = N * normalizedL2On V.carrier w := by
      rw [hf₂, hnorm, abs_neg, abs_of_nonneg hN0]
    have e₃ : normalizedL2On V.carrier f₃ ≤ a₂ * ((√12)⁻¹ * (3 : ℝ) ^ V.scale) := by
      rw [hf₃, hnorm, abs_of_nonneg ha₂0]
      have h := wtAffine_normalizedL2On_linear V eh
      rw [heh, mul_one] at h
      exact mul_le_mul_of_nonneg_left h ha₂0
    have e₄ : normalizedL2On V.carrier f₄ = a₂ * normalizedL2On V.carrier w := by
      rw [hf₄, hnorm, abs_of_nonneg ha₂0]
    have hexc : (3 : ℝ) ^ (-V.scale) * normalizedL2On V.carrier f₁ = E := by
      have hs : (volume V.carrier).toReal ^ (-(d : ℝ)⁻¹) = (3 : ℝ) ^ (-V.scale) := by
        rw [show (volume V.carrier).toReal = ((3 : ℝ) ^ V.scale) ^ d from
            volume_toReal_rotCube V.rot.2 V.centre V.scale,
          Real.rpow_neg (pow_nonneg (zpow_nonneg (by norm_num) _) _),
          Real.pow_rpow_inv_natCast (zpow_nonneg (by norm_num) _) (NeZero.ne d), zpow_neg]
      rw [hE, affineExcess, hs, ← show affineDistOn V.carrier u.toFun c ξ =
        affineExcessRaw V.carrier u.toFun from hmin]
      rfl
    have hfinal := mul_le_mul_of_nonneg_left ((hmean.trans hcongr.le).trans
      (htri.trans (add_le_add (add_le_add le_rfl e₂.le) (add_le_add e₃ e₄.le)))) h3.le
    refine hfinal.trans_eq ?_
    have h31 : (3 : ℝ) ^ (-V.scale) * (3 : ℝ) ^ V.scale = 1 := by
      rw [← zpow_add₀ three_ne_zero, neg_add_cancel, zpow_zero]
    rw [← hexc, hχdef]
    linear_combination (a₂ * (√12)⁻¹) * h31
  -- the size of `ũ`
  set B := ENNReal.ofReal a₂ * (ENNReal.ofReal (√12)⁻¹ + defectObservable V a) +
    ENNReal.ofReal E + ENNReal.ofReal N * defectObservable V a +
    ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier g with hB
  have hsize : normalizedSize σbar Cδ V.scale V.carrier v.toFun g ≤ B := by
    have h12' : (0 : ℝ) ≤ (√12)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    refine add_le_add ((ENNReal.ofReal_le_ofReal hosc).trans ?_) le_rfl
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg ha₂0 (add_nonneg h12' hχ0)) hE0)
        (mul_nonneg hN0 hχ0),
      ENNReal.ofReal_add (mul_nonneg ha₂0 (add_nonneg h12' hχ0)) hE0,
      ENNReal.ofReal_mul ha₂0, ENNReal.ofReal_add h12' hχ0, ENNReal.ofReal_mul hN0]
    gcongr
  exact ⟨eh, Φ, v, heh, hΦfun, hΦgrad, hv, hvadm, hsize⟩

/-- **`l.wt.affine`** (`08:258-272`): the affine decomposition of a solution on a window. Here
`(c, ξ)` is the affine fit `ℓ(u, W_v)`, so `ξ = ∇ℓ(u, W_v)`. -/
theorem cellMoment_rpow_le_affine_add_maximal [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ}
    {e' : Vec d} (he' : e' ≠ 0) {p : ℝ} (hp : 1 ≤ p) {V : Window d} (hn : n + 2 ≤ V.scale)
    {a : CoeffField d} (ha : IsUniformlyElliptic V.carrier a) {u : H1Function V.carrier}
    {g : Vec d → Vec d} (hu : IsAdmissiblePair V a u g) {c : ℝ} {ξ : Vec d}
    (hmin : IsAffineMinimizer V.carrier u.toFun c ξ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (windowCellMoment n e' p V u.grad) ^ (1 / p) ≤
      ENNReal.ofReal (min (vecNorm ξ) t) * affineObservable n e' p V a ^ (1 / p) +
        (ENNReal.ofReal (max (vecNorm ξ - t) 0) *
              (ENNReal.ofReal (√12)⁻¹ + defectObservable V a) +
            ENNReal.ofReal (affineExcess V.carrier u.toFun) +
            ENNReal.ofReal (vecNorm ξ) * defectObservable V a +
            ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier g) *
          maximalObservable σbar Cδ n e' p V a ^ (1 / p) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hip : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
  obtain ⟨eh, Φ, v, heh, -, hΦgrad, hv, hvadm, hsize⟩ :=
    exists_affine_splitting σbar Cδ ha hu hmin t
  set a₁ := min (vecNorm ξ) t with ha₁
  have ha₁0 : 0 ≤ a₁ := le_min (vecNorm_nonneg _) ht
  set B := ENNReal.ofReal (max (vecNorm ξ - t) 0) *
      (ENNReal.ofReal (√12)⁻¹ + defectObservable V a) +
    ENNReal.ofReal (affineExcess V.carrier u.toFun) +
    ENNReal.ofReal (vecNorm ξ) * defectObservable V a +
    ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier g with hB
  -- the two cell moments
  have haff : ENNReal.ofReal (windowCellMoment n e' p V (a₁ • Φ).grad) ^ (1 / p) ≤
      ENNReal.ofReal a₁ * affineObservable n e' p V a ^ (1 / p) := by
    have h1 : ENNReal.ofReal (windowCellMoment n e' p V Φ.grad) ≤
        affineObservable n e' p V a := by
      rw [affineObservable_eq n e' p ha, windowCellMoment_congr_ae hn e' p
        (show Φ.grad =ᵐ[volume.restrict V.carrier]
          solutionGrad V.carrier (isDomain_window V) a ha eh 0 from hΦgrad)]
      exact le_iSup₂_of_le eh heh le_rfl
    have h2 : windowCellMoment n e' p V (a₁ • Φ).grad =
        a₁ ^ p * windowCellMoment n e' p V Φ.grad :=
      windowCellMoment_smul n e' ha₁0 hn Φ.grad
    rw [h2, ENNReal.ofReal_mul (Real.rpow_nonneg ha₁0 _),
      ENNReal.mul_rpow_of_nonneg _ _ hip, ← ENNReal.ofReal_rpow_of_nonneg ha₁0 hp0.le,
      one_div, ENNReal.rpow_rpow_inv hp0.ne', ← one_div]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h1 hip)
  have hrest : ENNReal.ofReal (windowCellMoment n e' p V v.grad) ^ (1 / p) ≤
      B * maximalObservable σbar Cδ n e' p V a ^ (1 / p) := by
    have h := (ofReal_windowCellMoment_le_maximalObservable σbar Cδ he' hp0 hn ha hvadm).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hsize hp0.le) le_rfl)
    refine (ENNReal.rpow_le_rpow h hip).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hip, one_div, ENNReal.rpow_rpow_inv hp0.ne']
  have hmink : windowCellMoment n e' p V u.grad ^ (1 / p) ≤
      windowCellMoment n e' p V (a₁ • Φ).grad ^ (1 / p) +
        windowCellMoment n e' p V v.grad ^ (1 / p) := by
    have hsum : u.grad = (a₁ • Φ + v).grad := by
      funext y
      rw [H1Function.add_grad, hv, H1Function.sub_grad]
      exact (add_sub_cancel _ _).symm
    rw [hsum]
    exact wtAffine_cellMoment_add_le hn e' hp _ _
  have hC0 := fun G ↦ windowCellMoment_nonneg n e' p V G
  rw [ENNReal.ofReal_rpow_of_nonneg (hC0 _) hip]
  refine (ENNReal.ofReal_le_ofReal hmink).trans ?_
  rw [ENNReal.ofReal_add (Real.rpow_nonneg (hC0 _) _) (Real.rpow_nonneg (hC0 _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (hC0 _) hip, ← ENNReal.ofReal_rpow_of_nonneg (hC0 _) hip]
  exact add_le_add haff hrest

end AnomalousScaling.Weighted
