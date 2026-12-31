module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Fields
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Readout
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.FirstOrder.Moments.Family
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.ChainA.Boxes
import IntermittentField.Exponents.Second.Step
import QuenchedIntermittency.Separation.Growth.Errors.Active
import QuenchedIntermittency.Separation.Growth.Errors.ActiveComparison

/-!
# The comparison on `□_r`

The harmonic comparison of Step D6.1 of *Quenched intermittency* (`sections/13-bshells.tex:262–265`), for the
background field `𝐚_{r_*}` and the active field `𝐊_tot`: the solution `u` is the sum of its best affine fit, the
response to `𝐊_tot ξ_r`, a harmonic function, and a remainder which is small with the error `E_fine(r)` and with the
drift times the relative excess.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.Root AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay

namespace QuenchedIntermittency.QuadrupoleGrowth

/-- The field `𝐚_m - (𝐤_m - 𝐤_r)_{□_r}` on `□_{r+2}`, with the centered errors at both scales. -/
private theorem centered_facts {d : ℕ} [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    {m r : ℤ} (hr : r + 2 ≤ m) (s : ℤ) (u : H1Function (cube (0 : Vec d) m))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0) :
    let U := cube (0 : Vec d) (r + 2)
    let v := u.restrict (cube_isDomain 0 (r + 2)).1 (compare_cube_mono 0 hr)
    let a := fun x ↦ coeffField M.nu s ω x + totalField ω s r m x
    IsUniformlyElliptic U a ∧ IsDivFormWeakSolutionOn a U v 0 ∧
      (∀ x, symmPart (a x) = M.nu • (1 : Mat d)) ∧
      ∀ q ≤ m, ∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 64) 1 0 q (fun x ↦ a x - H) (sigmaBar M q) =
          homogErrorS (1 / 64) 1 0 q (Separation.qibTilde M.nu ω m q) (sigmaBar M q) := by
  intro U v a
  let z : ShellField d := ShellField.zero d
  have h0 (x : Vec d) : Separation.qigrowA_shiftSum 0 z 1 ∅ x = 0 := Finset.sum_empty
  have ha : a = fun x ↦ Separation.qibTilde M.nu ω m r x + Separation.qigrowA_shiftSum 0 z 1 ∅ x := by
    funext x
    rw [h0, qibTilde_eq M.nu ω s r m, add_zero]
  have hu' : IsDivFormWeakSolutionOn
      (fun x ↦ coeffField M.nu m ω x + Separation.qigrowA_shiftSum 0 z 1 ∅ x) (cube 0 m) u 0 := by
    simpa only [h0, add_zero] using hu
  obtain ⟨h1, h2, h3, h4⟩ := Separation.qigrowA_active_fields M ω m r hr 0 1 z ∅ u hu'
  rw [ha]
  refine ⟨h1, h2, h3, fun q hq ↦ ?_⟩
  obtain ⟨H, hH, hE⟩ := h4 q hq
  refine ⟨H, hH, hE.trans ?_⟩
  rw [Separation.qigrowA_error_eq_prefix M ω m q 0 z 1 ∅ (by simp),
    Separation.qigrowA_prefixError_empty]

/-- The best affine fit as a function in `H¹`. -/
private theorem exists_affine_fit {d : ℕ} [NeZero d] (l : ℤ) (v : H1Function (cube (0 : Vec d) l))
    {ξ : Vec d} (hξ : affineSlope (cube 0 l) (cube_isDomain 0 l) (v.memL2.toLp v.toFun) = ξ) :
    ∃ (c : ℝ) (ell : H1Function (cube (0 : Vec d) l)), ell.toFun = affineEval c ξ ∧
      ell.grad = (fun _ ↦ ξ) ∧ IsAffineMinimizer (cube 0 l) v.toFun c ξ := by
  obtain ⟨c, hmin⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) l) v.memL2
  rw [hξ] at hmin
  let dom := (isBox_cube (0 : Vec d) l).isDomain.isSobolevRegularDomain
  have : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) l)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) l).2.1.measure_lt_top.ne
  refine ⟨c, affineLiftH1 dom 0 c ξ, ?_, funext (affineLiftH1_grad dom 0 c ξ), hmin⟩
  funext y
  rw [affineLiftH1_toFun, affineLift_eq_affineEval, vecDot_zero_right, sub_zero]

/-- The data of the comparison on `□_l`: a background field `a`, a skew field `F`, comparators, and
the size `A` of the drift `∇·F` in units of `σ 3^{-l}`. -/
private structure ComparisonData {d : ℕ} [NeZero d] (l : ℤ) (a : CoeffField d) (F : Vec d → Mat d)
    (ν σ σp A : ℝ) (H Hp : Mat d) : Prop where
  ell : IsUniformlyElliptic (cube 0 l) a
  ellF : IsUniformlyElliptic (cube 0 (l + 2)) (fun x ↦ a x + F x)
  smooth : ∀ i j, ContDiff ℝ 2 (fun x ↦ F x i j)
  skew : ∀ x, matTranspose (F x) = -F x
  hν : 0 < ν
  symm : ∀ x, symmPart (a x + F x) = ν • (1 : Mat d)
  hσ : 0 < σ
  hσp : 0 < σp
  ratio : σp ≤ 2 * σ
  hH : matTranspose H = -H
  hHp : matTranspose Hp = -Hp
  err : homogErrorS (1 / 64) 1 0 l (fun x ↦ a x + F x - H) σ ≤ 1
  errp : homogErrorS (1 / 64) 1 0 (l + 2) (fun x ↦ a x + F x - Hp) σp ≤ 1
  hA : 0 ≤ A
  hA1 : A ≤ 1
  size : ∀ y ∈ cube (0 : Vec d) l, vecNorm (skewFieldDiv F y) ≤ (A * σ) * (3 : ℝ) ^ (-l)
  lip : ∀ y ∈ cube (0 : Vec d) l, ∀ z ∈ cube (0 : Vec d) l,
    vecNorm (skewFieldDiv F y - skewFieldDiv F z) ≤
      (A * σ) * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)

/-- The comparison theorem of Proposition 10.3 without outer shells. -/
private theorem comparison_single (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (a : CoeffField d) (F : Vec d → Mat d) (ν σ σp A : ℝ) (H Hp : Mat d),
      ComparisonData l a F ν σ σp A H Hp →
      homogErrorS (1 / 64) 1 0 l a σ ≤ 1 →
      ∀ u : H1Function (cube (0 : Vec d) (l + 2)),
      IsDivFormWeakSolutionOn (fun x ↦ a x + F x) (cube 0 (l + 2)) u 0 →
      let v := u.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (show l ≤ l + 2 by omega))
      let ξ := affineSlope (cube 0 l) (cube_isDomain 0 l) (v.memL2.toLp v.toFun)
      let X := affineExcessScaled (l + 2) (cube 0 (l + 2)) u.toFun
      0 < vecDot (basisVec 0) ξ →
      vecNorm (ξ - vecDot (basisVec 0) ξ • basisVec 0) ≤ vecDot (basisVec 0) ξ / 4 →
      X ≤ vecDot (basisVec 0) ξ →
      ∀ (c : ℝ) (ell : H1Function (cube (0 : Vec d) l)), ell.toFun = affineEval c ξ →
      ell.grad = (fun _ ↦ ξ) → IsAffineMinimizer (cube 0 l) v.toFun c ξ →
      ∀ ψ : H1Function (cube (0 : Vec d) l), IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d))
        (cube 0 l) ψ (fun x ↦ matVecMul (F x) ξ) →
      ∃ h : H1Function (cube (0 : Vec d) l), IsWeaklyHarmonicOn (cube 0 l) h ∧
        (3 : ℝ) ^ (-l) * normalizedL2On (cube 0 l)
          (fun x ↦ v.toFun x - ell.toFun x - ψ.toFun x - h.toFun x) ≤
            C * (homogErrorS (1 / 64) 1 0 l a σ + A * (X / vecDot (basisVec 0) ξ) + 0) *
              vecDot (basisVec 0) ξ := by
  obtain ⟨C, hC, hcomp⟩ := Separation.qigrowA_active_comparison d hd
  refine ⟨C, hC, ?_⟩
  intro l a F ν σ σp A H Hp D hE u hu v ξ X hpos hcone hX c ell hell hellg hmin ψ hψ
  have hF0 : (fun x ↦ F x + (0 : Mat d)) = F := funext fun x ↦ add_zero (F x)
  have hdiv0 : skewFieldDiv (fun _ ↦ (0 : Mat d)) = 0 := by
    funext x j
    simp [skewFieldDiv, euclideanCoordDeriv]
  have hv0 : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
  have key := hcomp l a F fun _ ↦ 0
  simp only [add_zero, hdiv0] at key
  exact key D.ell D.ellF D.smooth (fun _ _ ↦ contDiff_const) D.skew
    (fun _ ↦ by simp [matTranspose]) ν D.hν (.of_forall D.symm) σ D.hσ σp D.hσp D.ratio H Hp D.hH
    D.hHp D.err D.errp hE u hu (basisVec 0) (IntermittentField.extwo_vecNorm_single 0) hpos hcone hX c
    ell hell hellg hmin A 0 D.hA D.hA1 le_rfl D.size D.lip D.size
    (fun y _ ↦ by rw [Pi.zero_apply, hv0, zero_mul, zero_mul]) ψ hψ

/-- The same in terms of `originSlope`. -/
private theorem comparison_origin (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℤ) (a : CoeffField d) (F : Vec d → Mat d) (ν σ σp A : ℝ) (H Hp : Mat d),
      ComparisonData l a F ν σ σp A H Hp →
      homogErrorS (1 / 64) 1 0 l a σ ≤ 1 →
      ∀ u : H1Function (cube (0 : Vec d) (l + 2)),
      IsDivFormWeakSolutionOn (fun x ↦ a x + F x) (cube 0 (l + 2)) u 0 →
      ∀ ξ : Vec d, originSlope l u.toFun = ξ →
      ∀ X : ℝ, affineExcessScaled (l + 2) (cube 0 (l + 2)) u.toFun = X →
      0 < ξ 0 → vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4 → X ≤ ξ 0 →
      ∀ ψ : H1Function (cube (0 : Vec d) l), IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d))
        (cube 0 l) ψ (fun x ↦ matVecMul (F x) ξ) →
      ∃ (ell h : H1Function (cube (0 : Vec d) l)) (c : ℝ), ell.toFun = affineEval c ξ ∧
        IsAffineMinimizer (cube 0 l) u.toFun c ξ ∧ IsWeaklyHarmonicOn (cube 0 l) h ∧
        (3 : ℝ) ^ (-l) * normalizedL2On (cube 0 l)
          (fun x ↦ u.toFun x - ell.toFun x - ψ.toFun x - h.toFun x) ≤
            C * (homogErrorS (1 / 64) 1 0 l a σ + A * (X / ξ 0)) * ξ 0 := by
  obtain ⟨C, hC, hcomp⟩ := comparison_single d hd
  refine ⟨C, hC, ?_⟩
  intro l a F ν σ σp A H Hp D hE u hu ξ hξ X hX hpos hcone hXa ψ hψ
  let v := u.restrict (cube_isDomain 0 l).1 (compare_cube_mono 0 (show l ≤ l + 2 by omega))
  have hξ' : affineSlope (cube 0 l) (cube_isDomain 0 l) (v.memL2.toLp v.toFun) = ξ :=
    (originSlope_eq v.memL2).symm.trans hξ
  obtain ⟨c, ell, hell, hellg, hmin⟩ := exists_affine_fit l v hξ'
  have key := hcomp l a F ν σ σp A H Hp D hE u hu
  simp only at key
  rw [hξ', vecDot_basisVec_left, hX] at key
  obtain ⟨h, hh, hrem⟩ := key hpos hcone hXa c ell hell hellg hmin ψ hψ
  rw [add_zero] at hrem
  exact ⟨ell, h, c, hell, hmin, hh, hrem⟩

/-- The error of the full field on `□_r` with the comparator `σ` instead of `σ_r`. -/
private theorem error_comparator_le {d : ℕ} [NeZero d] {r : ℤ} {a : CoeffField d} {H : Mat d}
    (ha : IsUniformlyElliptic (cube (0 : Vec d) r) a) (hH : matTranspose H = -H) {σ σ' : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ') (hratio : |σ' / σ - 1| ≤ 1 / 16)
    (he : homogErrorS (1 / 64) 1 0 r (fun x ↦ a x - H) σ ≤ 1 / 4) :
    homogErrorS (1 / 64) 1 0 r (fun x ↦ a x - H) σ' ≤ 1 := by
  have h64 : (0 : ℝ) < 1 / 64 := by norm_num
  have h16 : (1 / 16 : ℝ) ≤ 1 / 4 := by norm_num
  have hell : IsUniformlyElliptic (cube (0 : Vec d) r) (fun x ↦ a x - H) := by
    have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) r)) :=
      isFiniteMeasure_restrict.2 (cube_isDomain (0 : Vec d) r).2.1.measure_lt_top.ne
    simp only [sub_eq_add_neg _ H]
    refine ha.add_constant_skew ?_
    change Matrix.transpose (-H) = _
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg hH
  have h := foHomogErrorS_comparator_le hell h64 hσ hσ' hratio h16
  have h5 : √(5 : ℝ) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h6 := mul_le_mul h5 he (homogErrorS_nonneg h64 _ _ _ _ _) (by norm_num)
  linarith only [h, h6]

private theorem constant_le {C₁ C₂ E A X : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (hE : 0 ≤ E)
    (hX : 0 ≤ A * X) : C₂ * (E + C₁ * A * X) ≤ (C₁ + C₂ * (1 + C₁)) * (E + A * X) := by
  have p2 : 0 ≤ C₁ * E := by positivity
  have p3 : 0 ≤ C₁ * (A * X) := by positivity
  have p4 : 0 ≤ C₂ * (A * X) := by positivity
  have p5 : 0 ≤ C₂ * (C₁ * E) := by positivity
  linarith only [p2, p3, p4, p5]

/-- **Comparison on the sample.** On `□_{r+2}` a solution for the field cut off at the scale `m` is compared with the
equation of the fine field `𝐚_{r-3L-3}`: the slope `ξ_r` and the scaled excess `d_r` control the remainder, for shells
of size at most `B` on `□_r` and homogenization errors below the stated thresholds. -/
theorem exists_sample_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (L : ℕ) (r m : ℤ), r + 2 ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ B : ℝ, 0 ≤ B → (∀ k, r - 3 * L - 3 < k → k ≤ m →
        shellSize γ k (cube (0 : Vec d) r) (ω k) ≤ ENNReal.ofReal B) →
      let σ := sigmaBar M (r - 3 * L - 3)
      let A := B * (3 : ℝ) ^ (6 * L + 6) * √γ
      let E := homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω) σ
      C * A ≤ 1 → E ≤ 1 →
      |σ / sigmaBar M r - 1| ≤ 1 / 16 → sigmaBar M (r + 2) ≤ 2 * σ →
      homogErrorS (1 / 64) 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤ 1 / 4 →
      homogErrorS (1 / 64) 1 0 (r + 2) (Separation.qibTilde M.nu ω m (r + 2))
        (sigmaBar M (r + 2)) ≤ 1 / 4 →
      ∀ u : H1Function (cube (0 : Vec d) m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube 0 m) u 0 →
      let ξ := originSlope r u.toFun
      let X := affineExcessScaled (r + 2) (cube 0 (r + 2)) u.toFun
      0 < ξ 0 → vecNorm (ξ - ξ 0 • basisVec 0) ≤ ξ 0 / 4 → X ≤ ξ 0 →
      ∀ ψ : H1Function (cube (0 : Vec d) r), IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d))
        (cube 0 r) ψ (fun x ↦ matVecMul (totalField ω (r - 3 * L - 3) r m x) ξ) →
      ∃ (ell h : H1Function (cube (0 : Vec d) r)) (c : ℝ), ell.toFun = affineEval c ξ ∧
        IsAffineMinimizer (cube 0 r) u.toFun c ξ ∧ IsWeaklyHarmonicOn (cube 0 r) h ∧
        (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r)
          (fun x ↦ u.toFun x - ell.toFun x - ψ.toFun x - h.toFun x) ≤
            C * (E + A * (X / ξ 0)) * ξ 0 := by
  obtain ⟨C₁, γ₀, hC₁, hγ₀, hdrift⟩ := exists_drift_le d hc
  obtain ⟨C₂, hC₂, hcomp⟩ := comparison_origin d hd
  refine ⟨C₁ + C₂ * (1 + C₁), γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ L r m hrm ω hω B hB hsh σ A E hA hE hratio hratio2 he he2 u hu ξ X ha hcone hX ψ hψ
  set s := r - 3 * (L : ℤ) - 3
  have hσ : 0 < σ := (Annealed.sigmaBar M s).2
  have hA0 : 0 ≤ A := by positivity
  have hA1 : C₁ * A ≤ 1 := by
    have : 0 ≤ C₂ * (1 + C₁) * A := mul_nonneg (by positivity) hA0
    linarith only [hA, this]
  obtain ⟨b1, b2⟩ := hdrift γ M hM hγ L r m (by omega) ω hω B hB hsh
  obtain ⟨g1, g2, g3, g4⟩ := centered_facts M ω hrm s u hu
  obtain ⟨H, hH, hE1⟩ := g4 r (by omega)
  obtain ⟨Hp, hHp, hE2⟩ := g4 (r + 2) hrm
  beta_reduce at hE1
  have hsub : cube (0 : Vec d) r ⊆ cube 0 (r + 2) := compare_cube_mono 0 (by omega)
  have herr := error_comparator_le (compare_isUniformlyElliptic_mono g1 hsub) hH
    (Annealed.sigmaBar M r).2 hσ hratio (hE1.trans_le he)
  have D : ComparisonData r (coeffField M.nu s ω) (totalField ω s r m) M.nu σ (sigmaBar M (r + 2))
      (C₁ * A) H Hp :=
    { ell := coeffField_isUniformlyElliptic M.nu_pos s ω (isBox_cube (0 : Vec d) r).isBounded
      ellF := g1
      smooth := contDiff_totalField ω s r m
      skew := matTranspose_totalField ω s r m
      hν := M.nu_pos
      symm := g3
      hσ := hσ
      hσp := (Annealed.sigmaBar M _).2
      ratio := hratio2
      hH := hH
      hHp := hHp
      err := herr
      errp := hE2.trans_le (he2.trans (by norm_num))
      hA := mul_nonneg hC₁.le hA0
      hA1 := hA1
      size := b1
      lip := b2 }
  obtain ⟨ell, h, c, hell, hmin, hh, hrem⟩ := hcomp r _ _ _ _ _ _ H Hp D hE
    (u.restrict (cube_isDomain 0 (r + 2)).1 (compare_cube_mono 0 hrm)) g2 ξ rfl X rfl ha hcone hX ψ hψ
  refine ⟨ell, h, c, hell, hmin, hh, hrem.trans (mul_le_mul_of_nonneg_right ?_ ha.le)⟩
  have hX0 : 0 ≤ X / ξ 0 := div_nonneg (affineExcessScaled_nonneg' _ _ _) ha.le
  exact constant_le hC₁.le hC₂.le (homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 64) _ _ _ _ _)
    (mul_nonneg hA0 hX0)

end QuenchedIntermittency.QuadrupoleGrowth
