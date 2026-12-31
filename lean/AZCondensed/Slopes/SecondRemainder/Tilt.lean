module

public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Slopes.SecondRemainder.Geometry
public import AZCondensed.Frozen.Defs.sigmaLE
import AZCondensed.Model.Law.Completion
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Normalization and shell independence of the fine observation weight. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Probability
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Slopes

noncomputable section

private theorem tilt_normalization_core {d : ℕ} (M : ABKModel d)
    (n c : ℤ) (hc : n + 2 ≤ c) (p : ℝ) (e' : Vec d) (obs : Observation d n)
    (a : Fin d → ℤ)
    (hpos : 0 < observationMoment M n e' obs p c 0)
    (hfin : observationMoment M n e' obs p c 0 < ⊤)
    (hmean : observationMoment M n e' obs p c a = observationMoment M n e' obs p c 0)
    (hcell : ∀ b ∈ cellIndex d n (c - 2),
      let z' : Vec d := (3 : ℝ) ^ (c - 2) • fun i ↦ (a i : ℝ)
      let y : Vec d := z' + (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)
      Measurable (observationVector M n e' obs z' c y) ∧
      Measurable[sigmaLE M c] (observationVector M n e' obs z' c y)) :
    let z' : Vec d := (3 : ℝ) ^ (c - 2) • fun i ↦ (a i : ℝ)
    let Z := observationTilt M n e' obs p z' c
    (∀ ω, 0 ≤ Z ω) ∧ Measurable[sigmaLE M c] Z ∧
      Integrable Z M.P.toMeasure ∧ (∫ ω, Z ω ∂M.P.toMeasure) = 1 ∧
      Indep (MeasurableSpace.comap Z inferInstance)
        (Cutoff.shellIndexSigma (Set.Ioi c)) M.P.toMeasure := by
  classical
  intro z' Z
  let S := observationMoment M n e' obs p c 0
  have hμ : 0 < S.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  let Ω := ℤ → ShellField d
  let F : Ω → ℝ := fun ω ↦ latticeAverage z' n (c - 2) fun y ↦
    Book.Ch02.vecNorm (observationVector M n e' obs z' c y ω) ^ p
  have hindex : (cellIndex d n (c - 2)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [AZCondensed.Prelim.ncard_cellIndex (by omega : n ≤ c - 2)]; positivity)
  have hFmeas (mΩ : MeasurableSpace Ω)
      (hpoint : ∀ b ∈ cellIndex d n (c - 2),
        Measurable[mΩ] (observationVector M n e' obs z' c
          (z' + (3 : ℝ) ^ n • fun j ↦ (b j : ℝ)))) : Measurable[mΩ] F := by
    let _ := mΩ
    unfold F latticeAverage
    simp_rw [finsum_mem_eq_finite_toFinset_sum _ hindex]
    refine (Finset.measurable_sum _ fun b hb ↦ ?_).div_const _
    have hb' := hpoint b (hindex.mem_toFinset.1 hb)
    exact ((MeasurableEquiv.toLp 2 (Vec d)).measurable.comp hb').norm.pow_const p
  have hF : Measurable F := hFmeas _ fun b hb ↦ (hcell b hb).1
  have hF' : Measurable[sigmaLE M c] F := hFmeas _ fun b hb ↦ (hcell b hb).2
  have hFn : ∀ ω, 0 ≤ F ω := by
    intro ω
    unfold F latticeAverage
    rw [finsum_mem_eq_finite_toFinset_sum _ hindex]
    exact div_nonneg (Finset.sum_nonneg fun b _ ↦
      Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _) (by positivity)
  have hZmeas : Measurable Z := hF.div_const _
  have hZσ : Measurable[sigmaLE M c] Z := hF'.div_const _
  have hZn : ∀ ω, 0 ≤ Z ω := fun ω ↦ div_nonneg (hFn ω) hμ.le
  have hFmean : (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) = S := hmean
  have hZmean : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂M.P.toMeasure) = 1 := by
    change (∫⁻ ω, ENNReal.ofReal (F ω / S.toReal) ∂M.P.toMeasure) = 1
    have hdiv (ω : Ω) : ENNReal.ofReal (F ω / S.toReal) = ENNReal.ofReal (F ω) * S⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hμ, ENNReal.ofReal_toReal (show S ≠ ⊤ from hfin.ne), div_eq_mul_inv]
    simp only [hdiv]
    rw [lintegral_mul_const'' _ hF.ennreal_ofReal.aemeasurable, hFmean, ENNReal.mul_inv_cancel hpos.ne' hfin.ne]
  have hZint : Integrable Z M.P.toMeasure :=
    ⟨hZmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hZn)).2
      (by rw [hZmean]; exact ENNReal.one_lt_top)⟩
  refine ⟨hZn, hZσ, hZint, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZn) hZint.1, hZmean, ENNReal.toReal_one]
  · have hi := Cutoff.indep_shellIndexSigma_of_disjoint M
      (I := Set.Iic c) (J := Set.Ioi c)
      (Set.disjoint_left.2 fun _ h₁ h₂ ↦ (not_lt_of_ge (Set.mem_Iic.1 h₁)) (Set.mem_Ioi.1 h₂))
    have hi' := indep_ambientCompletion hi
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hi' (show _ ≤ sigmaLE M c from hZσ.comap_le)) le_sup_left


private theorem measurable_prod_fixed {Ω X : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace X] (x : X) :
    @Measurable Ω (Ω × X) m (m.prod inferInstance) (fun ω ↦ (ω, x)) := by
  let _ := m
  exact measurable_id.prodMk measurable_const

private theorem tilt_measurable_increment_fixed {d : ℕ} (M : ABKModel d)
    (n c : ℤ) (e' z y : Vec d) (σ : MeasurableSpace (ℤ → ShellField d))
    (rv : {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧
      rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧ rv.2 ∈ cube 0 0})
    (h : let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
        observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.2.1, rv.2.2.1, t.2.2⟩) z c y t.1
      @Measurable _ _ ((MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)).prod inferInstance) _ f ∧
        @Measurable _ _ (σ.prod inferInstance) _ f) :
    @Measurable _ _ (MeasurableSpace.pi : MeasurableSpace (ℤ → ShellField d)) _
        (observationVector M n e' (some rv) z c y) ∧
      Measurable[σ] (observationVector M n e' (some rv) z c y) := by
  let Ω := ℤ → ShellField d
  let K := {v : Vec d // v ∈ cube 0 0}
  let υ : K := ⟨rv.val.2, rv.2.2.2⟩
  let f : Ω × K → Vec d := fun t ↦
    observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.2.1, rv.2.2.1, t.2.2⟩) z c y t.1
  have hf : @Measurable (Ω × K) (Vec d)
      ((MeasurableSpace.pi : MeasurableSpace Ω).prod inferInstance) _ f := h.1
  have hf' : @Measurable (Ω × K) (Vec d) (σ.prod inferInstance) _ f := h.2
  have h₁ : @Measurable Ω (Vec d) (MeasurableSpace.pi : MeasurableSpace Ω) _
      (fun ω ↦ f (ω, υ)) :=
    hf.comp (measurable_prod_fixed (MeasurableSpace.pi : MeasurableSpace Ω) υ)
  have h₂ : Measurable[σ] (fun ω : Ω ↦ f (ω, υ)) :=
    hf'.comp (measurable_prod_fixed σ υ)
  exact ⟨h₁, h₂⟩

private theorem tilt_cell_center {d : ℕ} (a b : Fin d → ℤ) {n c : ℤ}
    (hc : n + 2 ≤ c) (hb : b ∈ cellIndex d n (c - 2)) :
    let z := triadicLatticePoint (c - 2) a
    let y := z + triadicLatticePoint n b
    (∃ i : Fin d → ℤ, y = (3 : ℝ) ^ n • fun j ↦ (i j : ℝ)) ∧ y ∈ cube z (c - 2) := by
  intro z y
  have hr : y ∈ Set.range (fun b : Fin d → ℤ ↦ triadicLatticePoint (c - 2) a +
      triadicLatticePoint n b) := ⟨b, rfl⟩
  rw [AZCondensed.Prelim.range_latticePoint_add_eq (by omega : n ≤ c - 2) a] at hr
  obtain ⟨b', hb'⟩ := hr
  exact ⟨⟨b', hb'.symm⟩, Set.mem_vadd_set.2 ⟨_, hb, rfl⟩⟩

/-- Equation (8.14). The fine observation weight has strictly positive finite normalization, mean
one, and is measurable for the augmented lower-shell sigma algebra. It is independent of the shells
above the fine scale. -/
theorem observationTilt_normalization_of_inputs
    (hMoment :
     ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
         (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
         (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
         (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
         (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
         (obs : Observation d n)
         (z : Fin d → ℤ),
         observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
         (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
           observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (hObs :
      let shellRestrictionSigma {d : ℕ} (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        ⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance
      let completedShellRestrictionSigma {d : ℕ} (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :
          MeasurableSpace (ℤ → ShellField d) :=
        shellRestrictionSigma L U ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood {d : ℕ} (y : Vec d) (n : ℤ) : Set (Vec d) :=
        {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∀ (d : ℕ) [NeZero d],
          ∃ C : ℝ, 0 < C ∧
          (∀ (M : ABKModel d) (γ cstar : ℝ)
          (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
          (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
          (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
          (_hyz : y ∈ cube z (m - 2)),
          Measurable (observationVector M n e' none z m y) ∧
          @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
            (observationVector M n e' none z m y) ∧
          (Book.Ch02.vecNorm e' = 1 →
            observationNeighborhood y n ⊆ cube z (m - 1) ∧
            ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
            let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
              observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
            Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
          (∀ (M : ABKModel d) (γ cstar : ℝ)
          (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
          (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
          (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
          observationMoment M n e' none p m z =
            ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
          (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
          (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
          (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
          y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
          ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
          υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
          let K := observationNeighborhood y n
          let yυ := y + (3 : ℝ) ^ n • υ
          max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
            C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
          (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
          ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
          (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
          (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
          y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
          ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
          υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
          (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
          Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
          ∀ q : ℝ, 1 ≤ q →
          let K := observationNeighborhood y n
          let yυ := y + (3 : ℝ) ^ n • υ
          max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
            (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
              ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    {d : ℕ} (J k : ℕ) (hJ : 64 ≤ J) (_hk : 3 * J ≤ k)
    (γ cstar : ℝ) (hγ : 0 < γ) (hγ₄ : γ ≤ 1 / 4)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n g₀ : ℤ) (_hg₀ : n + 2 ≤ g₀) (hg₁ : g₀ ≤ n + blockLength γ + 1)
    (p : ℝ) (hp : 2 ≤ p) (hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n)
    (m L c : ℤ) (htriple : ∃ i : ℕ,
      (threeScaleLadder n g₀ (blockLength γ) J k)[i]? = some m ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L ∧
      (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c)
    (a : Fin d → ℤ) :
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let z' : Vec d := (3 : ℝ) ^ (c - 2) • fun i ↦ (a i : ℝ)
    let Z := observationTilt M n e' obs p z' c
    maximalHistory S n g₀ (blockLength γ) (k - 1) →
      0 < S c ∧ S c < ⊤ ∧ (∀ ω, 0 ≤ Z ω) ∧
      Measurable[sigmaLE M c] Z ∧
      Integrable Z M.P.toMeasure ∧ (∫ ω, Z ω ∂M.P.toMeasure) = 1 ∧
      Indep (MeasurableSpace.comap Z inferInstance)
        (Cutoff.shellIndexSigma (Set.Ioi c)) M.P.toMeasure := by
  classical
  intro S z' Z hhistory
  have : NeZero d := neZero_of_model M
  have hh : 0 < blockLength γ := by
    unfold blockLength
    exact Int.ceil_pos.2 (mul_pos (by norm_num)
      (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  obtain ⟨i, _, _, hthird⟩ := htriple
  obtain ⟨hc, hpos, hfin⟩ := threeScaleLadder_moment_pos_finite hh hg₁ hJ hthird hhistory
  obtain ⟨_, _, hobs, _, _, _⟩ := hObs d
  refine ⟨hpos, hfin, tilt_normalization_core M n c hc p e' obs a hpos hfin
    (hMoment d γ cstar M hM hR n c hc p hp hp' e' he' obs a).1 ?_⟩
  have hτσ :
      ((⨆ k ≤ c, ⨆ x ∈ cube z' c,
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) ≤
          sigmaLE M c := by
    rw [sigmaLE]
    refine sup_le_sup (iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ ?_) le_rfl
    exact ((ShellField.continuous_eval x).measurable.comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (I := Set.Iic c) hk)).comap_le
  intro b hb w y
  have hz : ∃ a : Fin d → ℤ, w = (3 : ℝ) ^ (c - 2) • fun j ↦ (a j : ℝ) := ⟨a, rfl⟩
  have ⟨hy, hyz⟩ := tilt_cell_center a b hc hb
  have h := hobs M γ cstar hM n c w y e' hc hz hy hyz
  cases obs with
  | none => exact ⟨h.1, h.2.1.mono hτσ le_rfl⟩
  | some rv =>
    have h' := (h.2.2 he').2 rv.val.1 ⟨rv.2.1, rv.2.2.1⟩
    let σ : MeasurableSpace (ℤ → ShellField d) :=
      (⨆ k ≤ c, ⨆ x ∈ cube w c, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
    obtain ⟨h₁, h₂⟩ := tilt_measurable_increment_fixed M n c e' w y σ rv h'
    exact ⟨h₁, h₂.mono hτσ le_rfl⟩

end

end AZCondensed.Slopes
