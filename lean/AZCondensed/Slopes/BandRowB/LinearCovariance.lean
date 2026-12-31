module

public import AZCondensed.Frozen.Defs.twoLevelSigmaLin
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Slopes.BandRowA.Trace
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Model.Law.Completion
import AZCondensed.Model.Law.Invariance
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Slopes.BandRowB.MatrixReadout
import AZCondensed.Slopes.BandRowB.Stationarity
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Independence of the linear slope and fine-cell observations. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped ENNReal BigOperators Matrix.Norms.L2Operator Pointwise

namespace AZCondensed.Slopes

noncomputable section

local instance bandLinearMatrixContinuousENorm {d : ℕ} : ContinuousENorm (Mat d) :=
  SeminormedAddGroup.toContinuousENorm

private theorem indepFun_integral_pairing_centered {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U H : Ω → Mat d} (hI : IndepFun U H μ)
    (hU : Integrable U μ) (hH : Integrable H μ) :
    let F (ω : Ω) := ∑ i : Fin d, ∑ j : Fin d, U ω i j * (H ω - ∫ ω', H ω' ∂μ) i j
    Integrable F μ ∧ (∫ ω, F ω ∂μ) = 0 := by
  intro F
  let J (i j : Fin d) : Mat d →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).mkContinuous 1 fun X ↦ by
      change |X i j| ≤ 1 * ‖X‖
      rw [one_mul, ← matrixOperatorNorm_eq_l2_opNorm]
      exact abs_entry_le_matrixOperatorNorm X i j
  let Z (ω : Ω) := H ω - ∫ ω', H ω' ∂μ
  have hZ : Integrable Z μ := hH.sub (integrable_const _)
  have hc : (∫ ω, Z ω ∂μ) = 0 := by
    rw [show Z = (fun ω ↦ H ω - ∫ ω', H ω' ∂μ) from rfl, integral_sub hH (integrable_const _)]
    simp
  have h (i j : Fin d) :
      Integrable (fun ω ↦ U ω i j * Z ω i j) μ ∧
        (∫ ω, U ω i j * Z ω i j ∂μ) = 0 := by
    have hu : Integrable (fun ω ↦ U ω i j) μ := (J i j).integrable_comp hU
    have hz : Integrable (fun ω ↦ Z ω i j) μ := (J i j).integrable_comp hZ
    have hi : IndepFun (fun ω ↦ U ω i j) (fun ω ↦ Z ω i j) μ :=
      hI.comp (J i j).continuous.measurable
        ((J i j).continuous.measurable.comp (measurable_id.sub measurable_const))
    refine ⟨hi.integrable_mul hu hz, ?_⟩
    have hz0 : (∫ ω, Z ω i j ∂μ) = 0 := by
      have he := (J i j).integral_comp_comm hZ
      rw [hc, map_zero] at he
      exact he
    rw [hi.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable hz.aestronglyMeasurable,
      hz0, mul_zero]
  have hF (i : Fin d) : Integrable (fun ω ↦ ∑ j : Fin d, U ω i j * Z ω i j) μ :=
    integrable_finsetSum _ fun j _ ↦ (h i j).1
  refine ⟨integrable_finsetSum _ fun i _ ↦ hF i, ?_⟩
  unfold F
  rw [integral_finsetSum _ (fun i _ ↦ hF i)]
  exact Finset.sum_eq_zero fun i _ ↦ (integral_finsetSum _ (fun j _ ↦ (h i j).1)).trans
    (Finset.sum_eq_zero fun j _ ↦ (h i j).2)

private theorem band_shells_indep_high_of_measurable {d : ℕ} (M : ABKModel d) (c m : ℤ)
    {U H : (ℤ → ShellField d) → Mat d}
    (hU : @Measurable _ _ (Cutoff.shellIndexSigma (Set.Ioc c m)) _ U)
    (hH : @Measurable _ _ (sigmaLE M c) _ H) : IndepFun U H M.P.toMeasure := by
  have hi := Cutoff.indep_shellIndexSigma_of_disjoint M
    (show Disjoint (Set.Ioc c m) (Set.Iic c) from
      Set.disjoint_left.mpr fun r hr hc ↦ hr.1.not_ge hc)
  have hi' := indep_ambientCompletion hi
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hi'
    (hU.comap_le.trans le_sup_left)) hH.comap_le

/-- Proposition 8.4 (linear covariance). The linear slope is independent of the fine-cell matrix.
Its Frobenius pairing with the centered fine-cell matrix is integrable and has mean zero. -/
theorem linear_slope_indep_centered_cell_of_inputs (d J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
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
    (e_slopes_lin :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m L c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      ∃ G : ℤ → ShellField d → Mat d,
      (∀ ω, twoLevelSigmaLin M m L c z z' ω = ∑ r ∈ Finset.Ioc c m, G r (ω r)) ∧
      (∀ r ∈ Finset.Ioc c m, Measurable (G r) ∧ (∫ ω, G r (ω r) ∂M.P.toMeasure) = 0) ∧
      ∀ q : ℝ, 1 ≤ q →
        (∀ r ∈ Finset.Ioc c m, MemLp (fun ω ↦ G r (ω r)) (ENNReal.ofReal q) M.P.toMeasure) ∧
        ∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω ↦ G r (ω r)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) :
    ∃ C₀ γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let m := ladderScale g₀ h k
      let L := m - h
      let c := m - ((J : ℤ) + 1) * h
      ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
      let z := triadicLatticePoint (L - 2) a
      let z' := z + triadicLatticePoint (c - 2) b
      let H := observationMatrix M n e' obs p z' c
      let U := twoLevelSigmaLin M m L c z z'
      let F (ω : ℤ → ShellField d) := ∑ i : Fin d, ∑ j : Fin d,
        U ω i j * (H ω - ∫ ω', H ω' ∂M.P.toMeasure) i j
      IndepFun U H M.P.toMeasure ∧ Integrable U M.P.toMeasure ∧
        Integrable H M.P.toMeasure ∧ Integrable F M.P.toMeasure ∧ (∫ ω, F ω ∂M.P.toMeasure) = 0 := by
  obtain ⟨C₀, _, γ₀, hC₀, _, hγ₀, hγ₀', hlin⟩ := e_slopes_lin
  obtain ⟨_, _, hObs, _⟩ := l_obs
  refine ⟨C₀, γ₀, hC₀, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg' k hk h S hist m L c a ha b hb z z' H U F
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  let t := k - 1 - J
  have ht : (t : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hc : c = ladderScale g₀ h t := by dsimp only [c, m, ladderScale]; rw [ht]; ring
  have hnc : n + 2 ≤ c := by
    rw [hc]
    exact hg₀.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hh))
  have hlc : L - c = (J : ℤ) * h := by dsimp only [L, c]; ring
  have hml : m - L = h := by dsimp only [L]; ring
  have hmc : m - c ≤ 3 * (J : ℤ) * h := by
    have hJ' : (1 : ℤ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    dsimp only [c]
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by omega) hh
  obtain ⟨G, hG, hGmeas, hGmom⟩ := hlin γ hγ hγmax p hp hrange M hM hR n m L c hnc
    hml.symm.le hlc.ge hmc a ha b hb
  let μ := M.P.toMeasure
  have hUfun : U = fun ω ↦ ∑ r ∈ Finset.Ioc c m, G r (ω r) := funext hG
  have hU₀ : Integrable U μ := by
    rw [hUfun]
    exact integrable_finsetSum _ fun r hr ↦
      ((hGmom 1 le_rfl).1 r hr).integrable (by simp)
  have hmU : @Measurable _ _ (Cutoff.shellIndexSigma (Set.Ioc c m)) _ U := by
    let : MeasurableSpace (ℤ → ShellField d) := Cutoff.shellIndexSigma (Set.Ioc c m)
    rw [hUfun]
    exact Finset.measurable_sum _ fun r hr ↦ (hGmeas r hr).1.comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (by simpa only [Finset.mem_Ioc, Set.mem_Ioc] using hr))
  have hcl : c - 2 ≤ L - 2 := by
    have := mul_nonneg (show (0 : ℤ) ≤ J by positivity) hh
    omega
  have hz' : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq hcl a]
    exact ⟨b, rfl⟩
  obtain ⟨az, haz⟩ := hz'
  let P (x : Vec d) : MeasurableSpace (ℤ → ShellField d) :=
    (⨆ k ≤ c, ⨆ y ∈ cube x c, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k y)
      inferInstance) ⊔ MeasurableSpace.generateFrom {s | μ s = 0}
  have hP (x : Vec d) : P x ≤ sigmaLE M c := by
    refine sup_le_sup_right (iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun y ↦ iSup_le fun _ ↦ ?_) _
    exact ((ShellField.measurable_eval y).comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_Iic.mpr hr))).comap_le
  have hz0 (s : ℤ) : triadicLatticePoint (d := d) s 0 = 0 := by
    change (3 : ℝ) ^ s • (fun l : Fin d ↦ ((0 : Fin d → ℤ) l : ℝ)) = 0
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  have hm (x : Vec d) (hx : x ∈ Set.range (triadicLatticePoint (c - 2))) :
      Measurable (observationMatrix M n e' obs p x c) ∧
        @Measurable _ _ (P x) _ (observationMatrix M n e' obs p x c) := by
    obtain ⟨l, hl⟩ := hx
    have hpoint (b : cellIndex d n (c - 2)) :=
      let y : Vec d := x + triadicLatticePoint n b.val
      have hy : y ∈ Set.range (triadicLatticePoint n) := by
        rw [← Prelim.range_latticePoint_add_eq (by omega : n ≤ c - 2) l, hl]
        exact ⟨b.val, rfl⟩
      have hyx : y ∈ cube x (c - 2) := by
        change x + triadicLatticePoint n b.val ∈ cube x (c - 2)
        rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
        exact b.property
      let ⟨s, hs⟩ := hy
      hObs M γ cstar hM n c x y e' hnc ⟨l, hl.symm⟩ ⟨s, hs.symm⟩ hyx
    constructor
    · apply measurable_observationMatrix_of_readouts M n c hnc p hp e' x obs inferInstance
      intro b
      have hb := hpoint b
      exact ⟨hb.1, fun r hr ↦ ((hb.2.2 he').2 r hr).1⟩
    · apply measurable_observationMatrix_of_readouts M n c hnc p hp e' x obs (P x)
      intro b
      have hb := hpoint b
      exact ⟨hb.2.1, fun r hr ↦ ((hb.2.2 he').2 r hr).2⟩
  have hH₁ : @Measurable _ _ (sigmaLE M c) _ H :=
    (hm z' ⟨az, haz⟩).2.mono (hP z') le_rfl
  have hH₀ : Integrable H μ := by
    have hS : S c < ⊤ := by
      rw [hc]
      exact ENNReal.lt_top_of_mul_ne_top_right (hist.2 t t le_rfl (Nat.sub_le ..)).2.ne (by norm_num)
    have h0 := integrable_observationMatrix_of_moment_lt_top M n c hnc p hp e' obs 0 hS
    dsimp only at h0
    change AEMeasurable (observationMatrix M n e' obs p (triadicLatticePoint (c - 2) 0) c) μ → _ at h0
    rw [hz0] at h0
    have hI : Integrable (observationMatrix M n e' obs p 0 c) μ := by
      have hh := h0 (hm 0 ⟨0, hz0 _⟩).1.aemeasurable
      change Integrable (observationMatrix M n e' obs p (triadicLatticePoint (c - 2) 0) c) μ at hh
      rwa [hz0] at hh
    have hshift : H = observationMatrix M n e' obs p 0 c ∘ ShellField.translateSequence z' := by
      funext ω
      simp only [H, observationMatrix_eq_latticeAverage, Function.comp_apply]
      exact observation_matrix_cube_translate M hR n c hnc z' e' he' obs p ω
    rw [hshift]
    exact (shellLaw_invariant M hR z' 1 (Matrix.orthogonalGroup (Fin d) ℝ).one_mem).1.integrable_comp_of_integrable hI
  have hi := band_shells_indep_high_of_measurable M c m hmU hH₁
  exact ⟨hi, hU₀, hH₀, indepFun_integral_pairing_centered hi hU₀ hH₀⟩

end

end AZCondensed.Slopes
