module

public import AZCondensed.Local.Iteration.Comparator
public import AZCondensed.Local.Iteration.Budget
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
import AZCondensed.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Homogenization.PDE.DirichletRHS
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient
import Homogenization.CoarseGraining.BlockResponse.Foundations.BasicIdentities

/-! # Comparison and energy for small truncated homogenization errors. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Local.Iteration

variable {d : ℕ}

private theorem shifted_symm (M : ABKModel d) (x : Vec d) (j L : ℤ)
    (ω : ℤ → ShellField d) (y : Vec d) :
    symmPart (coeffField M.nu L ω y - coarseShellAverage x j L ω) = M.nu • (1 : Mat d) := by
  rw [symmPart_sub_const_of_skew (coarseShellAverage_skew x j L ω)]
  classical
  unfold coeffField
  split_ifs with h
  · exact Cutoff.symmPart_coefficientCutoff M.nu L ⟨ω, h⟩ y
  · rw [RegCoeffField.constRegCoeffField_apply, symmPart_eq_smul_add_transpose]
    change (1 / 2 : ℝ) • (M.nu • (1 : Mat d) + (M.nu • (1 : Mat d)).transpose) = M.nu • 1
    rw [Matrix.transpose_smul, Matrix.transpose_one, ← add_smul, smul_smul]
    congr 1
    ring

private theorem shifted_elliptic (M : ABKModel d) (x : Vec d) (j L : ℤ)
    (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) := by
  have ha := coeffField_isUniformlyElliptic M.nu_pos L ω hU
  refine ⟨fun i k ↦ (ha.1 i k).sub (memLp_top_const _), M.nu, M.nu_pos, ?_⟩
  filter_upwards [] with y
  intro ζ
  rw [vecDot_matVecMul_self_eq_symmPart, shifted_symm, smul_matVecMul,
    show matVecMul (1 : Mat d) ζ = ζ from Matrix.one_mulVec ζ, vecDot_smul_right, vecNormSq]

private theorem shifted_add_transpose (M : ABKModel d) (x : Vec d) (j L : ℤ)
    (ω : ℤ → ShellField d) (y : Vec d) :
    let a := coeffField M.nu L ω y - coarseShellAverage x j L ω
    a + matTranspose a = (2 * M.nu) • (1 : Mat d) := by
  intro a
  have h := shifted_symm M x j L ω y
  change symmPart a = _ at h
  rw [symmPart_eq_smul_add_transpose] at h
  have h' := congrArg (fun A : Mat d ↦ (2 : ℝ) • A) h
  norm_num [smul_smul] at h'
  exact h'

private theorem fracSeminorm_and_l2_bound {U : Set (Vec d)} (k : ℤ) (g : Vec d → Vec d)
    {A : ℝ} (hA : 0 ≤ A)
    (h : Prelim.fracFullNorm k U (fun y ↦ g y - volumeAverageVec U g) ≤ ENNReal.ofReal A) :
    Prelim.fracSeminorm (1 / 4) U g < ⊤ ∧
    (3 : ℝ) ^ ((k : ℝ) / 4) * (Prelim.fracSeminorm (1 / 4) U g).toReal ≤ A ∧
    vectorNormalizedL2On U (fun y ↦ g y - volumeAverageVec U g) ≤ A := by
  rw [Prelim.fracFullNorm, Prelim.fracSeminorm_sub_const] at h
  have hs : ENNReal.ofReal ((3 : ℝ) ^ ((k : ℝ) / 4)) *
      Prelim.fracSeminorm (1 / 4) U g ≤ ENNReal.ofReal A :=
    (le_add_left le_rfl).trans h
  have hp : 0 < (3 : ℝ) ^ ((k : ℝ) / 4) := by positivity
  have hfin : Prelim.fracSeminorm (1 / 4) U g ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne'] at hs
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hs)
  have hs' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hA] at hs'
  refine ⟨lt_top_iff_ne_top.2 hfin, hs', ?_⟩
  have hn : ENNReal.ofReal (vectorNormalizedL2On U (fun y ↦ g y - volumeAverageVec U g)) ≤
      ENNReal.ofReal A := (le_add_right le_rfl).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 hn

private theorem fractional_center_bound (M : ABKModel d) (x : Vec d) (k j : ℤ)
    (hkj : k ≤ j) (g : Vec d → Vec d) (hfin : sizeDelta M j (cube x j) g ≠ ⊤)
    (C : ℝ) (hC : 0 < C)
    (hf : ∀ (x : Vec d) (k : ℤ) (g : Vec d → Vec d) (σ : ℝ),
      0 < σ → Prelim.holderHalfSeminorm (cube x k) g ≠ ⊤ →
      MemVectorL2 (cube x k) g ∧
      Prelim.fracFullNorm k (cube x k) (fun y ↦ g y - volumeAverageVec (cube x k) g) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ ((k : ℝ) / 2)) * Prelim.holderHalfSeminorm (cube x k) g ∧
      ENNReal.ofReal (C * (3 : ℝ) ^ ((k : ℝ) / 2)) * Prelim.holderHalfSeminorm (cube x k) g =
        ENNReal.ofReal (C * σ) * Prelim.forcingBudget σ k (cube x k) g) :
    MemVectorL2 (cube x k) g ∧
    Prelim.fracFullNorm k (cube x k) (fun y ↦ g y - volumeAverageVec (cube x k) g) ≤
      ENNReal.ofReal (C * sigmaBar M j * (sizeDelta M j (cube x j) g).toReal) := by
  have hσ := iteration_sigma_pos M j
  have hmono := iteration_holderHalf_mono (concentric_cube_subset x hkj) g
  have hfin' := (hmono.trans_lt (lt_top_iff_ne_top.2
    (iteration_holderHalf_ne_top M j x g hfin))).ne
  rw [iteration_holderHalf_eq_prelim] at hfin'
  obtain ⟨hg, hb, _⟩ := hf x k g (sigmaBar M j) hσ hfin'
  refine ⟨hg, hb.trans ?_⟩
  rw [← iteration_holderHalf_eq_prelim]
  have hpow : (3 : ℝ) ^ ((k : ℝ) / 2) ≤ (3 : ℝ) ^ ((j : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [show (k : ℝ) ≤ j by exact_mod_cast hkj])
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hC.le)) hmono).trans_eq ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ C * sigmaBar M j by positivity), ENNReal.ofReal_toReal hfin,
    sizeDelta, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Lemma 3.7 (gradient small error). At small error the Caccioppoli estimate is bounded by the
outer oscillation and the dimensionless forcing budget. -/
theorem gradient_small_error_le_of_inputs (d : ℕ) [NeZero d]
    (caccioppoli :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) w g →
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
          C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
            (oscillationScaled n (cube y n) w.toFun +
              (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (j L : ℤ) (ω : ℤ → ShellField d)
      (u : H1Function (cube x j)) (g : VectorL2 (cube x j)),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x j) u g →
      sizeDelta M j (cube x j) g < ⊤ →
      homogenizationError x j (1 / 16)
        (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j) < 1 →
      Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x (j - 2)) u.grad ≤
        C * (oscillationScaled j (cube x j) u.toFun + (sizeDelta M j (cube x j) g).toReal) := by
  obtain ⟨A, hA, hc⟩ := caccioppoli
  obtain ⟨B, hB, hf⟩ := Prelim.fracFullNorm_center_le_holderHalf d
  refine ⟨16 * A * max 1 B, by positivity, ?_⟩
  intro M x j L ω u g hu hfin he
  let a := fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω
  let σ := sigmaBar M j
  have hσ := iteration_sigma_pos M j
  let δ := (sizeDelta M j (cube x j) g).toReal
  let e := homogenizationError x j (1 / 16) a σ
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he1 : e < 1 := he
  have ha := shifted_elliptic M x j L ω (Model.cube_isDomain x j).2.1
  have hsym : ∀ᵐ y ∂volume.restrict (cube x j), a y + matTranspose (a y) = (2 * M.nu) • (1 : Mat d) :=
    ae_of_all _ (shifted_add_transpose M x j L ω)
  have heq : IsDivFormWeakSolutionOn a (cube x j) u g :=
    isDivFormWeakSolutionOn_sub_const_of_skew (coarseShellAverage_skew x j L ω) hu
  obtain ⟨_, hb⟩ := fractional_center_bound M x j j le_rfl g hfin.ne B hB hf
  obtain ⟨hft, hfrac, _⟩ := fracSeminorm_and_l2_bound j g (show 0 ≤ B * σ * δ by positivity) hb
  have hfrac' : (3 : ℝ) ^ ((j : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube x j) g).toReal ≤ B * δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
    convert hfrac using 1; ring
  have he4 : (1 + e) ^ 4 ≤ (16 : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith only [he0]) (by linarith only [he1]) _
      _ = _ := by norm_num
  have hm := oscillationScaled_nonneg j (cube x j) u.toFun
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hK : 0 ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  have hsum : oscillationScaled j (cube x j) u.toFun + B * δ ≤
      max 1 B * (oscillationScaled j (cube x j) u.toFun + δ) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hm (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  calc
    _ ≤ A * (1 + e) ^ 4 *
        (oscillationScaled j (cube x j) u.toFun +
          (3 : ℝ) ^ ((j : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube x j) g).toReal) :=
      hc x j M.nu σ M.nu_pos hσ a ha.1 hsym u g hft heq
    _ ≤ A * (1 + e) ^ 4 * (oscillationScaled j (cube x j) u.toFun + B * δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hfrac' _) (by positivity)
    _ ≤ A * 16 * (oscillationScaled j (cube x j) u.toFun + B * δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he4 hA.le) (by positivity)
    _ ≤ A * 16 * (max 1 B * (oscillationScaled j (cube x j) u.toFun + δ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

private theorem zero_mem_cellIndex (d : ℕ) {k j : ℤ} :
    (0 : Fin d → ℤ) ∈ cellIndex d k j := by
  change ((3 : ℝ) ^ k • fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈ openCubeSet (originCube d j)
  simp only [Pi.zero_apply, Int.cast_zero]
  rw [mem_openCubeSet_originCube_iff]
  intro i
  have hp : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
  exact ⟨by simpa using hp, by simpa using hp⟩

private theorem partition_error_at_same_scale (x : Vec d) (k : ℤ) (a : CoeffField d) (σ : ℝ) :
    (⨆ i : {i // i ∈ cellIndex d k k},
      homogenizationError (x + (3 : ℝ) ^ k • fun j ↦ (i.1 j : ℝ)) k (1 / 16) a σ) =
      homogenizationError x k (1 / 16) a σ := by
  have hzero (i : {i // i ∈ cellIndex d k k}) : i.1 = 0 := by
    have hi := i.2
    change ((3 : ℝ) ^ k • fun j ↦ (i.1 j : ℝ)) ∈ openCubeSet (originCube d k) at hi
    rw [mem_openCubeSet_originCube_iff] at hi
    ext j
    have hj := hi j
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ k < (3 : ℝ) ^ k * (i.1 j : ℝ) ∧
      (3 : ℝ) ^ k * (i.1 j : ℝ) < (1 / 2 : ℝ) * (3 : ℝ) ^ k at hj
    have hp : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hl : (-1 : ℝ) / 2 < i.1 j := by
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith only [hj.1]
    have hr : (i.1 j : ℝ) < 1 / 2 := by
      apply lt_of_mul_lt_mul_left _ hp.le
      linarith only [hj.2]
    have hl' : (-1 : ℤ) < i.1 j := by exact_mod_cast (show (-1 : ℝ) < i.1 j by linarith)
    have hr' : i.1 j < (1 : ℤ) := by exact_mod_cast (show (i.1 j : ℝ) < 1 by linarith)
    simp only [Pi.zero_apply]
    omega
  have : Nonempty {i // i ∈ cellIndex d k k} := ⟨⟨0, zero_mem_cellIndex d⟩⟩
  simp only [hzero, Pi.zero_apply, Int.cast_zero, ciSup_const]
  rw [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, add_zero]

private theorem fractional_center_congr_ae {U : Set (Vec d)} (k : ℤ) {g g' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] g') :
    Prelim.fracFullNorm k U (fun y ↦ g y - volumeAverageVec U g) =
      Prelim.fracFullNorm k U (fun y ↦ g' y - volumeAverageVec U g') := by
  have hav := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.volumeAverageVec_congr_ae h
  have hcenter : (fun y ↦ g y - volumeAverageVec U g) =ᵐ[volume.restrict U]
      (fun y ↦ g' y - volumeAverageVec U g') := by
    filter_upwards [h] with y hy
    rw [hy, hav]
  unfold Prelim.fracFullNorm
  rw [Prelim.fracSeminorm_congr_ae _ _ hcenter]
  congr 2
  unfold normalizedL2On volumeAverage
  congr 2
  apply integral_congr_ae
  filter_upwards [hcenter] with y hy
  rw [hy]

/-- Lemma 3.7 (comparison small error). On the inner cube the replacement defect is bounded by the
truncated error times the gradient scale and by the outer forcing budget. -/
theorem comparison_small_error_le_of_inputs (d : ℕ) [NeZero d]
    (inherit :
      ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
        (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
        (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
        (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
        (_hs : 0 < s) (_hst : s ≤ t)
        (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
        let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
        Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
          homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
          homogenizationError y l s a σ ≤
            (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (partition :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (_hc : c ≤ n),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) u g →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
        HasZeroTraceDifferenceOn (cube y n) u v →
        let B := ⨆ j : {j // j ∈ cellIndex d c n},
          homogenizationError (y + (3 : ℝ) ^ c • fun i ↦ (j.1 i : ℝ)) c (1 / 16) a σ
        (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
          C * homogenizationError y n (1 / 16) a σ *
            Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
          C * σ⁻¹ * (B * (1 + B) *
            (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
            vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x : Vec d) (j L : ℤ) (ω : ℤ → ShellField d)
      (u : H1Function (cube x j)) (g : VectorL2 (cube x j)) (v : H1Function (cube x (j - 2))),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x j) u g →
      sizeDelta M j (cube x j) g < ⊤ →
      homogenizationError x j (1 / 16)
        (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j) < 1 →
      IsWeaklyHarmonicOn (cube x (j - 2)) v →
      HasZeroTraceDifferenceOn (cube x (j - 2))
        (u.restrict (Model.cube_isDomain x (j - 2)).1 (concentric_cube_subset x (by omega))) v →
      (3 : ℝ) ^ (-(j - 2)) * normalizedL2On (cube x (j - 2)) (fun y ↦ u y - v y) ≤
        C * homogenizationError x j (1 / 16)
          (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j) *
          Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x (j - 2)) u.grad +
        C * (sizeDelta M j (cube x j) g).toReal := by
  obtain ⟨A, hA, hp⟩ := partition
  obtain ⟨F, hF, hf⟩ := Prelim.fracFullNorm_center_le_holderHalf d
  let K := (3 : ℝ) ^ (1 / 8 : ℝ)
  have hK : 0 < K := by positivity
  refine ⟨A * (K + (K * (1 + K) + 1) * F), by positivity, ?_⟩
  intro M x j L ω u g v hu hfin he hv htrace
  let a := fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω
  let σ := sigmaBar M j
  let Q := cube x (j - 2)
  let δ := (sizeDelta M j (cube x j) g).toReal
  let ε := homogenizationError x j (1 / 16) a σ
  let B := homogenizationError x (j - 2) (1 / 16) a σ
  have hσ := iteration_sigma_pos M j
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hε' : ε < 1 := he
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : B ≤ K * ε := by
    have h := (inherit x j (j - 2) (by omega) 0 (zero_mem_cellIndex d) a
      (shifted_elliptic M x j L ω (Model.cube_isDomain x j).2.1) M.nu σ
      (1 / 16) (1 / 16) M.nu_pos hσ (by norm_num) le_rfl
      (ae_of_all _ (shifted_symm M x j L ω))).2.2
    simp only [Pi.zero_apply, Int.cast_zero, sub_sub_cancel] at h
    rw [show (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl, smul_zero, add_zero] at h
    convert h using 2
    norm_num [K]
  have hBK : B ≤ K := hB'.trans (mul_le_of_le_one_right hK.le hε'.le)
  have hsub : Q ⊆ cube x j := concentric_cube_subset x (by omega)
  let w := u.restrict (Model.cube_isDomain x (j - 2)).1 hsub
  have hEq : IsDivFormWeakSolutionOn a Q w g :=
    isDivFormWeakSolutionOn_restrict (Model.cube_isDomain x (j - 2)).1 hsub
      (isDivFormWeakSolutionOn_sub_const_of_skew (coarseShellAverage_skew x j L ω) hu)
  obtain ⟨hg, hfrac⟩ := fractional_center_bound M x (j - 2) j (by omega) g hfin.ne F hF hf
  let G := hg.toLp g
  have hG : G =ᵐ[volume.restrict Q] g := hg.coeFn_toLp
  have hEqG : IsDivFormWeakSolutionOn a Q w G := by
    intro φ
    rw [hEq φ]
    congr 1
    apply integral_congr_ae
    filter_upwards [hG] with y hy
    rw [hy]
  have : IsFiniteMeasure (volumeMeasureOn Q) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain x (j - 2)).2.1.measure_lt_top.ne
  let gbar := volumeAverageVec Q G
  let Gbar : VectorL2 Q := (memVectorL2_const gbar).toLp (fun _ ↦ gbar)
  have hGb : Gbar =ᵐ[volume.restrict Q] fun _ ↦ gbar := (memVectorL2_const gbar).coeFn_toLp
  have hvEq : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) Q v Gbar := by
    intro φ
    have heq : (∫ y in Q, vecDot (Gbar y) (φ.toH1Function.grad y)) =
        ∫ y in Q, vecDot gbar (φ.toH1Function.grad y) := by
      apply integral_congr_ae
      filter_upwards [hGb] with y hy
      rw [hy]
    simp only [smul_matVecMul, show ∀ z : Vec d, matVecMul (1 : Mat d) z = z from Matrix.one_mulVec,
      vecDot_smul_left, integral_const_mul, heq,
      integral_vecDot_const_zeroTraceGrad_eq_zero, neg_zero]
    have hzero : (∫ y in Q, vecDot (v.grad y) (φ.grad y)) = 0 := hv φ
    rw [hzero, mul_zero]
  have hb : Prelim.fracFullNorm (j - 2) Q (fun y ↦ G y - volumeAverageVec Q G) ≤
      ENNReal.ofReal (F * σ * δ) :=
    (fractional_center_congr_ae (j - 2) hG).le.trans hfrac
  have hA0 : 0 ≤ F * σ * δ := by positivity
  obtain ⟨hft, _, hl2⟩ := fracSeminorm_and_l2_bound (j - 2) G hA0 hb
  have hfull := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hA0] at hfull
  have hl2' : vectorNormalizedL2On Q (fun y ↦ G y - Gbar y) ≤ F * σ * δ := by
    refine le_trans (le_of_eq ?_) hl2
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    congr 2
    apply integral_congr_ae
    filter_upwards [hGb] with y hy
    rw [hy]
  have ha := shifted_elliptic M x j L ω (Model.cube_isDomain x (j - 2)).2.1
  have hsym : ∀ᵐ y ∂volume.restrict Q, a y + matTranspose (a y) = (2 * M.nu) • (1 : Mat d) :=
    ae_of_all _ (shifted_add_transpose M x j L ω)
  have hh := hp x (j - 2) M.nu σ M.nu_pos hσ a ha.1 hsym w v G Gbar (j - 2) le_rfl
    hft hEqG hvEq htrace
  simp only [partition_error_at_same_scale] at hh
  change (3 : ℝ) ^ (-(j - 2)) * normalizedL2On Q (fun y ↦ u y - v y) ≤
    A * B * Real.sqrt (M.nu / σ) * vectorNormalizedL2On Q u.grad +
      A * σ⁻¹ * (B * (1 + B) * (Prelim.fracFullNorm (j - 2) Q
        (fun y ↦ G y - volumeAverageVec Q G)).toReal +
        vectorNormalizedL2On Q (fun y ↦ G y - Gbar y)) at hh
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hgrad : 0 ≤ vectorNormalizedL2On Q u.grad := normalizedL2On_nonneg .. 
  have hB1 : B * (1 + B) ≤ K * (1 + K) := by gcongr
  have hforce : B * (1 + B) * (Prelim.fracFullNorm (j - 2) Q
      (fun y ↦ G y - volumeAverageVec Q G)).toReal + vectorNormalizedL2On Q (fun y ↦ G y - Gbar y) ≤
      (K * (1 + K) + 1) * (F * σ * δ) := by
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul hB1 hfull ENNReal.toReal_nonneg (by positivity)) hl2'
  calc
    _ ≤ A * B * Real.sqrt (M.nu / σ) * vectorNormalizedL2On Q u.grad +
      A * σ⁻¹ * (B * (1 + B) * (Prelim.fracFullNorm (j - 2) Q
        (fun y ↦ G y - volumeAverageVec Q G)).toReal +
        vectorNormalizedL2On Q (fun y ↦ G y - Gbar y)) := hh
    _ ≤ A * (K * ε) * Real.sqrt (M.nu / σ) * vectorNormalizedL2On Q u.grad +
      A * σ⁻¹ * ((K * (1 + K) + 1) * (F * σ * δ)) := by gcongr
    _ = A * K * ε * Real.sqrt (M.nu / σ) * vectorNormalizedL2On Q u.grad +
      A * ((K * (1 + K) + 1) * F) * δ := by
        field_simp [show σ ≠ 0 from hσ.ne']
    _ ≤ _ := by
      change _ ≤ (A * (K + (K * (1 + K) + 1) * F)) * ε *
        Real.sqrt (M.nu / σ) * vectorNormalizedL2On Q u.grad +
        (A * (K + (K * (1 + K) + 1) * F)) * δ
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left hK.le

end AZCondensed.Local.Iteration
