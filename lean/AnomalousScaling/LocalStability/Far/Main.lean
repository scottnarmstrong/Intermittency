module

public import AnomalousScaling.LocalStability.Far.Measurable
public import AnomalousScaling.LocalStability.Defs.Weight
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.LocalStability.Defs.Region
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.LocalStability.Far.Chain
import AnomalousScaling.LocalStability.Far.Energy
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.LocalStability.Far.Moment
import AnomalousScaling.LocalStability.Far.Shells
import AnomalousScaling.LocalStability.Far.Tail
import AnomalousScaling.LocalStability.Far.Weighted
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Sigma
import Algsuperdiff.Section3.Cutoff.Control
import Algsuperdiff.Section3.Provider.Base.AnnealedPlateau

/-!
# The far adjoint

AZ Lemma `l.loc.far` (`sections/12-local-stability.tex:351–389`).
The conditional-weight estimate uses the small-error event, the deterministic
cap and the decay along the adjoint-difference chain.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

private theorem far_block_decay {κ γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) {j h : ℕ}
    (hj : 1 ≤ (j : ℝ) * κ) (hh : (h : ℤ) = blockLength κ γ) :
    (3 : ℝ) ^ (-((j * h : ℕ) : ℝ)) ≤ γ := by
  have hb := Range.three_rpow_neg_block_length_le hγ hγ₁ hh
  rw [Nat.cast_mul, show -((j : ℝ) * h) = -(h : ℝ) * j by ring,
    Real.rpow_mul zero_le_three, Real.rpow_natCast]
  calc
    _ ≤ (γ ^ κ) ^ j := pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) hb j
    _ = γ ^ ((j : ℝ) * κ) := by rw [← Real.rpow_mul_natCast hγ.le, mul_comm κ]
    _ ≤ γ := (Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ hj).trans_eq (Real.rpow_one _)

/-- **The far adjoint** (AZ Lemma `l.loc.far`). For the two adjoints of Lemma
`l.loc.exact`, the far energy and fresh shell sum are measurable for
`𝒢_i ∨ 𝓕_{(L',m]}`. The far energy is uniformly bounded almost surely and its
drift-corrected second moment is of order `γ` for every weight `1 + w`, with `w` of mean one
and measurable for `𝓕_{≤L'}(closure W')`. -/
theorem exists_loc_far_of_weight (d j : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : 0 < cstar) (hκ : 2 / 3 < κ ∧ κ < 1) (hj : 8 < (j : ℝ) * κ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (n L' L m : ℤ), n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m →
      L - L' = (j * h : ℕ) → m - L = (h : ℤ) → farOffset d + 3 ≤ L - L' →
      ∀ (i : pairIndex d n L' L m) (ζ : Vec d), Book.Ch02.vecNorm ζ = 1 →
      let z := latticePt n i.1.1
      let z' := latticePt n i.1.2
      let W := cube z L
      let W' := cube z' L'
      let U := cube (0 : Vec d) m
      ∀ (φ : (ℤ → ShellField d) → ZeroTraceSobolev W)
        (φp : (ℤ → ShellField d) → ZeroTraceSobolev U),
      (∀ ω, IsWeakSolution W (fun x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict W).toLp _) (φ ω)) →
      (∀ ω, IsWeakSolution U
        (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict U).toLp _) (φp ω)) →
      let Dψ := fun ω x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x
      let ε := fun ω ↦ ((farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ)).toReal
      let F := fun ω : ℤ → ShellField d ↦ shellSum γ
        (fun k ↦ (Root.shellSize γ k W (ω k)).toReal) L m
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε ∧
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] F ∧
      (∀ᵐ ω ∂M.P.toMeasure, (farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C) ∧
      ∀ w : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaLE M L' (closure W')] w →
        ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
        (∫⁻ ω, (1 + w ω) * ENNReal.ofReal ((ε ω +
          Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ)) * F ω) ^ 2) ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C * γ) := by
  obtain ⟨ca, Cb, γb, hca, hCb, hγb, hbound⟩ := exists_loc_far_bound d hd hc
  obtain ⟨Ct, γt, hCt, hγt, htail⟩ := exists_loc_far_bad_event_le d j hc hca
  obtain ⟨Ke, γe, hKe, hγe, hcap⟩ := exists_loc_far_energy_cap d hc
  obtain ⟨Kf, hKf, hFm⟩ := exists_loc_far_shellSum_moment d
  obtain ⟨_, γs, _, hγs, hroot⟩ := Root.sigmaBar_root_bounds d hc
  let B := 1 + Real.sqrt Ke + Cb
  let D := 2 * B ^ 2 * (1 + 4 * Kf) + B ^ 2 * Ct
  let C := B + 4 * (D + Kf)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨γh, hγh, hγh₁, hlength⟩ := Range.exists_block_length_threshold hκ.1
    1 (a := 1) one_pos 4 (c' := 1) one_pos
  refine ⟨C, min (min γb γt) (min γe (min γs γh)), by dsimp [C]; positivity,
    lt_min (lt_min hγb hγt) (lt_min hγe (lt_min hγs hγh)), ?_⟩
  intro γ M hM hR hγ h hh n L' L m hs hgap hfresh hspan i ζ hζ
    z z' W W' U φ φp hφ hφp Dψ ε F
  have hγb' := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγt' := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγe' := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγt₂ := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγs' := hγt₂.trans (min_le_left _ _)
  have hγh' := hγt₂.trans (min_le_right _ _)
  have hγ₁ := hγh'.trans hγh₁
  have hγpos : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hh₀', hh₄'⟩ := hlength γ hγpos hγh' h hh
  have hh₀ : 1 ≤ h := by exact_mod_cast hh₀'
  have hh₄ : γ * (h : ℝ) ^ 4 ≤ 1 := by simpa only [Real.rpow_one, Real.rpow_ofNat] using hh₄'
  have hmono (k l : ℤ) (hkl : k ≤ l) : sigmaBar M k ≤ 2 * sigmaBar M l :=
    (hroot M hM.2.1 (hM.1 ▸ hγs') k l hkl).2.1
  have hlo : ∃ c > 0, ∀ k, c ≤ sigmaBar M k :=
    ⟨M.nu, M.nu_pos, fun k ↦ (Provider.Base.annealedPlateau M k).1⟩
  have hhi : ∃ B, ∀ k ≤ L' + 1, sigmaBar M k ≤ B :=
    ⟨2 * sigmaBar M (L' + 1), fun k hk ↦ hmono k _ hk⟩
  have hz : z' ∈ cube z (L - 2) := by
    have hh' : z' - z = latticePt n (i.1.2 - i.1.1) := by
      funext k
      simp [z, z', latticePt, mul_sub]
    change z' ∈ cube z (L - 2)
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, hh']
    exact i.2.2.2
  have hz₀ : z ∈ cube (0 : Vec d) (m - 2) := by
    have hh : z ∈ openCubeSet (originCube d (m - 2)) := i.2.1.2
    rw [cube, zero_vadd]
    exact hh
  have hWU : W ⊆ U :=
    (compare_cube_mono z (by omega : L ≤ m - 1)).trans (loc_far_top_subset_child hz₀)
  have hW' : W' ⊆ W := by
    have hoff : 0 ≤ farOffset d := by
      have hh' : 0 ≤ ⌈Real.logb 3 (Real.sqrt d)⌉ := Int.ceil_nonneg
        (Real.logb_nonneg (by norm_num) (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le (n := d))))
      unfold farOffset
      omega
    exact (compare_cube_mono z' (by omega : L' ≤ L - 1)).trans (loc_far_top_subset_child hz)
  have hpatch : patch W' L' ⊆ W :=
    (subset_closure.trans (closure_patch_subset_cube hz hspan))
  have hεm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε :=
    ((measurable_loc_farEnergySq M hs i hlo hhi hW' hWU ζ hpatch φ φp hφ hφp).pow_const
      (1 / 2 : ℝ)).ennreal_toReal
  obtain ⟨hFm', hFm₀, hFm₂⟩ := hFm γ M hM.1 z L m
  have hFjoint : Measurable[farSigma M i ⊔ sigmaIoc M L' m] F :=
    hFm'.mono ((Block.blk_shellSigma_mono M (Set.Ioc_subset_Ioc hs.2.1 le_rfl)).trans le_sup_right) le_rfl
  have hWa := isOpenBoundedConvexDomain_cube z L
  have hUa := isOpenBoundedConvexDomain_cube (0 : Vec d) m
  have hcap' (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω) :
      farEnergySq (sigmaBar M) W' L' (Dψ ω) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt Ke) := by
    have hh := hcap γ M hM hγe' hlo hhi hs.2.1 hW' hWU hpatch hω hζ (φ ω) (φp ω)
      ((readoutAdjoint_iff_isWeakSolution hWa hW' _ ζ (φ ω)).2 (hφ ω))
      ((readoutAdjoint_iff_isWeakSolution hUa (hW'.trans hWU) _ ζ (φp ω)).2 (hφp ω))
    refine (ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hKe (by norm_num), ← Real.sqrt_eq_rpow]
  have hae := Cutoff.ae_lowerTailGood M
  refine ⟨hεm, hFjoint, hae.mono fun ω hω ↦ (hcap' ω hω).trans
    (ENNReal.ofReal_le_ofReal (by dsimp [C, B]; linarith only [hCb, add_nonneg hD hKf])), ?_⟩
  obtain ⟨-, hEm, htail'⟩ := htail γ M hM hR hγt' h hh₄ n L' L m hs hgap i
  let T := fun ω ↦ ∑ l ∈ Finset.Icc (farScale d L') (L - 1),
    (locModifiedError M z' L' L L l ω + locModifiedError M z' L' L m l ω)
  let G := {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω}
  let S := {ω : ℤ → ShellField d | T ω ≤ ca} ∩ G
  let ε₀ := G.indicator ε
  have hGm : MeasurableSet G := Cutoff.measurableSet_lowerTailGoodSet d
  have hSm : MeasurableSet S := (measurableSet_le hEm measurable_const).inter hGm
  have hSc : M.P.toMeasure Sᶜ ≤ ENNReal.ofReal (Ct * γ) := by
    change M.P.toMeasure ({ω | T ω ≤ ca} ∩ G)ᶜ ≤ _
    rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [show M.P.toMeasure Gᶜ = 0 from ae_iff.1 hae, add_zero]
    simpa only [Set.compl_ofPred, not_le] using htail'
  have hε₀ (ω : ℤ → ShellField d) : 0 ≤ ε₀ ω := Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  have hεcap (ω : ℤ → ShellField d) : ε₀ ω ≤ B := by
    change G.indicator ε ω ≤ B
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      refine (ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (hcap' ω hω)).trans ?_
      dsimp [B]
      linarith only [hCb]
    · rw [Set.indicator_of_notMem hω]
      exact hB.le
  have hεgood (ω : ℤ → ShellField d) (hω : ω ∈ S) :
      ε₀ ω ≤ B * (3 : ℝ) ^ (((j * h : ℕ) : ℝ) / 8) *
        ((3 : ℝ) ^ (-(d : ℝ) * (j * h : ℕ) / 2) +
          Real.sqrt γ * (1 + ((j * h : ℕ) : ℝ)) * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ)) * F ω) := by
    change G.indicator ε ω ≤ _
    rw [Set.indicator_of_mem hω.2]
    have hb := hbound γ M hM hγb' hspan hs.2.2 hz hWU ω hω.2 hω.1 ζ hζ (φ ω) (φp ω)
      (hφ ω) (hφp ω)
    have hgap' : (L : ℝ) - L' = (j * h : ℕ) := by exact_mod_cast hgap
    change farEnergySq (sigmaBar M) W' L' (Dψ ω) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Cb * (3 : ℝ) ^ (((L : ℝ) - L') / 8) *
        ((3 : ℝ) ^ (-(d : ℝ) * ((L : ℝ) - L') / 2) +
          Real.sqrt γ * (1 + ((L : ℝ) - L')) *
            (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) * F ω)) at hb
    rw [hgap'] at hb
    have hF (ω : ℤ → ShellField d) : 0 ≤ F ω :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
    have hK : 0 ≤ (3 : ℝ) ^ (-(d : ℝ) * (j * h : ℕ) / 2) +
        Real.sqrt γ * (1 + ((j * h : ℕ) : ℝ)) * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ)) * F ω :=
      add_nonneg (Real.rpow_nonneg zero_le_three _) (mul_nonneg (by positivity) (hF ω))
    have hZ := Real.rpow_nonneg (zero_le_three : (0 : ℝ) ≤ 3) (((j * h : ℕ) : ℝ) / 8)
    refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hCb.le hZ) hK) hb).trans ?_
    have h : Cb ≤ B := by dsimp [B]; linarith only [Real.sqrt_nonneg Ke]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hZ) hK
  have hε₂ := loc_far_second_moment_of_good_event M.P.toMeasure hSm (n := j * h) hd hγpos.le
    (hγ₁.trans (by norm_num)) hKf hCt hFm₀ hε₀ hεcap hFm₂ hSc
    (far_block_decay hγpos (hγ₁.trans (by norm_num)) (by linarith only [hj]) hh) hεgood
  have hcongr : (∫⁻ ω, ENNReal.ofReal (ε₀ ω ^ 2) ∂M.P.toMeasure) =
      ∫⁻ ω, ENNReal.ofReal (ε ω ^ 2) ∂M.P.toMeasure :=
    lintegral_congr_ae (hae.mono fun ω hω ↦ by
      change ENNReal.ofReal (ε₀ ω ^ 2) = ENNReal.ofReal (ε ω ^ 2)
      rw [show ε₀ ω = ε ω from Set.indicator_of_mem hω _])
  rw [hcongr] at hε₂
  let a := Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ))
  have ha : a ^ 2 ≤ γ := by
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt hγpos.le]
    refine mul_le_of_le_one_right hγpos.le (pow_le_one₀ (Real.rpow_nonneg zero_le_three _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hγ₁]) (Nat.cast_nonneg _)
  intro w hwm hw1
  refine (lintegral_loc_far_weighted_le_of_weight M hM i hwm hw1 hεm hFjoint a).trans ?_
  have haF : 4 * ENNReal.ofReal (a ^ 2) * (∫⁻ ω,
      ENNReal.ofReal (F ω ^ 2) ∂M.P.toMeasure) ≤ 4 * ENNReal.ofReal γ * ENNReal.ofReal Kf :=
    (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ha) _) _).trans
      (mul_le_mul_right hFm₂ _)
  refine (add_le_add (mul_le_mul_right hε₂ _) haF).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * γ),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [C]; nlinarith only [mul_nonneg hB.le hγpos.le])

/-- The far adjoint for the weights of the cell vectors. -/
theorem exists_loc_far_of_one_le (d j : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) (hj : 8 < (j : ℝ) * κ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (n L' L m : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m),
      L - L' = (j * h : ℕ) → m - L = (h : ℤ) → farOffset d + 3 ≤ L - L' →
      ∀ (i : pairIndex d n L' L m) (e e' : Vec d) (p : ℝ),
      Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 → 1 ≤ p →
      0 < structureFunction M n e e' p L' → structureFunction M n e e' p L' < ⊤ →
      ∀ (ζ : Vec d), Book.Ch02.vecNorm ζ = 1 →
      let z := latticePt n i.1.1
      let z' := latticePt n i.1.2
      let W := cube z L
      let W' := cube z' L'
      let U := cube (0 : Vec d) m
      ∀ (φ : (ℤ → ShellField d) → ZeroTraceSobolev W)
        (φp : (ℤ → ShellField d) → ZeroTraceSobolev U),
      (∀ ω, IsWeakSolution W (fun x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict W).toLp _) (φ ω)) →
      (∀ ω, IsWeakSolution U
        (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict U).toLp _) (φp ω)) →
      let Dψ := fun ω x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x
      let ε := fun ω ↦ ((farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ)).toReal
      let F := fun ω : ℤ → ShellField d ↦ shellSum γ
        (fun k ↦ (Root.shellSize γ k W (ω k)).toReal) L m
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε ∧
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] F ∧
      (∀ᵐ ω ∂M.P.toMeasure, (farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C) ∧
      (∫⁻ ω, (1 + locWeight M n e e' p hs.1 i.1.2 ω) *
        ENNReal.ofReal ((ε ω +
          Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ)) * F ω) ^ 2) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * γ) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := exists_loc_far_of_weight d j hd hc.1 hκ hj
  refine ⟨C, min γ₀ (1 / 256), hC, lt_min hγ₀ (by norm_num), ?_⟩
  intro γ M hM hR hγ h hh n L' L m hs hgap hfresh hspan i e e' p he he' hp hS₀ hS ζ hζ
    z z' W W' U φ φp hφ hφp
  obtain ⟨h1, h2, h3, h4⟩ := H γ M hM hR (hγ.trans (min_le_left _ _)) h hh n L' L m hs hgap hfresh
    hspan i ζ hζ φ φp hφ hφp
  exact ⟨h1, h2, h3, h4 _ (measurable_locWeight M n e e' p (zero_le_one.trans hp) hs.1 i.1.2)
    (lintegral_locWeight_of_one_le hc
      ⟨hM.1 ▸ M.shellPrefix.gamma_pos, hγ.trans (min_le_right _ _)⟩ M hM hR n he he' hp hs.1 i.1.2
      hS₀ hS)⟩

/-- The order-two specialization. -/
theorem exists_loc_far (d j : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) (hj : 8 < (j : ℝ) * κ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∀ (n L' L m : ℤ) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m),
      L - L' = (j * h : ℕ) → m - L = (h : ℤ) → farOffset d + 3 ≤ L - L' →
      ∀ (i : pairIndex d n L' L m) (e e' : Vec d) (p : ℝ),
      Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 → 2 ≤ p →
      0 < structureFunction M n e e' p L' → structureFunction M n e e' p L' < ⊤ →
      ∀ (ζ : Vec d), Book.Ch02.vecNorm ζ = 1 →
      let z := latticePt n i.1.1
      let z' := latticePt n i.1.2
      let W := cube z L
      let W' := cube z' L'
      let U := cube (0 : Vec d) m
      ∀ (φ : (ℤ → ShellField d) → ZeroTraceSobolev W)
        (φp : (ℤ → ShellField d) → ZeroTraceSobolev U),
      (∀ ω, IsWeakSolution W (fun x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict W).toLp _) (φ ω)) →
      (∀ ω, IsWeakSolution U
        (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict U).toLp _) (φp ω)) →
      let Dψ := fun ω x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x
      let ε := fun ω ↦ ((farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ)).toReal
      let F := fun ω : ℤ → ShellField d ↦ shellSum γ
        (fun k ↦ (Root.shellSize γ k W (ω k)).toReal) L m
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε ∧
      Measurable[farSigma M i ⊔ sigmaIoc M L' m] F ∧
      (∀ᵐ ω ∂M.P.toMeasure, (farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C) ∧
      (∫⁻ ω, (1 + locWeight M n e e' p hs.1 i.1.2 ω) *
        ENNReal.ofReal ((ε ω +
          Real.sqrt γ * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ)) * F ω) ^ 2) ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * γ) := by
  have H := exists_loc_far_of_one_le d j hd hc hκ hj
  revert H
  gcongr
  exact one_le_two

end AnomalousScaling.LocalStability
