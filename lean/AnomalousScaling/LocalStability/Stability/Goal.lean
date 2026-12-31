module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.LocalStability.Meas.Mean
public import AnomalousScaling.LocalStability.Collar.Insert
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.LocalStability.Defs.Region
import AnomalousScaling.LocalStability.Energies.Main
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.LocalStability.Far.Main
import AnomalousScaling.LocalStability.Pairings.Main
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.SecondOrder.Slopes.Data
import Algsuperdiff.Section3.Provider.Base.AnnealedPlateau
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The goal of local stability

AZ, proof of Theorem `t.stability`, `sections/12-local-stability.tex:474-488`: display
`(e.loc.goal)`, `E[(1 + w) |ζ·(Σ_i - Σ̃_i)ξ|] ≤ C p γ`, from the two pairings
(`l.loc.pairings`), the far adjoint (`l.loc.far`), the weighted energies (`p.loc.energies`)
and the Cauchy–Schwarz inequality for `(1 + w) dP`.

The adjoint solutions of Lemma `l.loc.exact` are produced with `solutionZeroTrace`, and the two
bounds on `σ̄_l` which make the modified fields elliptic are `σ̄_l ≥ ν` and
`σ̄_k ≤ 2 σ̄_l` for `k ≤ l`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- The Cauchy–Schwarz inequality for the measure `v dμ`. -/
theorem stability_lintegral_mul_sqrt_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {v f g : α → ℝ≥0∞} (hv : AEMeasurable v μ) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, v x * (f x * g x ^ (1 / 2 : ℝ)) ∂μ ≤
      (∫⁻ x, v x * f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, v x * g x ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    ((hv.mul (hf.pow_const 2)).pow_const (1 / 2 : ℝ)) ((hv.mul hg).pow_const (1 / 2 : ℝ))
  have h2 (y : ℝ≥0∞) : (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, h2] at h
  refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) h
  have hf2 : (f x ^ 2) ^ (1 / 2 : ℝ) = f x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hvv : v x ^ (1 / 2 : ℝ) * v x ^ (1 / 2 : ℝ) = v x := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    hf2, mul_mul_mul_comm, hvv]

/-- **`(e.loc.goal)`** (`12:474-488`), from Theorem `t.two.level`(a), for a family
of classes of weights of mean one with the moment bounds at the children at the choice `P` of the
parameters; `c₀` does not depend on the class. The comparators and the inclusions of
the cubes do not depend on the weight. Here `b` is the source's
`b - 1 - j`, so that `L' = m_b`, and `jh = L - L'`. -/
theorem exists_loc_goal_of_weight (d j : ℕ) [NeZero d]
    (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hj : 8 < (j : ℝ) * κ) {Nstar : ℕ} (hNstar : j + 2 ≤ Nstar) :
    ∀ᶠ P in choices d cstar κ Nstar, ∀ (Λ : Type*) (𝒲 : Λ → WeightClass d κ),
      ChildMomentsAt 𝒲 cstar P →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
    ∀ (L' L m : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
      L - L' = j * blockLength κ M.gamma → m - L = blockLength κ M.gamma →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    ∃ (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
      (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
      (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m),
    ∀ w ∈ 𝒲 t M p n r b i.1.2,
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
    ∀ ζ ξ : Vec d, vecNorm ζ = 1 → vecNorm ξ = 1 →
      ∫⁻ ω, (1 + w ω) * ENNReal.ofReal |vecDot ζ (matVecMul (coarseSlope M hs i ω -
        modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ)|
          ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (C * p * M.gamma) := by
  obtain ⟨Cp, γp, hCp, hγp, M₀, HP⟩ := exists_loc_pairings d hc.1
  obtain ⟨Cf, γf, hCf, hγf, HF⟩ := exists_loc_far_of_weight d j hd hc.1 hκ hj
  filter_upwards [exists_loc_energies_of_weight d hd cstar κ hc hκ j M₀ hj hNstar] with P HE Λ 𝒲 h𝒲
  obtain ⟨c₀, hc₀, HE⟩ := HE Λ 𝒲 h𝒲
  obtain ⟨_, γs, _, hγs, hroot⟩ := Root.sigmaBar_root_bounds d hc.1
  obtain ⟨γh, hγh, -, hlength⟩ := Range.exists_block_length_threshold hκ.1
    ((farOffset d + 3 : ℤ) : ℝ) (a := 1) one_pos 0 (c' := 1) one_pos
  refine ⟨c₀, hc₀.1, hc₀.2, fun t ↦ ?_⟩
  obtain ⟨Ce, hCe, HE⟩ := HE t
  set K : ℝ := Cp * (√(4 * Ce) + √(2 * Ce * Cf)) with hK
  refine ⟨max 1 K, le_max_left _ _, fun c hc0 hcc ↦ ?_⟩
  obtain ⟨γe, hγe, HE⟩ := HE c ⟨hc0, hcc⟩
  refine ⟨min γe (min γp (min γf (min γs γh))),
    lt_min hγe.1 (lt_min hγp (lt_min hγf (lt_min hγs hγh))),
    (min_le_left _ _).trans hγe.2, ?_⟩
  intro γ p hrange M hM hR n r b hb L' L m hL' hgap hfresh hs i
  obtain ⟨hγ0, hγ, hp, hpc⟩ := hrange
  dsimp only at hγ0 hγ hp hpc
  have hγe' : γ ≤ γe := hγ.trans (min_le_left _ _)
  have hγ1 := hγ.trans (min_le_right _ _)
  have hγp' : γ ≤ γp := hγ1.trans (min_le_left _ _)
  have hγ2 := hγ1.trans (min_le_right _ _)
  have hγf' : γ ≤ γf := hγ2.trans (min_le_left _ _)
  have hγ3 := hγ2.trans (min_le_right _ _)
  have hγs' : γ ≤ γs := hγ3.trans (min_le_left _ _)
  have hγh' : γ ≤ γh := hγ3.trans (min_le_right _ _)
  have hγ256 : γ ≤ 1 / 256 := hγe'.trans hγe.2
  -- the block length
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (h : ℤ) = blockLength κ γ :=
    ⟨_, Int.toNat_of_nonneg (Int.ceil_nonneg
      (mul_nonneg (le_trans (by norm_num) hκ.1.le) (abs_nonneg _)))⟩
  have hgamma : M.gamma = γ := hM.1
  have hgap' : L - L' = (j * h : ℕ) := by rw [hgap, hgamma, ← hh, Nat.cast_mul]
  have hfresh' : m - L = (h : ℤ) := by rw [hfresh, hgamma, hh]
  have hspan : farOffset d + 3 ≤ L - L' := by
    have h1 : farOffset d + 3 ≤ (h : ℤ) := by exact_mod_cast (hlength γ hγ0 hγh' h hh).1
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
      rw [h0, Nat.cast_zero, zero_mul] at hj
      norm_num at hj
    rw [hgap', Nat.cast_mul]
    exact h1.trans (le_mul_of_one_le_left (Int.natCast_nonneg h) (by exact_mod_cast hj1))
  -- the comparators and the cubes
  have hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l :=
    ⟨M.nu, M.nu_pos, fun l ↦ (Provider.Base.annealedPlateau M l).1⟩
  have hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B :=
    ⟨2 * sigmaBar M (L' + 1), fun l hl ↦ (hroot M hM.2.1 (hM.1 ▸ hγs') l _ hl).2.1⟩
  have h0 : latticePt n (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext k
    simp [latticePt]
  have h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L :=
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m :=
    h0 ▸ (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  refine ⟨hlo, hhi, h₁, h₂, fun w hw𝒲 hwσ hw1 ζ ξ hζ hξ ↦ ?_⟩
  -- the adjoint solutions of `l.loc.exact`
  set W := cube (latticePt n i.1.1) L with hW
  set W' := cube (latticePt n i.1.2) L' with hW'
  set U := cube (0 : Vec d) m with hU
  have haW (ω : ℤ → ShellField d) : IsUniformlyElliptic W
      (fun x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)) :=
    isUniformlyElliptic_matTranspose
      (isUniformlyElliptic_patchCoeff M.nu_pos hlo hhi (cube_isDomain _ L).2.1)
  have haU (ω : ℤ → ShellField d) : IsUniformlyElliptic U
      (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)) :=
    isUniformlyElliptic_matTranspose
      (isUniformlyElliptic_patchCoeffFine M.nu_pos hlo hhi (cube_isDomain 0 m).2.1)
  obtain ⟨φ, hφ⟩ : ∃ φ : (ℤ → ShellField d) → ZeroTraceSobolev W, ∀ ω, IsWeakSolution W
      (fun x ↦ matTranspose (patchCoeff M.nu (sigmaBar M) W' L' L ω x)) 0
      (((memLp_readoutFlux (latticePt n i.1.2) L' ζ).restrict W).toLp _) (φ ω) :=
    ⟨fun ω ↦ solutionZeroTrace W (cube_isDomain _ L) _ (haW ω) 0 _,
      fun ω ↦ (eq_solution_iff _ _ _ (haW ω) _ _ _).1 rfl⟩
  obtain ⟨φp, hφp⟩ : ∃ φp : (ℤ → ShellField d) → ZeroTraceSobolev U, ∀ ω, IsWeakSolution U
      (fun x ↦ matTranspose (patchCoeffFine M.nu (sigmaBar M) W' L' L m ω x)) 0
      (((memLp_readoutFlux (latticePt n i.1.2) L' ζ).restrict U).toLp _) (φp ω) :=
    ⟨fun ω ↦ solutionZeroTrace U (cube_isDomain 0 m) _ (haU ω) 0 _,
      fun ω ↦ (eq_solution_iff _ _ _ (haU ω) _ _ _).1 rfl⟩
  -- the far adjoint and the weighted energies
  obtain ⟨hεm, hFm, hcap, hfar⟩ := HF γ M hM hR hγf' h hh n L' L m hs hgap' hfresh' hspan i
    ζ hζ φ φp hφ hφp
  replace hfar := hfar w hwσ hw1
  obtain ⟨Gw, Gu, Gδ, hGw, hGu, hGδ, hG, hIw, hIu, hIδ⟩ := HE γ p
    ⟨hγ0, hγe', hp, hpc⟩ M hM hR n r b hb L' L m hL' hgap hfresh hs i ξ hξ w hw𝒲 hwσ hw1
  set Dψ := fun (ω : ℤ → ShellField d) (x : Vec d) ↦
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φp ω)) x -
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (φ ω)) x with hDψ
  set ε := fun ω ↦ ((farEnergySq (sigmaBar M) W' L' (Dψ ω)) ^ (1 / 2 : ℝ)).toReal with hε
  set F := fun ω : ℤ → ShellField d ↦ shellSum γ
    (fun k ↦ (Root.shellSize γ k W (ω k)).toReal) L m with hF
  set a : ℝ := √γ * (3 : ℝ) ^ (-(1 - γ) * (j * h : ℕ)) with ha
  have hF0 (ω : ℤ → ShellField d) : 0 ≤ F ω := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hZ0 (ω : ℤ → ShellField d) : 0 ≤ ε ω + a * F ω :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) (hF0 ω))
  -- measurability
  set μ := M.P.toMeasure with hμ
  have hIoc : sigmaIoc M L' m ≤ completedSigma M :=
    completion_le_completedSigma M (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le)
  have haem {f : (ℤ → ShellField d) → ℝ}
      (hf : Measurable[farSigma M i ⊔ sigmaIoc M L' m] f) : AEMeasurable f μ :=
    NullMeasurable.aemeasurable
      (hf.mono (sup_le (sigmaLE_le_completedSigma M _ _) hIoc) le_rfl)
  have hZm : AEMeasurable (fun ω ↦ ENNReal.ofReal (ε ω + a * F ω)) μ :=
    ((haem hεm).add ((haem hFm).const_mul a)).ennreal_ofReal
  have hwm : AEMeasurable w μ := NullMeasurable.aemeasurable
    (hwσ.mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  have hvm : AEMeasurable (fun ω ↦ 1 + w ω) μ := aemeasurable_const.add hwm
  -- the two pairings, almost surely
  set T₁ := fun ω ↦ (1 + w ω) * (1 * (Gw ω + Gδ ω) ^ (1 / 2 : ℝ)) with hT₁
  set T₂ := fun ω ↦ (1 + w ω) *
    (ENNReal.ofReal (ε ω + a * F ω) * (Gu ω + Gδ ω) ^ (1 / 2 : ℝ)) with hT₂
  have hT₁m : AEMeasurable T₁ μ :=
    hvm.mul (aemeasurable_const.mul ((hGw.add hGδ).pow_const _))
  have hT₂m : AEMeasurable T₂ μ := hvm.mul (hZm.mul ((hGu.add hGδ).pow_const _))
  have hpt : ∀ᵐ ω ∂μ, (1 + w ω) * ENNReal.ofReal
      |vecDot ζ (matVecMul (coarseSlope M hs i ω -
        modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ)| ≤
      ENNReal.ofReal Cp * T₁ ω + ENNReal.ofReal Cp * T₂ ω := by
    filter_upwards [Cutoff.ae_lowerTailGood M, hcap, hG] with ω hω hcapω hGω
    have P := HP M₀ le_rfl γ M hM hγp' hs i hspan hlo hhi h₁ h₂ ω hω ζ ξ hζ (φ ω)
    rw [h0] at P
    have P' := P (φp ω)
      ((readoutAdjoint_iff_isWeakSolution (isOpenBoundedConvexDomain_cube _ L) h₁ _ ζ (φ ω)).2
        (hφ ω))
      ((readoutAdjoint_iff_isWeakSolution (isOpenBoundedConvexDomain_cube _ m) (h₁.trans h₂) _ ζ
        (φp ω)).2 (hφp ω))
    have hE : farEnergySq (sigmaBar M) W' L' (Dψ ω) ^ (1 / 2 : ℝ) = ENNReal.ofReal (ε ω) :=
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcapω)).symm
    have hgapR : (L : ℝ) - L' = (j * h : ℕ) := by exact_mod_cast hgap'
    have hZ : farEnergySq (sigmaBar M) W' L' (Dψ ω) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (√γ * (3 : ℝ) ^ (-(1 - γ) * ((L : ℝ) - L')) * F ω) =
        ENNReal.ofReal (ε ω + a * F ω) := by
      rw [hE, hgapR, ← ha, ← ENNReal.ofReal_add]
      · exact ENNReal.toReal_nonneg
      · exact mul_nonneg (by positivity) (hF0 ω)
    dsimp only at P'
    refine (mul_le_mul_right (P'.trans (add_le_add
      (mul_le_mul_right (ENNReal.rpow_le_rpow (add_le_add hGω.1 hGω.2.2) (by norm_num)) _)
      (mul_le_mul' (mul_le_mul_right hZ.le _)
        (ENNReal.rpow_le_rpow (add_le_add hGω.2.1 hGω.2.2) (by norm_num))))) _).trans_eq ?_
    simp only [hT₁, hT₂]
    ring
  -- integration
  have hmass : ∫⁻ ω, (1 + w ω) * 1 ^ 2 ∂μ = ENNReal.ofReal 2 := by
    simp only [one_pow, mul_one]
    rw [lintegral_add_left' aemeasurable_const, hw1, lintegral_const, measure_univ, one_mul, one_add_one_eq_two, ENNReal.ofReal_ofNat]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγpγ : γ ≤ p * γ := le_mul_of_one_le_left hγ0.le hp
  have hCe0 : 0 ≤ Ce := zero_le_one.trans hCe
  have hsum {G : (ℤ → ShellField d) → ℝ≥0∞} (hGm : AEMeasurable G μ) {x : ℝ} (hx : 0 ≤ x)
      (hI : ∫⁻ ω, (1 + w ω) * G ω ∂μ ≤ ENNReal.ofReal (Ce * x)) (hx' : γ ^ 2 ≤ x) :
      ∫⁻ ω, (1 + w ω) * (G ω + Gδ ω) ∂μ ≤ ENNReal.ofReal (2 * Ce * x) := by
    have hvG : AEMeasurable (fun ω ↦ (1 + w ω) * G ω) μ := hvm.mul hGm
    simp only [mul_add]
    rw [lintegral_add_left' hvG]
    refine (add_le_add hI (hIδ.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hx' hCe0)))).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hCe0 hx) (mul_nonneg hCe0 hx)]
    ring_nf
  have hsq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      ENNReal.ofReal x ^ (1 / 2 : ℝ) * ENNReal.ofReal y ^ (1 / 2 : ℝ) =
        ENNReal.ofReal √(x * y) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hy (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul hx]
  have h1 : ∫⁻ ω, T₁ ω ∂μ ≤ ENNReal.ofReal (√(4 * Ce) * (p * γ)) := by
    refine (stability_lintegral_mul_sqrt_le μ hvm aemeasurable_const (hGw.add hGδ)).trans ?_
    have hw2 := hsum hGw (sq_nonneg (p * γ)) hIw (pow_le_pow_left₀ hγ0.le hγpγ 2)
    simp only [Pi.add_apply]
    rw [hmass]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow hw2 (by norm_num)) _).trans_eq ?_
    rw [hsq zero_le_two (mul_nonneg (mul_nonneg zero_le_two hCe0) (sq_nonneg _)),
      show 2 * (2 * Ce * (p * γ) ^ 2) = 4 * Ce * (p * γ) ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg (by norm_num) hCe0), Real.sqrt_sq (mul_nonneg hp0.le hγ0.le)]
  have h2 : ∫⁻ ω, T₂ ω ∂μ ≤ ENNReal.ofReal (√(2 * Ce * Cf) * (p * γ)) := by
    refine (stability_lintegral_mul_sqrt_le μ hvm hZm (hGu.add hGδ)).trans ?_
    have hu := hsum hGu (mul_nonneg hp0.le hγ0.le) hIu
      ((sq γ).le.trans ((mul_le_of_le_one_left hγ0.le (hγ256.trans (by norm_num))).trans hγpγ))
    have hf : ∫⁻ ω, (1 + w ω) * ENNReal.ofReal (ε ω + a * F ω) ^ 2 ∂μ ≤
        ENNReal.ofReal (Cf * γ) := by
      refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) hfar
      rw [ENNReal.ofReal_pow (hZ0 ω)]
    simp only [Pi.add_apply]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hf (by norm_num))
      (ENNReal.rpow_le_rpow hu (by norm_num))).trans ?_
    have h2Ce : 0 ≤ 2 * Ce := mul_nonneg zero_le_two hCe0
    rw [hsq (mul_nonneg hCf.le hγ0.le) (mul_nonneg h2Ce (mul_nonneg hp0.le hγ0.le))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show Cf * γ * (2 * Ce * (p * γ)) = 2 * Ce * Cf * (γ * (p * γ)) by ring,
      Real.sqrt_mul (mul_nonneg h2Ce hCf.le)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_left (mul_nonneg hp0.le hγ0.le)).2 ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right hγpγ (mul_nonneg hp0.le hγ0.le)
  have hHm : AEMeasurable (fun ω ↦ ENNReal.ofReal Cp * T₁ ω + ENNReal.ofReal Cp * T₂ ω) μ :=
    (hT₁m.const_mul _).add (hT₂m.const_mul _)
  have hpt' : ∀ᵐ ω ∂μ.completion, (1 + w ω) * ENNReal.ofReal
      |vecDot ζ (matVecMul (coarseSlope M hs i ω -
        modifiedSlope M.nu_pos hlo hhi h₁ h₂ (blockFresh M hs i ω) ω) ξ)| ≤
      ENNReal.ofReal Cp * T₁ ω + ENNReal.ofReal Cp * T₂ ω := by
    have h := ae_iff.1 hpt
    exact ae_iff.2 h
  refine (lintegral_mono_ae hpt').trans ?_
  refine (SecondOrder.so_lintegral_completedLaw M hHm).le.trans ?_
  rw [lintegral_add_left' (hT₁m.const_mul _), lintegral_const_mul'' _ hT₁m,
    lintegral_const_mul'' _ hT₂m]
  refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans ?_
  have hpγ : 0 ≤ p * γ := mul_nonneg hp0.le hγ0.le
  rw [← ENNReal.ofReal_mul hCp.le, ← ENNReal.ofReal_mul hCp.le,
    ← ENNReal.ofReal_add (mul_nonneg hCp.le (mul_nonneg (Real.sqrt_nonneg _) hpγ))
      (mul_nonneg hCp.le (mul_nonneg (Real.sqrt_nonneg _) hpγ))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = K * (p * γ) := by rw [hK]; ring
    _ ≤ max 1 K * (p * M.gamma) := by
      rw [hgamma]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpγ
    _ = max 1 K * p * M.gamma := (mul_assoc _ _ _).symm

/-- The directional error for the weights of the cell vectors. -/
theorem exists_loc_goal_of_one_le (d j : ℕ) [NeZero d]
    (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hj : 8 < (j : ℝ) * κ) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
      AlmostMonotone M n e e' p κ r 2 b →
    ∀ (L' L m : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
      L - L' = j * blockLength κ M.gamma → m - L = blockLength κ M.gamma →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      0 < structureFunction M n e e' p L' → structureFunction M n e e' p L' < ⊤ →
    ∃ (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
      (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
      (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m),
      LocGoal M e e' p C hs i hlo hhi h₁ h₂ := by
  obtain ⟨c₀, hc₀, hc₀1, H⟩ := (cellWeights_childMoments hd hc hκ).exists_of_eventually hd hc.1
    (Nat.le_add_left 1 _) ((exists_loc_goal_of_weight d j hd hc hκ hj le_rfl).mono
      fun _ H ↦ H Unit _)
  obtain ⟨C, hC, H⟩ := H ()
  refine ⟨C, c₀, hC, hc₀, hc₀1, fun c hpos hle ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀1, H⟩ := H c hpos hle
  refine ⟨γ₀, hγ₀, hγ₀1, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b hb hmono L' L m hL' hgap hfresh hs i _ _
  obtain ⟨hlo, hhi, h₁, h₂, H⟩ := H γ p hr M hM hR n r b hb L' L m hL' hgap hfresh hs i
  obtain ⟨hw, hwm, hw1⟩ := locWeight_spec hc ⟨hr.1, hr.2.1.trans hγ₀1⟩ M hM hR he he'
    hr.2.2.1 hmono hs.1 hL' i.1.2
  exact ⟨hlo, hhi, h₁, h₂, H _ hw hwm hw1⟩

/-- The directional error in the original range. -/
theorem exists_loc_goal_of_if (htwo : Interfaces.TwoLevelAStmt) (d j : ℕ) [NeZero d]
    (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hj : 8 < (j : ℝ) * κ) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
      AlmostMonotone M n e e' p κ r 2 b →
    ∀ (L' L m : ℤ), L' = residueScale n (blockLength κ M.gamma) r b →
      L - L' = j * blockLength κ M.gamma → m - L = blockLength κ M.gamma →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      0 < structureFunction M n e e' p L' → structureFunction M n e e' p L' < ⊤ →
    ∃ (hlo : ∃ c > 0, ∀ l, c ≤ sigmaBar M l) (hhi : ∃ B, ∀ l ≤ L' + 1, sigmaBar M l ≤ B)
      (h₁ : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L)
      (h₂ : cube (latticePt n i.1.1) L ⊆ cube (0 : Vec d) m),
      LocGoal M e e' p C hs i hlo hhi h₁ h₂ := by
  have _ := htwo
  rcases exists_loc_goal_of_one_le d j hd hc hκ hj with ⟨C, c₀, hC, hc₀, hc₀1, hsmall⟩
  refine ⟨C, c₀, hC, hc₀, hc₀1, ?_⟩
  intro c hpos hle
  rcases hsmall c hpos hle with ⟨γ₀, hγ₀, hγ₀1, hgoal⟩
  exact ⟨γ₀, hγ₀, hγ₀1, fun γ p hr ↦ hgoal γ p (admissibleRange_subset_pressureRange κ c γ₀ hr)⟩

end AnomalousScaling.LocalStability
