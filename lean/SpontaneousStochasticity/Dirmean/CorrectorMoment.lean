module

public import SpontaneousStochasticity.Dirmean.CorrectorEnergy
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Fixed.Proposition
import SpontaneousStochasticity.Defect.Class
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Localization
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # The order-two interior corrector energy moment -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Dirmean Interfaces.Fixed CoarseObservables
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

private theorem dirichlet_corrector_class {d : ℕ} {n : ℤ} {A : CoeffField d} {e : Vec d}
    {ν L : ℝ} (ha : IsEllipticFieldOn ν L (openCube 0 ((3 : ℝ) ^ n)) A)
    {w : H1Function (openCube 0 ((3 : ℝ) ^ n))}
    (hw : isDirichletCellPotential _ A e w) :
    letI := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
    let ℓ := H1Function.affineOnIsSobolevRegularDomain
      (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isSobolevRegularDomain e
    isFixedCutoffDirichletCorrector n A e (w - ℓ).toScalarL2 := by
  intro ℓ
  let := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  obtain ⟨⟨h, hf, hg, U, hU, hUg⟩, hweak⟩ := hw
  refine ⟨U, ?_, ?_⟩
  · filter_upwards [(w - ℓ).coeFn_toScalarL2] with x hx
    rw [hx, H1Function.sub_toFun]
    change w.toFun x - ℓ.toFun x = U.toFun x
    rw [hU, hf, H1Function.affineOnIsSobolevRegularDomain_apply, vecDot, add_sub_cancel_left]
  · intro v
    have hu := memVectorL2_matVecMul_of_isEllipticFieldOn ha U.toH1Function.grad_memVectorL2
    have he := memVectorL2_matVecMul_of_isEllipticFieldOn ha h.grad_memVectorL2
    have hie := integrableOn_vecDot_of_memVectorL2 he v.toH1Function.grad_memVectorL2
    have hiu := integrableOn_vecDot_of_memVectorL2 hu v.toH1Function.grad_memVectorL2
    have heq : (fun x => vecDot (matVecMul (A x) (w.grad x)) (v.toH1Function.grad x)) =
        fun x => vecDot (matVecMul (A x) (h.grad x)) (v.toH1Function.grad x) +
          vecDot (matVecMul (A x) (U.toH1Function.grad x)) (v.toH1Function.grad x) := by
      funext x
      rw [hUg x, matVecMul_add, vecDot_add_left]
    have htest := hweak v
    rw [heq, integral_add hie hiu] at htest
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at htest
    simp only [vecDot_neg_left, integral_neg]
    simpa only [hg] using eq_neg_of_add_eq_zero_right htest

private theorem dirichlet_oscillation_le_corrector_class {d : ℕ} {n : ℤ} {e : Vec d}
    (w u : H1Function (openCube 0 ((3 : ℝ) ^ n))) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    letI := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
    let ℓ := H1Function.affineOnIsSobolevRegularDomain
      (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isSobolevRegularDomain e
    oscillationScaled n Q (w - u).toFun ≤ Interfaces.Fixed.fixedCutoffCorrectorSize n
      (fun x => u.toFun x - vecDot e x) ((w - ℓ).toScalarL2 : Vec d → ℝ) := by
  intro Q ℓ
  refine (dirichlet_difference_oscillation w u e).trans_eq ?_
  let := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  have hh : normalizedL2On Q (fun x => w.toFun x - vecDot e x) =
      normalizedL2On Q (w - ℓ).toScalarL2 := by
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    filter_upwards [(w - ℓ).coeFn_toScalarL2] with x hx
    rw [hx, H1Function.sub_toFun]
    change w.toFun x - vecDot e x = w.toFun x - ℓ.toFun x
    rw [H1Function.affineOnIsSobolevRegularDomain_apply, vecDot]
  exact congrArg (fun z => (3 : ℝ) ^ (-n) *
    (Classical.normalizedCubeOscillation Q (fun x => u.toFun x - vecDot e x) + z)) hh

private theorem dirichlet_relative_ellipticity_quarter_le {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) (σ : Set.Ioi (0 : ℝ)) :
    0 ≤ relativeCoarseEllipticity Q a (1 / 4) σ ∧
    relativeCoarseEllipticity Q a (1 / 4) σ ≤ relativeCoarseEllipticity Q a (1 / 32) σ := by
  have hq : (Homogenization.Book.Ch02.MultiscaleExponent.finite 1).IsAdmissible := by norm_num
  have hl (t : ℝ) (ht : 0 < t) := lambdaSq_pos Q a ht hq
  refine ⟨add_nonneg (mul_nonneg (inv_nonneg.mpr σ.2.le)
    (LambdaSq_finite_nonneg Q a (by norm_num) le_rfl))
    (mul_nonneg σ.2.le (inv_nonneg.mpr (hl _ (by norm_num)).le)), ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (LambdaSq_antitone Q a (by norm_num) (by norm_num) hq) (inv_nonneg.mpr σ.2.le))
    (mul_le_mul_of_nonneg_left (inv_anti₀ (hl (1 / 32) (by norm_num))
      (lambdaSq_mono Q a (by norm_num) (by norm_num) hq)) σ.2.le)

private theorem dirichlet_product_energy_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D Z E : Ω → ℝ} {C B K : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hZ₀ : ∀ ω, 0 ≤ Z ω) (hZm : AEStronglyMeasurable Z μ)
    (hZ : eLpNorm Z 8 μ ≤ ENNReal.ofReal B) (hE : eLpNorm E 4 μ ≤ ENNReal.ofReal K)
    (hD : ∀ᵐ ω ∂μ, ‖D ω‖ ≤ C * Z ω ^ 2 * ‖E ω‖) :
    eLpNorm' D 2 μ ≤ ENNReal.ofReal (C * B ^ 2 * K) := by
  have he := eLpNorm_norm_rpow (p := 4) Z hZm (q := (2 : ℝ)) (by norm_num)
  have heq : eLpNorm (fun ω => Z ω ^ (2 : ℕ)) 4 μ = eLpNorm Z 8 μ ^ (2 : ℕ) := by
    norm_num only [ENNReal.ofReal_ofNat, ENNReal.rpow_natCast] at he
    have hn (ω : Ω) : ‖Z ω‖ ^ (2 : ℝ) = Z ω ^ (2 : ℕ) := by
      rw [Real.norm_of_nonneg (hZ₀ ω), ← Real.rpow_natCast]
      rfl
    rw [funext hn] at he
    simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using he
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : (4 : ℝ).HolderTriple 4 2 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  let F : Ω → ℝ := (fun ω => Z ω ^ (2 : ℕ)) • E
  have hf : eLpNorm F 2 μ ≤ ENNReal.ofReal (B ^ 2 * K) := by
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 4) (q := 4) (μ := μ) (by norm_num)).trans ?_
    rw [heq, ENNReal.ofReal_mul (sq_nonneg B), ENNReal.ofReal_pow hB]
    exact mul_le_mul' (pow_le_pow_left' hZ 2) hE
  have hmE := aestronglyMeasurable_of_eLpNorm_ne_top (hE.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : AEStronglyMeasurable (C • F) μ := (hZm.pow 2 |>.mul hmE).const_smul C
  have hd : eLpNorm' D 2 μ ≤ eLpNorm' (C • F) 2 μ := by
    apply eLpNorm'_mono_enorm_ae (by norm_num)
    filter_upwards [hD] with ω hh
    rw [enorm_le_iff_norm_le]
    simpa only [F, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (sq_nonneg (Z ω)), mul_assoc] using hh
  refine hd.trans ?_
  have hp := eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) hm
  rw [ENNReal.toReal_ofNat] at hp
  rw [← hp]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hC,
    mul_assoc, ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hf _

/-- The order-two energy estimate on the cube one scale inside the
Dirichlet boundary. -/
theorem dirichlet_corrector_energy :
    ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∃ α C γ₀ : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (m r n : ℤ), r ≤ n →
      ∀ (κ : ShellSequence d → Vec d → Mat d) G, isFixedCutoffField γ m r κ G →
      ∀ (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
        (e : Vec d), vecNormSq e = 1 →
      let A := fun ω x => (ν : ℝ) • (1 : Mat d) + κ ω x
      let F := Diffstat.stationaryCorrection hP hκ ν e
      let σ : Set.Ioi (0 : ℝ) := ⟨Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ),
        (Grad.shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (n - 1))
      ∀ (w u : ShellSequence d → H1Function U),
      (∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential U (A ω) e (w ω) ∧
        IsDivFormWeakSolutionOn (A ω) U (u ω) 0 ∧
        isFixedCutoffCorrector F ω (fun x => (u ω).toFun x - vecDot e x)) →
      eLpNorm' (fun ω => Interfaces.Energy.blockNormalizedEnergy ν σ V ((w ω) - (u ω)).grad)
        2 P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))) := by
  intro d _ cstar hcstar
  obtain ⟨A₁, cFC, α, B₀, δ, γ₀, c, B₁, Cq, Cp, nδ, _, hdef, _, hγ₀,
    hγ₀', _, _, hCp, H⟩ := Fixed.fixedCutoffStmt_holds d cstar hcstar
  obtain ⟨_, hα, _, hCq, HD⟩ := hdef
  obtain ⟨C, hC, HC⟩ := exists_dirichlet_inner_energy_bound d
  have hCq8 := hCq 8 (by norm_num)
  have hCp4 := hCp 4 (by norm_num)
  refine ⟨α, C * (Cq 8) ^ 2 * Cp 4, γ₀, hα.1, hα.2, by positivity, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall P hP ν m r n hrn κ G hfield hκ e he A F σ U V w u hw
  obtain ⟨hmem, _, hfull⟩ := H γ hγ hsmall P hP ν m r κ G hfield
  let family := Defect.finiteRangeCoeffFamily hκ ν
  let Q := originCube d n
  let Z := fun ω => relativeCoarseEllipticity Q (family ω) (1 / 32) σ
  let := (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  let ℓ := H1Function.affineOnIsSobolevRegularDomain
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)).isSobolevRegularDomain e
  let E := fun ω => Interfaces.Fixed.fixedCutoffCorrectorSize n
    (fun x => (u ω).toFun x - vecDot e x) (((w ω) - ℓ).toScalarL2 : Vec d → ℝ)
  let t := (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ))
  have hell (ω : ShellSequence d) : ∃ L, IsEllipticFieldOn ν L U (A ω) :=
    Resolvent.killed_exists_viscous_ellipticity (Resolvent.killed_openCube_domain 0 _)
      ν.2 (hκ.2.2.1 ω) (hκ.2.1 ω).continuousOn
  have hZ : eLpNorm Z 8 P.toMeasure ≤ ENNReal.ofReal (Cq 8) := by
    have hh := ((HD γ cstar P hP κ ν r).1 8 (by norm_num)).1 hmem.1 hκ σ.2 n hrn 0
    have hzero (ω : ShellSequence d) : ShellField.translateSequence (0 : Vec d) ω = ω :=
      funext fun j => ShellField.translate_zero (ω j)
    have hh' : eLpNorm (fun ω => relativeCoarseEllipticity Q
        (family (ShellField.translateSequence 0 ω)) (1 / 32) σ)
        (ENNReal.ofReal 8) P.toMeasure ≤ ENNReal.ofReal (Cq 8) := hh.2.1
    simpa only [Z, ENNReal.ofReal_ofNat, hzero] using hh' 
  have hmZ : AEStronglyMeasurable Z P.toMeasure :=
    Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (by norm_num) σ
  have hZ₀ (ω) : 0 ≤ Z ω :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr σ.2.le)
      (LambdaSq_finite_nonneg Q (family ω) (by norm_num) le_rfl))
    (mul_nonneg σ.2.le (inv_nonneg.mpr (lambdaSq_finite_nonneg Q (family ω) (by norm_num) le_rfl)))
  have hE : eLpNorm E 4 P.toMeasure ≤ ENNReal.ofReal (Cp 4 * t) := by
    have hh := (hfull hκ σ.2).2.2 4 (by norm_num) e he n hrn F
      (Diffstat.stationaryCorrection_spec hP hκ ν e) (fun ω x => (u ω).toFun x - vecDot e x)
      (fun ω => ((w ω) - ℓ).toScalarL2)
    rw [ENNReal.ofReal_ofNat] at hh
    apply hh
    filter_upwards [hw] with ω hω
    obtain ⟨L, hL⟩ := hell ω
    exact ⟨hω.2.2, dirichlet_corrector_class hL hω.1⟩
  have hD (ω : ShellSequence d) (hw₀ : isDirichletCellPotential U (A ω) e (w ω))
      (hu₀ : IsDivFormWeakSolutionOn (A ω) U (u ω) 0) :
      ‖Interfaces.Energy.blockNormalizedEnergy ν σ V ((w ω) - (u ω)).grad‖ ≤
        C * Z ω ^ 2 * ‖E ω‖ := by
    obtain ⟨L, hL⟩ := hell ω
    have hA : ((family ω).coeffOn Q).toCoeffField = A ω := rfl
    have hsym (x : Vec d) (_ : x ∈ U) :
        symmPart (((family ω).coeffOn Q).toCoeffField x) = (ν : ℝ) • (1 : Mat d) := by
      rw [hA]
      exact Resolvent.killed_viscous_symmPart (hκ.2.2.1 ω x) ν
    have hweak := dirichlet_difference_harmonic hL hw₀.2 hu₀
    have h := HC n (family ω) ν ν.2 σ hsym ((w ω) - (u ω)) (hA.symm ▸ hweak)
    have hosc := dirichlet_oscillation_le_corrector_class (e := e) (w ω) (u ω)
    obtain ⟨hZ', hZle⟩ := dirichlet_relative_ellipticity_quarter_le Q (family ω) σ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))]
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ' hZle 2) hC.le)
      (hosc.trans (le_abs_self _)) (oscillationScaled_nonneg _ _ _) (by positivity))
  have hh := dirichlet_product_energy_moment hC.le hCq8.le hZ₀ hmZ hZ hE
    (hw.mono fun ω hω => hD ω hω.1 hω.2.1)
  simpa only [mul_assoc] using hh

end SpontaneousStochasticity.Dirmean
