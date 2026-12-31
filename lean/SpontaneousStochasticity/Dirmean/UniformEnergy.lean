module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Fixed.Proposition
import SpontaneousStochasticity.Dirmean.GoodDepth
import SpontaneousStochasticity.Dirmean.GlobalEnergy
import SpontaneousStochasticity.Dirmean.Depth
import SpontaneousStochasticity.Defect.FieldGauges
import SpontaneousStochasticity.Fixed.DepthMoments
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # A measurable majorant for the local Dirichlet energy -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Fixed CoarseObservables
open Algsuperdiff.Frozen.Assumptions (ShellField)
open scoped ENNReal

private theorem dirichlet_local_energy_large_depth {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν σ : Set.Ioi (0 : ℝ))
    {m k : ℤ} {ω : ShellSequence d} {e z : Vec d} (he : ‖HilbertVec.ofVec e‖ = 1)
    (hsub : openCube z ((3 : ℝ) ^ (m + 2)) ⊆ openCube 0 ((3 : ℝ) ^ (m + k + 2)))
    (w : H1Function (openCube 0 ((3 : ℝ) ^ (m + k + 2))))
    (hw : isDirichletCellPotential _ (fun x => (ν : ℝ) • (1 : Mat d) + κ ω x) e w) :
    let Q := originCube d (m + k + 2)
    let a := Defect.finiteRangeCoeffFamily hκ ν ω
    let Z := relativeCoarseEllipticity Q a (1 / 32) σ
    Interfaces.Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ (m + 2))) w.grad ≤
      (3 : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2) * Real.sqrt Z := by
  intro Q a Z
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
  have hU : (cubeDomain Q : Set (Vec d)) = U := by
    dsimp only [U, Q]
    rw [cubeDomain_coe, ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  let hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
  obtain ⟨L, hL⟩ := Resolvent.killed_exists_viscous_ellipticity hQ ν.2
    (hκ.2.2.1 ω) (hκ.2.1 ω).continuousOn
  have ha : IsEllipticFieldOn ν L U (a.coeffOn Q).toCoeffField := hL
  have hs (x : Vec d) (_ : x ∈ U) :
      symmPart ((a.coeffOn Q).toCoeffField x) = (ν : ℝ) • (1 : Mat d) :=
    Resolvent.killed_viscous_symmPart (hκ.2.2.1 ω x) ν
  have hb := dirichlet_energy_le_coarse Q a hU ha hs he hw
  let D := Interfaces.Energy.blockNormalizedEnergy ν σ U w.grad
  have hD₀ : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hD : D ^ 2 ≤ Z := by
    have hh := dirichlet_blockEnergy_sq (σ := σ) ν.2.le σ.2 w
    change (σ : ℝ) * D ^ 2 = _ at hh
    calc
      D ^ 2 = (σ : ℝ)⁻¹ * ((σ : ℝ) * D ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ σ.2.ne', one_mul]
      _ ≤ (σ : ℝ)⁻¹ * LambdaSq Q (1 / 32) (.finite 1) a :=
        hh ▸ mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr σ.2.le)
      _ ≤ Z := le_add_of_nonneg_right (mul_nonneg σ.2.le (inv_nonneg.mpr
        (lambdaSq_finite_nonneg Q a (by norm_num) le_rfl)))
  exact (dirichlet_energy_restrict hsub w).trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_sq hD₀).symm.le.trans (Real.sqrt_le_sqrt hD)) (by positivity))

private theorem dirichlet_energy_majorant_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z : Ω → ℝ} {M B C : ℝ}
    (hX : AEStronglyMeasurable X μ) (hZ : AEStronglyMeasurable Z μ)
    (hZ₀ : ∀ ω, 0 ≤ Z ω) (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hXb : eLpNorm X 16 μ ≤ ENNReal.ofReal M)
    (hZb : eLpNorm Z 8 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => X ω * (C + Real.sqrt (Z ω))) 8 μ ≤
      ENNReal.ofReal (M * (C + Real.sqrt B)) := by
  have hs : eLpNorm (fun ω => Real.sqrt (Z ω)) 16 μ ≤ ENNReal.ofReal (Real.sqrt B) := by
    have he := eLpNorm_norm_rpow (p := 16) Z hZ (q := (1 / 2 : ℝ)) (by norm_num)
    have hpow (ω : Ω) : ‖Z ω‖ ^ (1 / 2 : ℝ) = Real.sqrt (Z ω) := by
      rw [Real.norm_of_nonneg (hZ₀ ω), Real.sqrt_eq_rpow]
    simp only [hpow] at he
    have hExp : (16 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 8 := by
      calc
        _ = ENNReal.ofReal (16 * (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16), ENNReal.ofReal_ofNat]
        _ = 8 := by norm_num
    rw [hExp] at he
    rw [he, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
    exact ENNReal.rpow_le_rpow hZb (by norm_num)
  have hy : eLpNorm (fun ω => C + Real.sqrt (Z ω)) 16 μ ≤ ENNReal.ofReal (C + Real.sqrt B) := by
    have hc : eLpNorm (fun _ : Ω => C) 16 μ = ENNReal.ofReal C := by
      rw [eLpNorm_const (μ := μ) C (by norm_num) (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow, mul_one,
        Real.enorm_eq_ofReal_abs, abs_of_nonneg hC]
    have h := eLpNorm_add_le (f := fun _ : Ω => C) (g := fun ω => Real.sqrt (Z ω))
      (μ := μ) (p := 16) (by norm_num)
    rw [hc] at h
    rw [ENNReal.ofReal_add hC (Real.sqrt_nonneg B)]
    exact h.trans (add_le_add_right hs _)
  let : ENNReal.HolderTriple 16 16 8 := by
    have h : (16 : ℝ).HolderTriple 16 8 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  let Y : Ω → ℝ := fun ω => C + Real.sqrt (Z ω)
  have hmY : AEStronglyMeasurable Y μ :=
    aestronglyMeasurable_const.add (Real.continuous_sqrt.comp_aestronglyMeasurable hZ)
  change eLpNorm (X • Y) 8 μ ≤ _
  rw [ENNReal.ofReal_mul hM]
  exact (eLpNorm_smul_le_mul_eLpNorm hX hmY).trans (mul_le_mul' hXb hy)

/-- A measurable order-eight majorant for the normalized local gradient,
uniform over the source cells. -/
theorem dirichlet_local_energy_majorant :
    ∀ (d : ℕ) [NeZero d] (cstar : ℝ), 0 < cstar →
    ∃ B γ₀ : ℝ, 0 < B ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (m r k : ℤ), 3 ≤ k →
      ∀ (κ : ShellSequence d → Vec d → Mat d) G, isFixedCutoffField γ m r κ G →
      ∀ (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
        (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
      (openCube z ((3 : ℝ) ^ r) ∩ openCube 0 ((2 / 3) * (3 : ℝ) ^ (r + k))).Nonempty →
      let n := r + k + 2
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let V := openCube z ((3 : ℝ) ^ (r + 2))
      let σ : Set.Ioi (0 : ℝ) := ⟨Grad.shellEffectiveConductivity (Grad.shellSkewCoeffLaw P ν hκ),
        (Grad.shell_effectiveConductivity_limit _hP hκ ν.1 ν.2).1⟩
      ∃ Y : ShellSequence d → ℝ, AEStronglyMeasurable Y P.toMeasure ∧
        eLpNorm Y 8 P.toMeasure ≤ ENNReal.ofReal B ∧
        ∀ᵐ ω ∂P.toMeasure, ∀ w : H1Function U,
          isDirichletCellPotential U (fun x => (ν : ℝ) • (1 : Mat d) + κ ω x) e w →
          Interfaces.Energy.blockNormalizedEnergy ν σ V w.grad ≤ Y ω := by
  intro d _ cstar hcstar
  obtain ⟨A₁, cFC, α, B₀, δ, γ₀, c, C, Cq, Cp, nδ, _, hdef, hδ, hγ₀,
    hγ₀', hc, hC, _, H⟩ := Fixed.fixedCutoffStmt_holds d cstar hcstar
  obtain ⟨_, hα, _, hCq, HD⟩ := hdef
  obtain ⟨b₀, B, hB, hgood⟩ := exists_dirichlet_good_depth_bound d hα.1 hδ
  obtain ⟨K, hK, hmoment⟩ := Fixed.fixed_depth_rpow_moment hc hC.le (d / 2 : ℝ)
    (p := 16) (by norm_num)
  let M := (3 : ℝ) ^ ((d : ℝ) / 2 * (b₀ : ℝ)) * K
  have hM : 0 < M := by dsimp only [M]; positivity
  have hCq8 := hCq 8 (by norm_num)
  refine ⟨M * (B + Real.sqrt (Cq 8)), γ₀, by positivity, hγ₀, hγ₀', ?_⟩
  intro γ hγ hsmall P hP ν m r k hk κ G hfield hκ e z he hz n U V σ
  obtain ⟨hm, _, hfull⟩ := H γ hγ hsmall P hP ν m r κ G hfield
  let family := Defect.finiteRangeCoeffFamily hκ ν
  let T (y : Vec d) (ω : ShellSequence d) := Fixed.fixedCutoffDepth r α δ
    (fun j => Interfaces.Defect.fixedCutoffDefect family σ j y ω)
  have hT (y : Vec d) (ω : ShellSequence d) : isFixedCutoffDepth family σ r α δ y ω (T y ω) :=
    Fixed.fixedCutoffDepth_isLeast _ _ _ _
  have hdep := (hfull hκ σ.2).1 T hT
  have htail (q : ℕ) : P.toMeasure {ω | (q : ℕ∞) < T z ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (q : ℝ)))) := by
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure _)]
    exact ENNReal.ofReal_le_ofReal (hdep.2.2.2 z q)
  let X (ω : ShellSequence d) := (3 : ℝ) ^ ((d : ℝ) * (((T z ω).toNat + b₀ : ℕ) : ℝ) / 2)
  have hx (ω) : X ω = (3 : ℝ) ^ ((d : ℝ) / 2 * (b₀ : ℝ)) *
      (3 : ℝ) ^ ((d : ℝ) / 2 * ((T z ω).toNat : ℝ)) := by
    simp only [X, Nat.cast_add]
    rw [show (d : ℝ) * (((T z ω).toNat : ℝ) + (b₀ : ℝ)) / 2 =
      (d : ℝ) / 2 * (b₀ : ℝ) + (d : ℝ) / 2 * ((T z ω).toNat : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  have hmX : Measurable X :=
    measurable_const.pow (((measurable_of_countable fun q : ℕ∞ =>
      (((q.toNat + b₀ : ℕ) : ℝ))).comp (hdep.1 z)).const_mul (d : ℝ) |>.div_const 2)
  have hnX : eLpNorm X 16 P.toMeasure ≤ ENNReal.ofReal M := by
    have heq : X = (3 : ℝ) ^ ((d : ℝ) / 2 * (b₀ : ℝ)) •
      (fun ω => (3 : ℝ) ^ ((d : ℝ) / 2 * ((T z ω).toNat : ℝ))) := funext hx
    rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      show M = (3 : ℝ) ^ ((d : ℝ) / 2 * (b₀ : ℝ)) * K from rfl, ENNReal.ofReal_mul (by positivity)]
    have hm := hmoment P.toMeasure (T z) (hdep.1 z) htail
    rw [ENNReal.ofReal_ofNat] at hm
    exact mul_le_mul_right hm _
  let Q := originCube d n
  let Z := fun ω => relativeCoarseEllipticity Q (family ω) (1 / 32) σ
  have hmZ : AEStronglyMeasurable Z P.toMeasure :=
    Defect.finiteCutoff_ellipticity_aestronglyMeasurable hκ ν Q (by norm_num) σ
  have hZ₀ (ω) : 0 ≤ Z ω :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr σ.2.le)
      (LambdaSq_finite_nonneg Q (family ω) (by norm_num) le_rfl))
    (mul_nonneg σ.2.le (inv_nonneg.mpr (lambdaSq_finite_nonneg Q (family ω) (by norm_num) le_rfl)))
  have hnZ : eLpNorm Z 8 P.toMeasure ≤ ENNReal.ofReal (Cq 8) := by
    have hZ' : eLpNorm (fun ω => Z (ShellField.translateSequence 0 ω)) (ENNReal.ofReal 8) P.toMeasure ≤
        ENNReal.ofReal (Cq 8) :=
      (((HD γ cstar P hP κ ν r).1 8 (by norm_num)).1 hm.1 hκ σ.2 n (by dsimp only [n]; omega) 0).2.1
    have hzero (ω : ShellSequence d) : ShellField.translateSequence (0 : Vec d) ω = ω :=
      funext fun j => ShellField.translate_zero (ω j)
    simpa only [hzero, ENNReal.ofReal_ofNat] using hZ'
  refine ⟨fun ω => X ω * (B + Real.sqrt (Z ω)), hmX.aestronglyMeasurable.mul
    (aestronglyMeasurable_const.add (Real.continuous_sqrt.comp_aestronglyMeasurable hmZ)),
    dirichlet_energy_majorant_norm hmX.aestronglyMeasurable hmZ hZ₀ hM.le hCq8.le hB.le hnX hnZ, ?_⟩
  filter_upwards [Fixed.ae_fixed_depth_finite P.toMeasure (T z) hc htail] with ω hω
  intro w hw
  have heq : ((T z ω).toNat : ℕ∞) = T z ω := ENat.natCast_toNat_eq_self.mpr hω.ne
  let x := (T z ω).toNat + b₀
  let J := r + ((max x 4 : ℕ) : ℤ)
  have hx₀ : 0 ≤ X ω := by dsimp only [X]; positivity
  by_cases hJ : J ≤ n - 1
  · have hsmall := hgood hκ ν σ r k hk ω z e he hz w hw (T z ω).toNat
      (heq.symm ▸ hT z ω) hJ
    exact hsmall.2.1.trans ((mul_comm B (X ω)).le.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hx₀))
  · have hkx : k ≤ (x : ℤ) := by
      dsimp only [J, n] at hJ
      omega
    have hm' : (3 : ℝ) ^ ((d : ℝ) * (k : ℝ) / 2) ≤ X ω := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hkx)
        (Nat.cast_nonneg d)) (by norm_num)
    have hsub : V ⊆ U := by
      apply (Set.Subset.trans _ (dirichlet_patch_top_subset hk hz))
      intro y hy i hi
      have hh := hy i hi
      have hs := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num)
        (show r + 2 ≤ r + k + 1 by omega)
      change z i - (3 : ℝ) ^ (r + 2) / 2 < y i ∧ y i < z i + (3 : ℝ) ^ (r + 2) / 2 at hh
      change z i - (3 : ℝ) ^ (r + k + 1) / 2 < y i ∧ y i < z i + (3 : ℝ) ^ (r + k + 1) / 2
      exact ⟨by linarith only [hh.1, hs], by linarith only [hh.2, hs]⟩
    exact (dirichlet_local_energy_large_depth hκ ν σ he hsub w hw).trans
      ((mul_le_mul_of_nonneg_right hm' (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB.le) hx₀))

end SpontaneousStochasticity.Dirmean
