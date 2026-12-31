module

public import AnomalousScaling.FirstOrder.OneShell12.Weights
public import AnomalousScaling.FirstOrder.OneShell3.Data
public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
import AnomalousScaling.FirstOrder.OneShell3.Assembly
import AnomalousScaling.FirstOrder.OneShell3.Centred
import AnomalousScaling.FirstOrder.OneShell3.Moments
import AnomalousScaling.FirstOrder.OneShell3.Pathwise
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section3.Cutoff.Control
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The per-shell bound above the child scale

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:316-357`): for
`L < k ≤ m`, on the good event `Ω_k` of the sample `(ω, j'_k, j''_k)`,
`|Σ_i - Σ_i^{(k)}| ≤ c_k + R_k`, with `‖‖c_k‖‖_{4|L'} ≤ C √γ w_k` and
`R_k ≤ C γ^{1/2 - 1/128} h^4 X_k (1 + γ^{-1/128} ς)^2 (ς + √γ)`, `‖X_k‖_{L^8} ≤ C h^2`.
Here `‖·‖_{4|L'}` integrates over both copies and conditions on the shells up to `L'`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg matrixOperatorNorm)
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- **AZ proof of `p.oneshell`(b), Step 3**: the shells `L < k ≤ m`. -/
theorem fo_oneShell_above (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ}
    (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → ∀ (n L' L m : ℤ), m - L = h → L - L' = j * h →
      ∀ (hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L < k → k ≤ m →
      let x : Fin 4 → Vec d := ![latticePt n 0, latticePt n 0, latticePt n 0, latticePt n i.1.1]
      let mV : Fin 4 → ℤ := ![m, m, m, L]
      let Ωk := {p | IsFoGood s (sigmaBar M L') L' (εbar / (2 * j * h)) x mV (os3Eta M L m k p)}
      let ς := fun p ↦ foSigma s (sigmaBar M L') L' m x mV (os3Eta M L m k p)
      let ν := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k
      MeasurableSet Ωk ∧ Measurable ς ∧
      ∃ (c : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ≥0∞)
        (X : ShellField d × ShellField d × ShellField d → ℝ),
        Measurable c ∧ Measurable X ∧ (∀ q, 0 ≤ X q) ∧
        (∀ᵐ ω ∂M.P.toMeasure, ∀ j' j'' : ShellField d, (ω, j', j'') ∈ Ωk →
          ENNReal.ofReal (matrixOperatorNorm
              (coarseSlope M hs' i ω - coarseSlope M hs' i (Function.update ω k j'))) ≤
            c (ω, j', j'') + ENNReal.ofReal (C * γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 *
              X (ω k, j', j'') * (1 + γ ^ (-(1 / 128) : ℝ) * ς (ω, j', j'')) ^ 2 *
              (ς (ω, j', j'') + √γ))) ∧
        @foCondNorm _ (Root.completedSigma M) (sigmaLE M L' Set.univ) (Root.completedLaw M) 4
            (fun ω ↦ (∫⁻ y, ∫⁻ z, c (ω, y, z) ^ (4 : ℝ) ∂ν ∂ν) ^ (1 / 4 : ℝ))
          ≤ᵐ[Root.completedLaw M]
            (fun _ ↦ ENNReal.ofReal (C * √γ * oneShellWeight γ L m k)) ∧
        eLpNorm X 8 (ν.prod (ν.prod ν)) ≤ ENNReal.ofReal (C * (h : ℝ) ^ 2) := by
  obtain ⟨Cp, εp, hCp, hεp, hεp1, Hp⟩ :=
    fo_oneShell_pathwise d hd hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cc, εc, γc, hCc, hεc, -, hγc, Hc⟩ :=
    os3_centred d hd hc hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Ci, γi, hCi, hγi, Hi⟩ := fo_input d hc hκ hκ1 Nstar
  obtain ⟨Cf, hCf, Hf⟩ := os3_fit_moment d
  obtain ⟨Cg, hCg, Hg⟩ := os3_grad_moment d
  obtain ⟨Cz, hCz, Hz⟩ := eLpNorm_foNbhd_shellSize_sixteen_le d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let K₁ : ℝ := d * d * Cp * (Ci * (1 + Ci) + Ci + 1)
  have hK₁ : K₁ = d * d * Cp * (Ci * (1 + Ci) + Ci + 1) := rfl
  let K₂ : ℝ := d * d * (2 * Cf * Ci + Cp * Cc)
  have hK₂ : K₂ = d * d * (2 * Cf * Ci + Cp * Cc) := rfl
  let K₃ : ℝ := (1 + 3 * Cz + 2 * (Cg * (j + 3)) * Ci) ^ 2
  have hK₃ : K₃ =
      (1 + 3 * Cz + 2 * (Cg * (j + 3)) * Ci) ^ 2 := rfl
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  have hK₃0 : 0 < K₃ := by positivity
  refine ⟨K₁ + K₂ + K₃, min εp εc, min (min γc γi) (1 / 256), by positivity,
    lt_min hεp hεc, (min_le_left _ _).trans hεp1, ?_, min_le_right _ _, ?_⟩
  · exact lt_min (lt_min hγc hγi) (by norm_num)
  intro M γ hM hγ h hh n L' L m hmL hLL hs' i k hLk hkm x mV Ωk ς ν
  have hγ256 : γ ≤ 1 / 256 := hγ.trans (min_le_right _ _)
  have hγc' : γ ≤ γc := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγi' : γ ≤ γi := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hMγ : M.gamma = γ := hM.1
  have hγ0 : 0 < γ := hMγ ▸ M.shellPrefix.gamma_pos
  have hh1 : 1 ≤ h := by
    have hlog : Real.logb 3 γ < 0 :=
      Real.logb_neg (by norm_num) hγ0 (hγ256.trans_lt (by norm_num))
    have : 0 < AnomalousScaling.blockLength κ γ :=
      Int.ceil_pos.2 (mul_pos (by linarith only [hκ]) (abs_pos.2 hlog.ne))
    omega
  have hhr : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh1
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2
    inferInstance
  have hσ : (0 : ℝ) < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hσL : (0 : ℝ) < sigmaBar M L := (Annealed.sigmaBar M L).2
  have herr : ∀ (b : Fin 4) (y : Vec d) (l : ℤ),
      Measurable fun p ↦ foError (s / 8) (sigmaBar M L') y l (os3Eta M L m k p b) :=
    fun b y l ↦ os3_measurable_foError M L m k (by positivity) hσ b y l
  have hΩ : MeasurableSet Ωk := measurableSet_isFoGood herr _
  have hς : Measurable ς := measurable_foSigma herr m
  refine ⟨hΩ, hς, ?_⟩
  -- the inputs of `fo_input`
  have hjN : ((j : ℤ) + 1) * h ≤ Nstar * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg _)
  have hjh : (0 : ℤ) ≤ j * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hexp : ((j : ℤ) + 1) * h = j * h + h := by ring
  have hin := Hi M hM.2.1 (hMγ.le.trans hγi') h (hMγ ▸ hh)
  have hin₁ := hin L' k (by rw [abs_of_nonneg (by omega)]; omega)
  have hin₂ := hin L' L (by rw [abs_of_nonneg (by omega)]; omega)
  have hin₃ := hin L L (by simp [mul_nonneg])
  have hin₄ := hin L k (by rw [abs_of_nonneg (by omega)]; omega)
  rw [hMγ] at hin₁ hin₂ hin₃ hin₄
  -- the solutions
  let x₀ := latticePt n (0 : Fin d → ℤ)
  have hx₀ : x₀ = latticePt n (0 : Fin d → ℤ) := rfl
  have hVc := (compare_cube_domain x₀ m).1
  have hVd := cube_isDomain (d := d) x₀ m
  have hex : ∀ (b : Fin 4) (e : Fin d) (p), ∃ u : H1Function (cube x₀ m),
      IsDivFormWeakSolutionOn (os3Eta M L m k p b) (cube x₀ m) u 0 ∧
        ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun =ᵐ[volume.restrict (cube x₀ m)]
          fun y ↦ u.toFun y - vecDot (basisVec e) y := fun b e p ↦
    osa_exists_solution hVc hVd (os3Eta_elliptic M L m k p b hVd.2.1) (basisVec e)
  choose u hu using hex
  have hgoodU : ∀ p ∈ Ωk, ∀ b : Fin 4, b = 1 ∨ b = 2 →
      IsFoGood s (sigmaBar M L') L' (εc / (2 * j * h)) (fun _ : Unit ↦ x₀) (fun _ ↦ m)
        (fun _ ↦ os3Eta M L m k p b) := fun p hp b hb _ y l hy ↦ by
    have h1 : x b = x₀ ∧ mV b = m := by
      rcases hb with rfl | rfl <;> exact ⟨rfl, rfl⟩
    refine (hp b y l (h1.1.symm ▸ h1.2.symm ▸ hy)).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  have HC := fun e ↦ Hc M γ hM hγc' h hh n L' L m hmL hLL hs'.1 k hLk hkm e (u 1 e) (u 2 e)
    (hu 1 e) (hu 2 e) Ωk hΩ hgoodU
  -- `c_k`
  let σL : ℝ := sigmaBar M L
  have hσLdef : σL = sigmaBar M L := rfl
  let f : Fin d → ShellField d → ℝ := fun e J ↦ vecNorm (os3Fit i J e)
  have hf : f = fun e J ↦ vecNorm (os3Fit i J e) := rfl
  have hfit := fun e ↦ Hf M γ cstar hM n L' L m hs' i k hLk.le e
  have hfm : ∀ e, Measurable (f e) := fun e ↦ (hfit e).1
  let q : Fin d → (ℤ → ShellField d) × ShellField d × ShellField d → ℝ := fun e p ↦
    foNegForcing (sigmaBar M L') x₀ m (partitionForcing (p.1 k) k x₀ m (u 1 e p).toFun) +
      foNegForcing (sigmaBar M L') x₀ m
        (partitionForcing (p.1 k) k x₀ m fun y ↦ vecDot (basisVec e) y) +
    foNegForcing (sigmaBar M L') x₀ m (partitionForcing p.2.1 k x₀ m (u 2 e p).toFun) +
      foNegForcing (sigmaBar M L') x₀ m
        (partitionForcing p.2.1 k x₀ m fun y ↦ vecDot (basisVec e) y)
  have hq : q =
      fun e p ↦
    foNegForcing (sigmaBar M L') x₀ m (partitionForcing (p.1 k) k x₀ m (u 1 e p).toFun) +
      foNegForcing (sigmaBar M L') x₀ m
        (partitionForcing (p.1 k) k x₀ m fun y ↦ vecDot (basisVec e) y) +
    foNegForcing (sigmaBar M L') x₀ m (partitionForcing p.2.1 k x₀ m (u 2 e p).toFun) +
      foNegForcing (sigmaBar M L') x₀ m
        (partitionForcing p.2.1 k x₀ m fun y ↦ vecDot (basisVec e) y) := rfl
  have hqm : ∀ e, Measurable (Ωk.indicator (q e)) := fun e ↦ (HC e).1
  have hq0 : ∀ e p, 0 ≤ q e p := fun e p ↦ by
    have h0 : ∀ g, 0 ≤ foNegForcing (sigmaBar M L') x₀ m g := fun g ↦
      foNegForcing_nonneg hσ.le ..
    exact add_nonneg (add_nonneg (add_nonneg (h0 _) (h0 _)) (h0 _)) (h0 _)
  let T : Fin d → (ℤ → ShellField d) × ShellField d × ShellField d → ℝ := fun e p ↦
    σL⁻¹ * (f e (p.1 k) + f e p.2.1) + Cp * Ωk.indicator (q e) p
  have hT : T =
      fun e p ↦
    σL⁻¹ * (f e (p.1 k) + f e p.2.1) + Cp * Ωk.indicator (q e) p := rfl
  have hTm : ∀ e, Measurable (T e) := fun e ↦
    ((((hfm e).comp (hmk.comp measurable_fst)).add ((hfm e).comp measurable_snd.fst)).const_mul
      _).add ((hqm e).const_mul _)
  have hT0 : ∀ e p, 0 ≤ T e p := fun e p ↦
    add_nonneg (mul_nonneg (inv_nonneg.2 hσL.le) (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)))
      (mul_nonneg hCp.le (Set.indicator_nonneg (fun p _ ↦ hq0 e p) _))
  let cr : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ := fun p ↦
    ∑ e, (d : ℝ) * T e p
  have hcr : cr =
      fun p ↦
    ∑ e, (d : ℝ) * T e p := rfl
  have hcrm : Measurable cr := Finset.measurable_fun_sum _ fun e _ ↦ (hTm e).const_mul _
  have hcr0 : ∀ p, 0 ≤ cr p := fun p ↦ Finset.sum_nonneg fun e _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hT0 e p)
  -- `X_k`
  let S : Set (Vec d) := foNbhd k (cube x₀ m)
  have hS : S = foNbhd k (cube x₀ m) := rfl
  let sz : ShellField d → ℝ := fun J ↦ (Root.shellSize γ k S J).toReal
  have hsz : sz = fun J ↦ (Root.shellSize γ k S J).toReal := rfl
  have hszm : Measurable sz := (Root.measurable_shellSize _ _ _).ennreal_toReal
  have hgrad := Hg M γ cstar hM n L' L m hs' i h j hh1
    (by rw [show m - L' = (m - L) + (L - L') by ring, hmL, hLL]; ring) k
  let a : ℝ := (√γ)⁻¹ * σL⁻¹
  have ha : a = (√γ)⁻¹ * σL⁻¹ := rfl
  have ha0 : 0 ≤ a := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 hσL.le)
  let X : ShellField d × ShellField d × ShellField d → ℝ := fun p ↦
    (1 + (sz p.1 + sz p.2.1 + sz p.2.2) + a * (os3Grad i h p.1 + os3Grad i h p.2.1)) ^ 2
  have hX : X =
      fun p ↦
    (1 + (sz p.1 + sz p.2.1 + sz p.2.2) + a * (os3Grad i h p.1 + os3Grad i h p.2.1)) ^ 2 := rfl
  have hXm : Measurable X := by
    refine ((measurable_const.add (((hszm.comp measurable_fst).add (hszm.comp
      measurable_snd.fst)).add (hszm.comp measurable_snd.snd))).add (Measurable.const_mul
        ((hgrad.1.comp measurable_fst).add (hgrad.1.comp measurable_snd.fst)) _)).pow_const 2
  refine ⟨fun p ↦ ENNReal.ofReal (cr p), X, hcrm.ennreal_ofReal, hXm, fun p ↦ sq_nonneg _,
    ?_, ?_, ?_⟩
  · -- the pathwise bound
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω j' j'' hp
    let p : (ℤ → ShellField d) × ShellField d × ShellField d := (ω, j', j'')
    have hpdef : p = (ω, j', j'') := rfl
    let Z : ℝ := sz (ω k) + sz j' + sz j''
    have hZ : Z = sz (ω k) + sz j' + sz j'' := rfl
    let W : ℝ := a * (os3Grad i h (ω k) + os3Grad i h j')
    have hW : W = a * (os3Grad i h (ω k) + os3Grad i h j') := rfl
    have hq' : 0 < √γ := Real.sqrt_pos.2 hγ0
    have hZ0 : 0 ≤ Z := add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
    have hW0 : 0 ≤ W := mul_nonneg ha0 (add_nonneg (os3Grad_nonneg ..) (os3Grad_nonneg ..))
    have hSb : Bornology.IsBounded S := (AnomalousScaling.TwoLevel.isBox_cube x₀ m).isBounded.add
      (Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _)
    let B : ℝ := Ci * √γ * Z
    have hBdef : B = Ci * √γ * Z := rfl
    have hB : ∀ J : ShellField d, sz J ≤ Z →
        (sigmaBar M L' : ℝ)⁻¹ * (Root.shellSize 0 k S J).toReal ≤ B := fun J hJ ↦ by
      have h1 := hin₁.2.2.2 S J
      have hfin : Root.shellSize γ k S J ≠ ∞ := by
        have h0 := AnomalousScaling.TwoLevel.chain_shellSize_ne_top k J hSb
        rw [Root.shellSize, show (3 : ℝ) ^ (-((0 : ℝ) * k)) = 1 by simp, ENNReal.ofReal_one,
          one_mul] at h0
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 hσ.le)] at h2
      rw [ENNReal.toReal_ofReal (mul_nonneg hCi.le hq'.le)] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hJ (mul_nonneg hCi.le hq'.le))
    have hZsum : sz (ω k) ≤ Z ∧ sz j' ≤ Z ∧ sz j'' ≤ Z := by
      have h0 : ∀ J, 0 ≤ sz J := fun J ↦ ENNReal.toReal_nonneg
      refine ⟨?_, ?_, ?_⟩ <;> rw [hZ] <;> linarith only [h0 (ω k), h0 j', h0 j'']
    have hgood : IsFoGood s (sigmaBar M L') L' (εp / (2 * j * h)) x mV (os3Eta M L m k p) :=
      fun b y l hy ↦ (hp b y l hy).trans
        (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    have hgood' : IsFoGood s (sigmaBar M L') L' (min εp εc / (2 * j * h)) x mV
      (os3Eta M L m k p) := hp
    have H := Hp M (hMγ.le.trans hγ256) h (hMγ ▸ hh) n L' L m hmL hLL hs' i k hLk hkm p hω hgood
      (fun e ↦ u 1 e p) (fun e ↦ u 2 e p) (fun e ↦ hu 1 e p) (fun e ↦ hu 2 e p) B
      (hB _ hZsum.1) (hB _ hZsum.2.1) (hB _ hZsum.2.2)
    simp only [hMγ] at H
    let g : ℝ := γ ^ (-(1 / 128) : ℝ)
    have hg : g = γ ^ (-(1 / 128) : ℝ) := rfl
    let P : ℝ := σL⁻¹ * (os3Grad i h (ω k) + os3Grad i h j')
    have hP : P =
        σL⁻¹ * (os3Grad i h (ω k) + os3Grad i h j') := rfl
    let τ : ℝ := |1 - σL / sigmaBar M L'|
    have hτ : τ = |1 - σL / sigmaBar M L'| := rfl
    let rest : ℝ := B * h * g * (1 + g * ς p) * (ς p + B) + τ * (h * P) + P * ς p
    have hrest : rest =
        B * h * g * (1 + g * ς p) * (ς p + B) + τ * (h * P) + P * ς p := rfl
    have hς0 : 0 ≤ ς p := Finset.sum_nonneg fun l _ ↦ Real.iSup_nonneg fun _ ↦
      foError_nonneg (by positivity) ..
    have hg1 : 1 ≤ g := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hγ0
      (hγ256.trans (by norm_num)) (by norm_num)
    have hP0 : 0 ≤ P := mul_nonneg (inv_nonneg.2 hσL.le)
      (add_nonneg (os3Grad_nonneg ..) (os3Grad_nonneg ..))
    have habs : rest ≤ (Ci * (1 + Ci) + Ci + 1) * (√γ * g) * (h : ℝ) ^ 4 * X (ω k, j', j'') *
        (1 + g * ς p) ^ 2 * (ς p + √γ) := by
      refine os3_absorb (W := W) hCi.le hZ0 hg1 hhr hW0 hς0 hq'.le
        (Real.sqrt_le_one.2 (hγ256.trans (by norm_num))) hBdef ?_ ?_ ?_ ?_
      · rw [Real.sq_sqrt hγ0.le, hτ, abs_sub_comm]
        exact hin₂.2.1
      · rw [hP, hW, ha]
        field_simp
      · change W ≤ (1 + Z + W) ^ 2
        have h1 : 1 ≤ 1 + Z + W := by linarith only [hZ0, hW0]
        exact (show W ≤ 1 + Z + W by linarith only [hZ0]).trans (le_self_pow₀ h1 two_ne_zero)
      · change Z * (1 + Z) ≤ (1 + Z + W) ^ 2
        have h1 : Z * (1 + Z) ≤ (1 + Z + W) * (1 + Z + W) :=
          mul_le_mul (by linarith only [hW0]) (by linarith only [hW0])
            (by linarith only [hZ0]) (by linarith only [hZ0, hW0])
        rwa [sq]
    have hrest0 : 0 ≤ rest := by
      have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hCi.le hq'.le) hZ0
      have hg0 : 0 ≤ g := zero_le_one.trans hg1
      have hτ0 : 0 ≤ τ := abs_nonneg _
      have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB0 h0) hg0)
        (add_nonneg zero_le_one (mul_nonneg hg0 hς0))) (add_nonneg hς0 hB0))
        (mul_nonneg hτ0 (mul_nonneg h0 hP0))) (mul_nonneg hP0 hς0)
    have hbound : matrixOperatorNorm (coarseSlope M hs' i ω -
        coarseSlope M hs' i (Function.update ω k j')) ≤ cr p + d * d * Cp * rest := by
      refine H.trans ?_
      have h1 : ∀ e : Fin d, (d : ℝ) * (vecNorm (σL⁻¹ • (os3Fit i (ω k) e - os3Fit i j' e)) +
          Cp * (q e p + B * h * g * (1 + g * ς p) * (ς p + B) + τ * (h * P) + P * ς p)) ≤
          d * T e p + d * Cp * rest := fun e ↦ by
        have h2 : vecNorm (σL⁻¹ • (os3Fit i (ω k) e - os3Fit i j' e)) ≤
            σL⁻¹ * (f e (ω k) + f e j') := by
          change ‖WithLp.toLp 2 (σL⁻¹ • (os3Fit i (ω k) e - os3Fit i j' e))‖ ≤
            σL⁻¹ * (‖WithLp.toLp 2 (os3Fit i (ω k) e)‖ + ‖WithLp.toLp 2 (os3Fit i j' e)‖)
          rw [WithLp.toLp_smul, WithLp.toLp_sub, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hσL.le)]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 hσL.le)
        rw [hT]
        simp only [Set.indicator_of_mem (show p ∈ Ωk from hp), hrest]
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d)
        linear_combination h3
      refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hcr]
      simp only [mul_assoc]
    refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
    have hdd : (0 : ℝ) ≤ d * d * Cp :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCp.le
    rw [ENNReal.ofReal_add (hcr0 _) (mul_nonneg hdd hrest0)]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hrpow : γ ^ (1 / 2 - 1 / 128 : ℝ) = √γ * g := by
      rw [hg, Real.sqrt_eq_rpow, ← Real.rpow_add hγ0]
      congr 1
    rw [hrpow]
    refine (mul_le_mul_of_nonneg_left habs hdd).trans ?_
    have hX0 : 0 ≤ X (ω k, j', j'') := sq_nonneg _
    have hg0 : 0 ≤ g := zero_le_one.trans hg1
    have hv : 0 ≤ 1 + g * ς p := add_nonneg zero_le_one (mul_nonneg hg0 hς0)
    let Y : ℝ := (√γ * g) * (h : ℝ) ^ 4 * X (ω k, j', j'') * (1 + g * ς p) ^ 2 * (ς p + √γ)
    have hY : Y =
        (√γ * g) * (h : ℝ) ^ 4 * X (ω k, j', j'') * (1 + g * ς p) ^ 2 * (ς p + √γ) := rfl
    have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq'.le hg0)
      (pow_nonneg (Nat.cast_nonneg _) _)) hX0) (sq_nonneg _)) (add_nonneg hς0 hq'.le)
    have e1 : (d : ℝ) * d * Cp * ((Ci * (1 + Ci) + Ci + 1) * (√γ * g) * (h : ℝ) ^ 4 *
        X (ω k, j', j'') * (1 + g * ς p) ^ 2 * (ς p + √γ)) = K₁ * Y := by
      simp only [hK₁, hY, mul_assoc]
    have e2 : (K₁ + K₂ + K₃) * (√γ * g) * (h : ℝ) ^ 4 * X (ω k, j', j'') * (1 + g * ς p) ^ 2 *
        (ς p + √γ) = (K₁ + K₂ + K₃) * Y := by
      simp only [hY, mul_assoc]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hK₂0.le).trans
      (le_add_of_nonneg_right hK₃0.le)) hY0
  · -- the conditional norm of `c_k`
    refine os3_condNorm (by omega) hcrm.ennreal_ofReal ?_
    intro B hB A ν'
    let w₁ : ℝ := (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(1 - γ) * ((k - L : ℤ) : ℝ))
    have hw₁ : w₁ =
        (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(1 - γ) * ((k - L : ℤ) : ℝ)) := rfl
    let w₂ : ℝ := √(1 + (((m - k).toNat : ℕ) : ℝ)) *
      (3 : ℝ) ^ (-(((m - k).toNat : ℕ) : ℝ) / 4)
    have hw₂ : w₂ =
        √(1 + (((m - k).toNat : ℕ) : ℝ)) *
      (3 : ℝ) ^ (-(((m - k).toNat : ℕ) : ℝ) / 4) := rfl
    have hkL : (0 : ℝ) ≤ ((k - L : ℤ) : ℝ) := Int.cast_nonneg (by omega)
    have hw₁0 : 0 ≤ w₁ := mul_nonneg (add_nonneg zero_le_one hkL)
      (Real.rpow_nonneg zero_le_three _)
    have hw₂0 : 0 ≤ w₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg zero_le_three _)
    have hweight : oneShellWeight γ L m k = w₁ + w₂ := by
      have h1 : (((m - k).toNat : ℕ) : ℝ) = (m : ℝ) - k := by
        rw [show (((m - k).toNat : ℕ) : ℝ) = (((m - k).toNat : ℤ) : ℝ) from rfl,
          Int.toNat_of_nonneg (by omega), Int.cast_sub]
      rw [oneShellWeight, ite_eq_right (by omega), hw₁, hw₂, h1, Int.cast_sub]
    let F : ℝ := Cf * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L))
    have hF : F =
        Cf * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L)) := rfl
    have hF0 : 0 ≤ F := mul_nonneg (mul_nonneg (mul_nonneg hCf.le
      (Real.rpow_nonneg zero_le_three _)) (add_nonneg zero_le_one hkL))
      (zpow_nonneg zero_le_three _)
    have hFw : σL⁻¹ * F ≤ Cf * Ci * √γ * w₁ := by
      have h1 : σL⁻¹ * (3 : ℝ) ^ (γ * (L : ℝ)) ≤ Ci * √γ := hin₃.1
      have h2 : (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ (-(k - L)) =
          (3 : ℝ) ^ (γ * (L : ℝ)) * (3 : ℝ) ^ (-(1 - γ) * ((k - L : ℤ) : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
        congr 1
        push_cast
        ring
      have e1 : σL⁻¹ * F = Cf * (σL⁻¹ * (3 : ℝ) ^ (γ * (L : ℝ))) * w₁ := by
        rw [hF, hw₁]
        linear_combination (σL⁻¹ * Cf * (1 + ((k - L : ℤ) : ℝ))) * h2
      rw [e1, show Cf * Ci * √γ = Cf * (Ci * √γ) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCf.le) hw₁0
    let G : ℝ := Cc * √γ * w₂
    have hG : G = Cc * √γ * w₂ := rfl
    have hG0 : 0 ≤ G := mul_nonneg (mul_nonneg hCc.le (Real.sqrt_nonneg _)) hw₂0
    have hr : ∀ e : Fin d, eLpNorm (Ωk.indicator (q e)) 4
        ((M.P.toMeasure.restrict A).prod (ν.prod ν)) ≤
        ENNReal.ofReal G * M.P.toMeasure A ^ (1 / 4 : ℝ) := fun e ↦ by
      refine ((HC e).2 B hB).trans_eq ?_
      rw [hG, hw₂, ← mul_assoc]
    have H := os3_copy_moment M k hB hfm (r := fun e ↦ Ωk.indicator (q e)) (a := σL⁻¹)
      (b := Cp) (w := (d : ℝ)) (inv_nonneg.2 hσL.le) hCp.le (Nat.cast_nonneg _) hF0 hG0
      (fun e ↦ (hfit e).2) hr
    have hcr' : eLpNorm (fun p ↦ ENNReal.ofReal (cr p)) 4
          ((M.P.toMeasure.restrict A).prod (ν.prod ν)) =
        eLpNorm cr 4 ((M.P.toMeasure.restrict A).prod (ν.prod ν)) :=
      eLpNorm_congr_enorm_ae hcrm.ennreal_ofReal.aestronglyMeasurable
        hcrm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
          rw [enorm_eq_self, Real.enorm_of_nonneg (hcr0 p)])
    change eLpNorm (fun p ↦ ENNReal.ofReal (cr p)) 4
      ((M.P.toMeasure.restrict A).prod (ν.prod ν)) ≤ _
    rw [hcr']
    have hcrT : cr = fun p ↦
        ∑ e, (d : ℝ) * (σL⁻¹ * (f e (p.1 k) + f e p.2.1) + Cp * Ωk.indicator (q e) p) := by
      rw [hcr, hT]
    rw [hcrT]
    refine H.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [Fintype.card_fin, hweight]
    have h1 : (d : ℝ) * (σL⁻¹ * (F + F) + Cp * G) ≤
        d * ((2 * Cf * Ci + Cp * Cc) * √γ * (w₁ + w₂)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h2 : 0 ≤ Cp * Cc * √γ * w₁ :=
        mul_nonneg (mul_nonneg (mul_nonneg hCp.le hCc.le) (Real.sqrt_nonneg _)) hw₁0
      have h3 : 0 ≤ 2 * Cf * Ci * √γ * w₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCf.le) hCi.le)
          (Real.sqrt_nonneg _)) hw₂0
      rw [hG]
      linear_combination 2 * hFw + h2 + h3
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
    have h4 : 0 ≤ (K₁ + K₃) * √γ * (w₁ + w₂) :=
      mul_nonneg (mul_nonneg (add_nonneg hK₁0.le hK₃0.le) (Real.sqrt_nonneg _))
        (add_nonneg hw₁0 hw₂0)
    have e2 : (d : ℝ) * (d * ((2 * Cf * Ci + Cp * Cc) * √γ * (w₁ + w₂))) =
        K₂ * √γ * (w₁ + w₂) := by simp only [hK₂, mul_assoc]
    rw [e2]
    linear_combination h4
  · -- the moment of `X_k`
    have hA : eLpNorm sz 16 ν ≤ ENNReal.ofReal (Cz * √h) := by
      rw [show ν = M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) from rfl,
        eLpNorm_map_measure hszm.aestronglyMeasurable hmk.aemeasurable]
      have h1 := Hz M x₀ m k
      rw [hMγ] at h1
      have h2 : eLpNorm (sz ∘ fun ω : ℤ → ShellField d ↦ ω k) 16 M.P.toMeasure ≤
          eLpNorm (fun ω : ℤ → ShellField d ↦ Root.shellSize γ k S (ω k)) 16 M.P.toMeasure :=
        eLpNorm_mono_enorm (hszm.comp hmk).aestronglyMeasurable fun ω ↦ by
          rw [enorm_eq_self, Function.comp_apply, hsz, Real.enorm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      refine (h2.trans h1).trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul le_rfl (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hCz.le
      have : 1 + (m - k).toNat ≤ h := by omega
      exact_mod_cast this
    have hB : eLpNorm (os3Grad i h) 16 ν ≤
        ENNReal.ofReal (Cg * (j + 3) * (3 : ℝ) ^ (γ * (k : ℝ))) := by
      rw [show ν = M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) from rfl,
        eLpNorm_map_measure hgrad.1.aestronglyMeasurable hmk.aemeasurable]
      exact hgrad.2
    have H := os3_X_moment hszm hgrad.1 hγ0 hσL (Real.rpow_nonneg zero_le_three _) hCz.le
      (mul_nonneg hCg.le (add_nonneg (Nat.cast_nonneg j) zero_le_three)) hCi.le hh1 hA hB hin₄.1
    have e1 : X = fun p ↦ (1 + (sz p.1 + sz p.2.1 + sz p.2.2) +
        (√γ)⁻¹ * σL⁻¹ * (os3Grad i h p.1 + os3Grad i h p.2.1)) ^ 2 := by
      rw [hX, ha]
    rw [e1]
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hK₃]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hK₁0.le hK₂0.le))
      (sq_nonneg _)

end AnomalousScaling.FirstOrder
