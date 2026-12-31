module

public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.Root.Defs.Canonical
public import ScalarMultifractal.Increments.Viscous.Skew
public import AnomalousScaling.Frozen.Defs.latticePt
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Cells
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.RegC.Representative
import AnomalousScaling.TwoLevel.A2.LocalizedDrift
import AnomalousScaling.TwoLevel.A2.SkewDrift
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # The forcing of the comparison on the window of a cell (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "The comparison on `W_P`". A solution with the
cutoff `0` around a cell of scale `k` solves the equation with the cutoff `k + 2` and the forcing
`(∇·(k_0 - k_{k+2})) (u - (u)_W)`. The localized regularity estimate for the cutoff `L`, with `k_0 - k_L` as a
small skew perturbation, bounds its Hölder size. The count of bad scales is tested on a copy of the environment
with the same cutoff fields up to `L`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- The window `x + □_{k+2}` around the cell of scale `k` with the centre `x = 3^k z`. -/
@[expose] noncomputable def cellWindow (k : ℤ) (z : Fin d → ℤ) : Window d where
  rot := 1
  centre := latticePt k z
  scale := k + 2
  centre_mem := ⟨z, by rw [add_sub_cancel_right]; rfl⟩

/-- The carrier of the window of a cell. -/
theorem cellWindow_carrier (k : ℤ) (z : Fin d → ℤ) :
    (cellWindow k z).carrier = cube (latticePt k z) (k + 2) := compare_rotCube_one _ _

private theorem ball_subset_nbhd [NeZero d] (k : ℤ) (z : Fin d → ℤ) :
    {x : Vec d | ‖x - latticePt k z‖ < 2 / 3 * (3 : ℝ) ^ (k + 2)} ⊆
      matVecMul ((cellWindow k z).rot : Mat d) ⁻¹' (cellWindow k z).nbhd (rhoC d) := by
  intro x hx
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d))
  have hρ : 2 / 3 < rhoC d := by
    have : (0 : ℝ) ≤ rho2 d := by unfold rho2; positivity
    unfold rhoC
    linarith only [this]
  have h1 : matVecMul (1 : Mat d) x = x := Matrix.one_mulVec x
  have hc : matVecMul (1 : Mat d) (latticePt k z) = latticePt k z := Matrix.one_mulVec _
  refine ⟨latticePt k z, hc ▸ (cellWindow k z).centre_mem_carrier, ?_⟩
  change vecNorm (matVecMul (1 : Mat d) x - latticePt k z) < rhoC d * Real.sqrt d * (3 : ℝ) ^ (k + 2)
  rw [h1]
  calc vecNorm (x - latticePt k z) ≤ Real.sqrt d * ‖x - latticePt k z‖ :=
        QuenchedIntermittency.ShellQuadrupole.vecNorm_le_sqrt_mul_norm _
    _ < Real.sqrt d * (2 / 3 * (3 : ℝ) ^ (k + 2)) := mul_lt_mul_of_pos_left hx hd
    _ ≤ Real.sqrt d * (rhoC d * (3 : ℝ) ^ (k + 2)) := by gcongr
    _ = _ := by ring

/-- A weak solution stays one if the coefficients change outside the domain only. -/
theorem isDivFormWeakSolutionOn_congr_on {U : Set (Vec d)} (hU : MeasurableSet U) {a b : CoeffField d}
    (h : Set.EqOn a b U) {u : H1Function U} {g : Vec d → Vec d} (hu : IsDivFormWeakSolutionOn a U u g) :
    IsDivFormWeakSolutionOn b U u g := fun φ ↦ by
  rw [← hu φ]
  exact setIntegral_congr_fun hU fun x hx ↦ by simp only [h hx]

private theorem bandForcing_split (ω : ℤ → ShellField d) (i j l : ℤ) :
    bandForcing ω l i = bandForcing ω j i + bandForcing ω l j := by
  funext x m
  have h (a b : ℤ) (p q : Fin d) : DifferentiableAt ℝ (fun y ↦ shellBand ω a b y p q) x :=
    (contDiff_shellBand ω a b p q).differentiable two_ne_zero x
  simp only [bandForcing, skewFieldDiv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hs : (fun y ↦ shellBand ω i l y p m) = fun y ↦ shellBand ω i j y p m + shellBand ω j l y p m := by
    funext y
    simp only [shellBand, Matrix.sub_apply]
    ring
  rw [hs]
  unfold euclideanCoordDeriv
  rw [fderiv_fun_add (h i j p m) (h j l p m)]
  rfl

/-- **The size of the forcing.** On the window `W = x + □_{k+2}` of a cell, for a solution `u` with the
cutoff `0` on `x + □_{k+3}`, the forcing `(u - (u)_W) ∇·(k_0 - k_{k+2})` has size at most `τ M(x + □_{k+3}; u)`. -/
theorem exists_forcing_size_le (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX τ : ℝ} (hcstar : 0 < cstar) (hCX : 1 ≤ CX)
    (hT : IsRegularityTriple d cstar ε₀ δcnt CX) (hτ : 0 < τ) :
    ∃ γ₀ H : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {h : ℕ}, H ≤ (h : ℝ) → ∀ (ω ω' : ℤ → ShellField d) {k L : ℤ} (z : Fin d → ℤ), k + 2 ≤ L →
      let x := latticePt k z
      let W := cube x (k + 2)
      let U := cube x (k + 3)
      CutoffsAgree M L U ω ω' →
      windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ (cellWindow k z) L ω' ≤
        ENNReal.ofReal (|Real.log γ| / (16 * CX)) →
      skewSize 1 (k + 2) W (shellBand ω (k + 2) L) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (γ * ((k + 2 : ℤ) : ℝ)) * γ ^ (-(3 / 8) : ℝ)) →
      skewSize 1 L U (shellBand ω L 0) ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * L) * γ ^ (-(3 / 8) : ℝ)) →
      ∀ u : H1Function U, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) U u 0 →
      sizeDelta (sigmaBar M) (k + 2) W
        (fun y ↦ (u.toFun y - volumeAverage W u.toFun) • bandForcing ω 0 (k + 2) y) ≤
          ENNReal.ofReal (τ * cubeOscillation U (k + 3) u.toFun) := by
  obtain ⟨γ₁, hγ₁, t₀, H, Cr, ht₀, -, hCr, hreg⟩ := hT
  obtain ⟨γ₂, hγ₂, Cd, hCd, hdrift⟩ := exists_twoLevel_skew_drift d hcstar
  obtain ⟨A, γ₃, hA, hγ₃, hγ₃4, hsize⟩ := exists_band_size_le d hcstar
  let B := 2 * Cd * (Cr * Real.exp CX)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min ((t₀ / A) ^ (8 : ℕ)) ((τ / B) ^ (16 : ℕ))))), H,
    lt_min hγ₁.1 (lt_min hγ₂.1 (lt_min hγ₃ (lt_min (pow_pos (div_pos ht₀.1 hA) _) (by positivity)))), ?_⟩
  intro γ M hM hγ h hh ω ω' k L z hkL x W U hagree hcount hlow hup u hu
  simp only [le_min_iff] at hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.2.2.1.trans (hγ₃4.trans (by norm_num))
  have hroot {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (hn : n ≠ 0) (hle : γ ≤ a ^ n) : γ ^ (1 / (n : ℝ)) ≤ a := by
    have h' := Real.rpow_le_rpow hγ0.le hle (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [one_div, Real.pow_rpow_inv_natCast ha hn, ← one_div] at h'
  have hUr : rotCube (1 : Mat d) x (k + 2 + 1) = U := by
    rw [compare_rotCube_one, add_assoc]
    rfl
  have hWU : W ⊆ U := chainA_cube_subset x (by omega)
  have hUm : MeasurableSet U := (cube_isDomain x (k + 3)).1.measurableSet
  -- the equation with the cutoff `L` of the copy
  let K := shellBand ω L 0
  have hK : IsSkewW2Infty U K := isSkewW2Infty_shellBand ω L 0 x (k + 3)
  have hu' : IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu L ω' y + K y) U u 0 :=
    isDivFormWeakSolutionOn_congr_on hUm (fun y hy ↦ by
      rw [coeffField_eq_add_shellBand M.nu ω L 0 y, hagree L le_rfl hy]) hu
  have hKt : skewSize (sigmaBar M L) L U K ≤ ENNReal.ofReal t₀ := by
    refine (hsize γ M hM hγ.2.2.1 L U K hup).trans (ENNReal.ofReal_le_ofReal ?_)
    have h8 := hroot (div_pos ht₀.1 hA).le 8 (by norm_num) hγ.2.2.2.1
    push_cast at h8
    exact (le_div_iff₀' hA).1 h8
  -- the count
  let X := windowCount M.nu (sigmaBar M) δcnt ε₀ h ∅ (cellWindow k z) L ω'
  have hX : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcount
  have hthr : regularityThreshold ∅ (k + 2) h ε₀ = countThreshold ε₀ h ∅ (k + 2) := by
    funext l
    simp [regularityThreshold, countThreshold]
  let Mo := cubeOscillation U (k + 3) u.toFun
  have hMo : 0 ≤ Mo := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hexp : Real.exp (CX * (X.toReal + 1)) ≤ Real.exp CX * γ ^ (-(1 / 16) : ℝ) := by
    rw [mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [Real.rpow_def_of_pos hγ0, Real.exp_le_exp]
    have hx := ENNReal.toReal_le_of_le_ofReal (by positivity) hcount
    rw [abs_of_nonpos (Real.log_nonpos hγ0.le hγ1)] at hx
    refine (mul_le_mul_of_nonneg_left hx (by linarith)).trans_eq ?_
    have : CX ≠ 0 := by linarith
    field_simp
  have key := hreg γ M hM hγ.1 h hh ∅ (by simp) (l₁ := k + 2) (m := L) hkL 1 (one_mem _) x _
    (ball_subset_nbhd k z) ω'
  rw [hUr, show k + 2 + 1 = k + 3 by ring, hthr] at key
  have hzero : sizeDelta (fun j ↦ (Annealed.sigmaBar M j : ℝ)) (k + 3) U (0 : Vec d → Vec d) = 0 := by
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      sizeDelta_smul (fun j ↦ (Annealed.sigmaBar M j : ℝ)) (k + 3) U 0 (0 : Vec d → Vec d)
  have hloc := (key K hK (.inr hKt) 0 MemLp.zero u hu' 1 le_rfl).2
  have hMl : (if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) *
      normalizedSize (fun j ↦ (Annealed.sigmaBar M j : ℝ)) 1 (k + 3) U u.toFun 0 =
        ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)) * Mo) := by
    rw [ite_eq_right hX, normalizedSize, hzero, mul_zero, add_zero, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  change (if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) *
      normalizedSize (fun j ↦ (Annealed.sigmaBar M j : ℝ)) 1 (k + 3) U u.toFun 0 ≠ ⊤ → _ at hloc
  obtain ⟨v, hcont, hae, hhol, hbdd⟩ := hloc (hMl ▸ ENNReal.ofReal_ne_top)
  let R := Cr * (Real.exp (CX * (X.toReal + 1)) * Mo)
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hRe : Cr * ((if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) *
      normalizedSize (fun j ↦ (Annealed.sigmaBar M j : ℝ)) 1 (k + 3) U u.toFun 0).toReal = R := by
    rw [hMl, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨hv, haeW, hhW, hbW⟩ := regularity_representative_on_topCube (one_mem _) x (k + 2) u.toFun v R
    hcont hae (hRe ▸ hhol) (hRe ▸ hbdd)
  -- the two bands
  let q := γ ^ (-(3 / 8) : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg hγ0.le _
  have hone : rotCube (1 : Mat d) x (k + 2) = W := compare_rotCube_one x (k + 2)
  have hsmall : Cd * Real.sqrt γ * q * R ≤ τ * Mo / 2 := by
    have h16 := hroot (div_pos hτ hB).le 16 (by norm_num) hγ.2.2.2.2
    push_cast at h16
    have hpow : Real.sqrt γ * q * γ ^ (-(1 / 16) : ℝ) = γ ^ (1 / 16 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ0, ← Real.rpow_add hγ0]
      norm_num
    calc Cd * Real.sqrt γ * q * R
        ≤ Cd * Real.sqrt γ * q * (Cr * (Real.exp CX * γ ^ (-(1 / 16) : ℝ) * Mo)) := by
          dsimp only [R]
          gcongr
      _ = B * γ ^ (1 / 16 : ℝ) * Mo / 2 := by
          rw [← hpow]
          dsimp only [B]
          ring
      _ ≤ τ * Mo / 2 := by
          have := (le_div_iff₀' hB).1 h16
          gcongr
  have hband (i j : ℤ) (hs : skewSize 1 (k + 2) W (shellBand ω i j) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (γ * ((k + 2 : ℤ) : ℝ)) * q)) :
      sizeDelta (sigmaBar M) (k + 2) W
        (fun y ↦ (v y - volumeAverage W v) • bandForcing ω j i y) ≤ ENNReal.ofReal (τ * Mo / 2) := by
    have h' := hdrift M hM hγ.2.1 1 (one_mem _) x (k + 2) v hv (shellBand ω i j)
      (hone.symm ▸ isSkewW2Infty_shellBand ω i j x (k + 2)) hR0 hq hhW hbW (hone.symm ▸ hs)
      1 (one_mem _) x (k + 2) le_rfl subset_rfl
    rw [hone, sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h'
    exact h'.trans (ENNReal.ofReal_le_ofReal hsmall)
  have hsum := (sizeDelta_add_le (sigmaBar M) (k + 2) W _ _).trans
    (add_le_add (hband (k + 2) L hlow) (hband L 0 (skewSize_descend hγ1 hq hkL hWU hup)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
  rw [hone] at haeW
  have havg : volumeAverage W v = volumeAverage W u.toFun := by
    rw [volumeAverage, volumeAverage, integral_congr_ae haeW]
  refine (twoLevel_sizeDelta_congr_ae (sigmaBar M) (k + 2) ?_).trans_le hsum
  filter_upwards [haeW] with y hy
  rw [Pi.add_apply, ← smul_add, hy, havg, bandForcing_split ω (k + 2) L 0]
  rfl

end ScalarMultifractal.Viscous
