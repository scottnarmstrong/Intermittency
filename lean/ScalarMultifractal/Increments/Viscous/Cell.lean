module

public import MatrixChaos.Frozen.Defs.frobNorm
public import ScalarMultifractal.Increments.Viscous.Fine
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.TwoLevel.WindowCD.Energy
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Root.Defs.Windows
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Genealogy.Descent.Average
import QuenchedIntermittency.Lower.Main.RetainedMoment
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Increments.Viscous.Average
import ScalarMultifractal.SignedPerm.Average

/-! # The moment in one direction on a tested cell (Section 11.3)

Source: `sections/11-increments.tex`, proof of Proposition 11.4, "Step 3: the slopes in the cells `P`" and
"The comparison on `W_P`". On a cell `K` the comparison of order two aligns the gradient of
the solution with the direction `f` on most of the cells `P` of a smaller scale; on such a cell the comparison of order `p` transfers the lower
bound for the window of `P`. All tests are made on a copy of the environment. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Viscous

variable {d : ℕ}

/-- The constants of the tests of a cell. -/
structure TestConstants (d : ℕ) where
  /-- The threshold of the count of bad scales. -/
  ε₀ : ℝ
  /-- The other threshold of the count of bad scales. -/
  δcnt : ℝ
  /-- The constant of the regularity estimate. -/
  CX : ℝ
  /-- The weight of the forcing in the maximal observables. -/
  Cδ : ℝ
  /-- The least size of the component along `f`. -/
  δ₀ : ℝ
  /-- The bound of the matrices. -/
  C₂ : ℝ
  /-- The bound of the observable of order two. -/
  K₂ : ℝ
  /-- The bound of the observable of order `p`. -/
  K₃ : ℝ
  /-- The least alignment of a slope with `f`. -/
  θ : ℝ
  /-- The constant of the lower bound in one direction. -/
  cdir : ℝ
  /-- The distance of the directions. -/
  δ : ℝ
  /-- A net of unit slopes. -/
  net : Finset (Vec d)

/-- The sign and size conditions on the constants: `net` consists of unit slopes, and every unit slope is within `δ₀ / C₂`
of one of them. -/
structure TestConstants.Admissible (T : TestConstants d) : Prop where
  CX : 1 ≤ T.CX
  Cδ : 0 < T.Cδ
  δ₀ : 0 < T.δ₀
  δ₀_le : T.δ₀ ≤ 1
  C₂ : 1 ≤ T.C₂
  K₂ : 0 < T.K₂
  K₃ : 0 < T.K₃
  cdir : 0 < T.cdir
  θ : T.θ * (T.C₂ + 2) ≤ T.δ₀
  net_unit : ∀ ζ ∈ T.net, vecNorm ζ = 1
  net : ∀ ζ : Vec d, vecNorm ζ = 1 → ∃ ζ₀ ∈ T.net, T.C₂ * vecNorm (ζ - ζ₀) ≤ T.δ₀

variable [NeZero d]

/-- **The tests of a small cell** `P` of scale `k`: its scales are good, the observables of order `p` of its window are
at most `K₃^p S`, and the lower bound in the directions close to `e` holds for the slopes aligned with `f`. -/
structure SmallCell (T : TestConstants d) (M : ABKModel d) (ε : ℝ) (b h : ℕ) (p : ℝ) (n L k : ℤ) (e f : Vec d)
    (S : ℝ≥0∞) (z : Fin d → ℤ) (ω : ℤ → ShellField d) : Prop where
  /-- The scales are good. -/
  fine : FineCell M ε T.ε₀ T.δcnt T.CX h b L k z ω
  /-- The observables of order `p` are bounded. -/
  flat : ∑ i : Fin d, flatObservable (sigmaBar M) T.Cδ M.nu n (Pi.single i 1) p (k + 2) (cellWindow k z) ω ≤
    ENNReal.ofReal (T.K₃ ^ p) * S
  /-- The lower bound in one direction. -/
  direction : ∀ ζ v : Vec d, vecNorm ζ = 1 → vecNorm v = 1 → T.θ ≤ |vecDot f ζ| → vecNorm (v - e) ≤ T.δ →
    ENNReal.ofReal (T.cdir ^ p) * S ≤ ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦
      |vecDot v (matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) ζ)| ^ p)

/-- **The tests of a large cell** `K` of scale `l`: its scales are good, the observables of order two are bounded, the
matrices of most of its cells of scale `k` are bounded and align the slopes of the net with `f`, and
most of these cells pass the tests of a small cell. -/
structure LargeCell (T : TestConstants d) (M : ABKModel d) (ε : ℝ) (b h : ℕ) (p : ℝ) (n L k l : ℤ) (e f : Vec d)
    (S : ℝ≥0∞) (w : Fin d → ℤ) (ω : ℤ → ShellField d) : Prop where
  /-- The scales are good. -/
  fine : FineCell M ε T.ε₀ T.δcnt T.CX h b L l w ω
  /-- The observables of order two are bounded. -/
  flat : ∑ i : Fin d, flatObservable (sigmaBar M) T.Cδ M.nu k (Pi.single i 1) 2 (l + 2) (cellWindow l w) ω ≤
    ENNReal.ofReal T.K₂
  /-- Most matrices are bounded and align the slopes of the net with `f`. -/
  height : ∀ ζ ∈ T.net, 95 / 100 * ((lowCellsOf k l w).ncard : ℝ) ≤ ({y | y ∈ lowCellsOf k l w ∧
    MatrixChaos.frobNorm (cubeMatrix M.nu_pos (l + 2) (latticePt l w) (cube (latticePt k y) k) ω) ≤ T.C₂ ∧
    3 * T.δ₀ ≤ |vecDot f (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l w)
      (cube (latticePt k y) k) ω) ζ)|}.ncard : ℝ)
  /-- Most cells pass the tests of a small cell. -/
  small : ({y | y ∈ lowCellsOf k l w ∧ ¬ SmallCell T M ε b h p n L k e f S y ω}.ncard : ℝ) ≤
    1 / 10 * (lowCellsOf k l w).ncard

omit [NeZero d] in
private theorem vecNorm_matVecMul_le (B : Mat d) (ζ : Vec d) :
    vecNorm (matVecMul B ζ) ≤ MatrixChaos.frobNorm B * vecNorm ζ := by
  refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm B ζ).trans ?_
  rw [← SignedPerm.matrixFrobeniusNorm_eq_frobNorm]
  exact mul_le_mul_of_nonneg_right (matrixOperatorNorm_le_matrixFrobeniusNorm B) (vecNorm_nonneg _)

omit [NeZero d] in
private theorem vecNorm_sub_comm (x y : Vec d) : vecNorm (x - y) = vecNorm (y - x) := by
  simp only [vecNorm, WithLp.toLp_sub, norm_sub_rev]

omit [NeZero d] in
private theorem abs_vecDot_sub_le {f : Vec d} (hf : vecNorm f = 1) (x y : Vec d) :
    |vecDot f x| ≤ |vecDot f y| + vecNorm (x - y) := by
  have e : vecDot f x = vecDot f y + vecDot f (x - y) := by
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  simpa only [hf, one_mul] using abs_vecDot_le_vecNorm_mul_vecNorm f (x - y)

omit [NeZero d] in
private theorem vecNorm_normalize {η : Vec d} (hη : 0 < vecNorm η) : vecNorm ((vecNorm η)⁻¹ • η) = 1 := by
  rw [chain_vecNorm_smul, abs_of_pos (inv_pos.2 hη), inv_mul_cancel₀ hη.ne']

/-- The moment on a small cell, for a gradient close to the one of the window with the slope `η`. -/
private theorem smallCell_moment {T : TestConstants d} (hT : T.Admissible) {M : ABKModel d} {ε : ℝ} {b h : ℕ} {p : ℝ}
    {n L k : ℤ} {e f : Vec d} {S : ℝ≥0∞} {z : Fin d → ℤ} {ω : ℤ → ShellField d}
    (hs : SmallCell T M ε b h p n L k e f S z ω) (hn : n ≤ k) (hp : 1 ≤ p) (hf : vecNorm f = 1)
    (X : lowCellsOf n k z → Vec d) {η v : Vec d} {t R : ℝ} (ht : 0 ≤ t) (hR : 0 < R)
    (hX : ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦ vecNorm (X y -
      matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) η) ^ p) ≤
        ENNReal.ofReal (t ^ p) * ∑ i : Fin d,
          flatObservable (sigmaBar M) T.Cδ M.nu n (Pi.single i 1) p (k + 2) (cellWindow k z) ω)
    (h₁ : 3 / 2 * T.δ₀ * R ≤ |vecDot f η|) (h₂ : vecNorm η ≤ (T.C₂ + 2) * R)
    (h₃ : t * T.K₃ ≤ T.cdir * T.δ₀ * R / 2) (hv : vecNorm v = 1) (hve : vecNorm (v - e) ≤ T.δ) :
    S ≠ ⊤ ∧ ENNReal.ofReal ((T.cdir * T.δ₀ * R) ^ p) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦ |vecDot v (X y)| ^ p) := by
  have hc := hT.cdir
  have hδ := hT.δ₀
  have hK := hT.K₃
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfη : |vecDot f η| ≤ vecNorm η := by
    simpa only [hf, one_mul] using abs_vecDot_le_vecNorm_mul_vecNorm f η
  have hη : 0 < vecNorm η := lt_of_lt_of_le (by positivity) (h₁.trans hfη)
  have hdir := hs.direction ((vecNorm η)⁻¹ • η) v (vecNorm_normalize hη) hv (by
    rw [vecDot_smul_right, abs_mul, abs_of_pos (inv_pos.2 hη), ← div_eq_inv_mul, le_div_iff₀ hη]
    by_cases hθ : 0 ≤ T.θ
    · have := mul_le_mul_of_nonneg_right hT.θ hR.le
      have := mul_le_mul_of_nonneg_left h₂ hθ
      have : 0 < T.δ₀ * R := by positivity
      nlinarith only [this, h₁, mul_le_mul_of_nonneg_left h₂ hθ, mul_le_mul_of_nonneg_right hT.θ hR.le]
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hθ).le hη.le).trans (abs_nonneg _)) hve
  have hS : S ≠ ⊤ := fun hS ↦ by
    rw [hS, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hdir
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hdir)
  refine ⟨hS, ?_⟩
  have hlow : ENNReal.ofReal ((T.cdir * vecNorm η) ^ p) * S ≤ ENNReal.ofReal (cellAvg (lowCellsOf n k z) fun y ↦
      |vecDot v (matVecMul (cubeMatrix M.nu_pos (k + 2) (latticePt k z) (cube (latticePt n y) n) ω) η)| ^ p) := by
    have h := mul_le_mul_right hdir (ENNReal.ofReal (vecNorm η ^ p))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow hη.le hc.le, mul_comm (vecNorm η)] at h
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [← gndesc_cellAvg_const_mul (lowCellsOf_finite hn z)]
    refine congrArg (cellAvg _) (funext fun y ↦ ?_)
    rw [← Real.mul_rpow hη.le (abs_nonneg _), matVecMul_smul, vecDot_smul_right, abs_mul,
      abs_of_pos (inv_pos.2 hη), mul_inv_cancel_left₀ hη.ne']
  have hup := hX.trans (mul_le_mul_right hs.flat _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow ht hK.le] at hup
  have hgap : T.cdir * T.δ₀ * R ≤ T.cdir * vecNorm η - t * T.K₃ := by
    have := mul_le_mul_of_nonneg_left (h₁.trans hfη) hc.le
    linarith only [this, h₃]
  have h0 : 0 < T.cdir * T.δ₀ * R := by positivity
  refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow h0.le hgap hp0.le)) _) ?_
  exact directional_moment_sub_le (lowCellsOf_finite hn z) X _ hv hp (by positivity) (by linarith only [hgap, h0])
    hS hlow hup

/-- **The moment in one direction on a large cell.** Let `u` be a solution with the cutoff `0` on the window
`V = x + □_{l+2+b}` of a cell which passes the tests, with an affine slope on `x + □_{l+2}` comparable to its
oscillation `N`. Then the average over the cells of scale `n` of `|v · (∇u)|^p` is at least `(c N)^p S`, for the
unit vectors `v` close to `e`. The constant `c = c_dir δ₀ / (2A)` does not depend on the tested scales. -/
theorem exists_largeCell_moment (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {T : TestConstants d}
    (hT : T.Admissible) (hreg : IsRegularityTriple d cstar T.ε₀ T.δcnt T.CX) {A : ℝ} (hA : 1 ≤ A) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ ε γ₀ H : ℝ, 0 < ε ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ {h : ℕ}, H ≤ (h : ℝ) →
      ∀ (ω ω' : ℤ → ShellField d) {n k l L : ℤ} (w : Fin d → ℤ), n ≤ k → k + 2 + b ≤ l → γ * ((l : ℝ) - k) ≤ 1 →
      l + 2 + b ≤ L → L ≤ 0 →
      let x := latticePt l w
      let V := cube x (l + 2 + b)
      CutoffsAgree M L V ω ω' →
      skewSize 1 L V (shellBand ω L 0) ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * L) * γ ^ (-(3 / 8) : ℝ)) →
      ∀ {p : ℝ}, 1 ≤ p → ∀ {e f : Vec d}, vecNorm f = 1 → ∀ {S : ℝ≥0∞},
      LargeCell T M ε b h p n L k l e f S w ω' →
      ∀ u : H1Function V, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) V u 0 →
      let N := cubeOscillation V (l + 2 + b) u.toFun
      (∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) u.toFun c ζ → N ≤ A * vecNorm ζ) →
      ∀ v : Vec d, vecNorm v = 1 → vecNorm (v - e) ≤ T.δ →
      ENNReal.ofReal ((T.cdir * T.δ₀ / (2 * A) * N) ^ p) * S ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l w) fun y ↦
          |vecDot v (volumeAverageVec (cube (latticePt n y) n) u.grad)| ^ p) := by
  classical
  obtain ⟨C, hC, H₁⟩ := exists_fine_comparison hd hT.Cδ hcstar hT.CX hreg
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₁, hγ₁, hdiff⟩ := hdiff cstar hcstar.1
  have hc := hT.cdir
  have hδ := hT.δ₀
  have hK₂ := hT.K₂
  have hK₃ := hT.K₃
  have hC₂ : 0 < T.C₂ := zero_lt_one.trans_le hT.C₂
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  -- the oscillation of the solution on the windows of most small cells
  let K : ℝ := Real.sqrt (600 * 3 ^ d * C ^ 2)
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hKsq : K ^ 2 = 600 * 3 ^ d * C ^ 2 := Real.sq_sqrt (by positivity)
  let τ : ℝ := min 1 (min (T.δ₀ / (40 * A * Real.sqrt T.K₂)) (min (T.δ₀ / (4 * K * A)) (T.cdir * T.δ₀ / (2 * K * A * T.K₃))))
  have hsq : 0 < Real.sqrt T.K₂ := Real.sqrt_pos.2 hK₂
  have hτ : 0 < τ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hτ₁ : τ * (40 * A * Real.sqrt T.K₂) ≤ T.δ₀ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₂ : τ * (4 * K * A) ≤ T.δ₀ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ₃ : τ * (2 * K * A * T.K₃) ≤ T.cdir * T.δ₀ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b, hb, ε, γ₂, H, hε, hγ₂, H₁⟩ := H₁ τ hτ (min_le_left _ _)
  refine ⟨b, hb, ε, min γ₁ γ₂, H, hε, lt_min hγ₁.1 hγ₂, ?_⟩
  intro γ M hM hγ h hh ω ω' n k l L w hn hkl hkl' hlL hL x V hagree hup p hp e f hf S hlarge u hu N hslope v hv hve
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hN : 0 ≤ N := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  rcases hN.eq_or_lt with hN0 | hNpos
  · rw [← hN0, mul_zero, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  obtain ⟨-, henergy, c, ζ, hζ, -, -, hcmp⟩ :=
    H₁ γ M hM (hγ.trans (min_le_right _ _)) hh ω ω' w hlL hL hagree hlarge.fine hup u hu
  have hNζ : N ≤ A * vecNorm ζ := hslope c ζ hζ
  have hζ0 : 0 < vecNorm ζ := pos_of_mul_pos_right (hNpos.trans_le hNζ) hA0.le
  set R := vecNorm ζ with hR
  have hkl₀ : k ≤ l := by omega
  let D := (lowCellsOf_finite hkl₀ w).toFinset
  have hD : D.card = (lowCellsOf k l w).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have hDpos : (0 : ℝ) < D.card := by rw [hD]; exact_mod_cast lowCellsOf_ncard_pos hkl₀ w
  have hmemD {y : Fin d → ℤ} : y ∈ D ↔ y ∈ lowCellsOf k l w := (lowCellsOf_finite hkl₀ w).mem_toFinset
  let g (y : Fin d → ℤ) : Vec d := volumeAverageVec (cube (latticePt k y) k) u.grad
  let B (y : Fin d → ℤ) : Mat d := cubeMatrix M.nu_pos (l + 2) x (cube (latticePt k y) k) ω'
  -- the comparison of order two
  let X (y : Fin d → ℤ) : ℝ := vecNorm (g y - matVecMul (B y) ζ) ^ 2
  have hX : ∑ y ∈ D, X y ≤ D.card * ((τ * N) ^ 2 * T.K₂) := by
    have h := (hcmp (n := k) (top := l + 2) hkl₀ le_rfl 2 two_pos).trans (mul_le_mul_right hlarge.flat _)
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    simp only [Real.rpow_two] at h
    rw [cellAvg, div_le_iff₀ (by rw [Nat.card_coe_set_eq, ← hD]; exact hDpos)] at h
    rw [Nat.card_coe_set_eq, ← hD, mul_comm] at h
    refine le_trans (le_of_eq ?_) h
    rw [← finsum_mem_eq_finite_toFinset_sum _ (lowCellsOf_finite hkl₀ w), ← finsum_set_coe_eq_finsum_mem]
  -- the energy on the windows of the small cells
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  let F (y : Vec d) : ℝ := M.nu * vecNormSq (u.grad y)
  have hF (y : Vec d) : 0 ≤ F y := mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hVsub {i : ℤ} (hi : i ≤ l + 2 + b) : cube x i ⊆ V := chainA_cube_subset x hi
  have hFint : IntegrableOn F V := (twoCD_integrable_vecNormSq_grad u).const_mul M.nu
  let E (y : Fin d → ℤ) : ℝ := volumeAverage (cube (latticePt k y) (k + 2 + b)) F
  have hE (y : Fin d → ℤ) : 0 ≤ E y := Dimension.Local.volumeAverage_energy_nonneg M.nu_pos.le _ _
  have hEsum : ∑ y ∈ D, E y ≤ D.card * (3 ^ d * (C * sigmaBar M (l + 2) * N ^ 2)) := by
    have h := sum_window_average_le (k := k) (l := l) (b := 2 + b) (by push_cast; omega) w hF
      (hFint.mono_set (hVsub (by omega)))
    rw [← hD] at h
    push_cast at h
    simp only [← add_assoc] at h
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left henergy (by positivity : (0 : ℝ) ≤ 3 ^ d * D.card)
    linarith only [this]
  have hratio : sigmaBar M (l + 2) ≤ 6 * sigmaBar M (k + 2) := by
    refine ((hdiff γ M hM).2 (hγ.trans (min_le_left _ _)) (k + 2) (l + 2) (by omega)).2.1.trans
      (mul_le_mul_of_nonneg_right ?_ (hσ _).le)
    have : (3 : ℝ) ^ (γ * (((l + 2 : ℤ) : ℝ) - ((k + 2 : ℤ) : ℝ))) ≤ (3 : ℝ) ^ (1 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      linarith only [hkl']
    rw [Real.rpow_one] at this
    linarith only [this]
  -- the net
  obtain ⟨ζ₀, hζ₀, hnet⟩ := hT.net (R⁻¹ • ζ) (vecNorm_normalize hζ0)
  -- the good small cells
  let Good (y : Fin d → ℤ) : Prop := SmallCell T M ε b h p n L k e f S y ω'
  let High (y : Fin d → ℤ) : Prop := MatrixChaos.frobNorm (B y) ≤ T.C₂ ∧ 3 * T.δ₀ ≤ |vecDot f (matVecMul (B y) ζ₀)|
  let a₁ : ℝ := (T.δ₀ * R / 4) ^ 2
  let a₂ : ℝ := 100 * (3 ^ d * (C * sigmaBar M (l + 2) * N ^ 2))
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by have := hσ (l + 2); positivity
  let G := D.filter fun y ↦ Good y ∧ High y ∧ X y ≤ a₁ ∧ E y ≤ a₂
  have hbad₁ : ((D.filter fun y ↦ a₁ < X y).card : ℝ) ≤ D.card / 100 := by
    have h := (card_filter_lt_mul_le D (g := X) (fun y _ ↦ sq_nonneg _) a₁).trans hX
    have h' : (τ * N) ^ 2 * T.K₂ ≤ a₁ / 100 := by
      have h1 : τ * N * Real.sqrt T.K₂ ≤ T.δ₀ * R / 40 := by
        have h2 := mul_le_mul_of_nonneg_left hNζ (by positivity : 0 ≤ τ * Real.sqrt T.K₂)
        have h3 := mul_le_mul_of_nonneg_right hτ₁ hζ0.le
        linarith only [h2, h3]
      have h4 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow _ (Real.sqrt T.K₂), Real.sq_sqrt hK₂.le] at h4
      refine h4.trans_eq ?_
      dsimp only [a₁]
      ring
    refine le_of_mul_le_mul_right (h.trans ?_) ha₁
    have := mul_le_mul_of_nonneg_left h' hDpos.le
    linarith only [this]
  have hbad₂ : ((D.filter fun y ↦ a₂ < E y).card : ℝ) ≤ D.card / 100 := by
    have h := (card_filter_lt_mul_le D (g := E) (fun y _ ↦ hE y) a₂).trans hEsum
    refine le_of_mul_le_mul_right (h.trans_eq ?_) ha₂
    dsimp only [a₂]
    ring
  have hbad₃ : ((D.filter fun y ↦ ¬ Good y).card : ℝ) ≤ D.card / 10 := by
    have hsm := hlarge.small
    have hs : {y | y ∈ lowCellsOf k l w ∧ ¬ SmallCell T M ε b h p n L k e f S y ω'} = ↑(D.filter fun y ↦ ¬ Good y) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, hmemD, Good]
    rw [hs, Set.ncard_coe_finset, ← hD] at hsm
    linarith only [hsm]
  have hbad₄ : ((D.filter fun y ↦ ¬ High y).card : ℝ) ≤ D.card / 20 := by
    have h := hlarge.height ζ₀ hζ₀
    have hs : {y | y ∈ lowCellsOf k l w ∧
        MatrixChaos.frobNorm (cubeMatrix M.nu_pos (l + 2) (latticePt l w) (cube (latticePt k y) k) ω') ≤ T.C₂ ∧
        3 * T.δ₀ ≤ |vecDot f (matVecMul (cubeMatrix M.nu_pos (l + 2) (latticePt l w)
          (cube (latticePt k y) k) ω') ζ₀)|} = ↑(D.filter High) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, hmemD]
      rfl
    rw [hs, Set.ncard_coe_finset, ← hD] at h
    have h' : ((D.filter High).card : ℝ) + (D.filter fun y ↦ ¬ High y).card = D.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) High
    linarith only [h, h']
  have hcard : (lowCellsOf k l w).ncard ≤ 2 * G.card := by
    have hcover : D ⊆ G ∪ ((D.filter fun y ↦ a₁ < X y) ∪ ((D.filter fun y ↦ a₂ < E y) ∪
        ((D.filter fun y ↦ ¬ Good y) ∪ D.filter fun y ↦ ¬ High y))) := fun y hy ↦ by
      simp only [G, Finset.mem_union, Finset.mem_filter, hy, true_and]
      by_cases h₁ : a₁ < X y
      · exact .inr (.inl h₁)
      by_cases h₂ : a₂ < E y
      · exact .inr (.inr (.inl h₂))
      by_cases h₃ : Good y
      · by_cases h₄ : High y
        · exact .inl ⟨h₃, h₄, not_lt.1 h₁, not_lt.1 h₂⟩
        · exact .inr (.inr (.inr (.inr h₄)))
      · exact .inr (.inr (.inr (.inl h₃)))
    have h := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (add_le_add le_rfl
      ((Finset.card_union_le _ _).trans (add_le_add le_rfl ((Finset.card_union_le _ _).trans
        (add_le_add le_rfl (Finset.card_union_le _ _)))))))
    have h' : (D.card : ℝ) ≤ G.card + ((D.filter fun y ↦ a₁ < X y).card + ((D.filter fun y ↦ a₂ < E y).card +
        ((D.filter fun y ↦ ¬ Good y).card + (D.filter fun y ↦ ¬ High y).card))) := by exact_mod_cast h
    rw [← hD]
    have : (D.card : ℝ) ≤ 2 * G.card := by linarith only [h', hbad₁, hbad₂, hbad₃, hbad₄]
    exact_mod_cast this
  -- the moment on a good small cell
  let q (i : Fin d → ℤ) : ℝ := |vecDot v (volumeAverageVec (cube (latticePt n i) n) u.grad)| ^ p
  have hcell : ∀ y ∈ G, S ≠ ⊤ ∧ ENNReal.ofReal ((T.cdir * T.δ₀ * R) ^ p) * S ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n k y) fun i ↦ q i) := by
    intro y hy
    obtain ⟨hyD, hgood, hhigh, hXy, hEy⟩ := Finset.mem_filter.1 hy
    have hyK := hmemD.1 hyD
    have hsub : cube (latticePt k y) (k + 2 + b) ⊆ cube x (l + 1) := window_subset hkl hyK
    have hsubV := hsub.trans (hVsub (by omega : l + 1 ≤ l + 2 + b))
    let u' := u.restrict (cube_isDomain (latticePt k y) (k + 2 + b)).1 hsubV
    have hup' : skewSize 1 L (cube (latticePt k y) (k + 2 + b)) (shellBand ω L 0) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (γ * L) * γ ^ (-(3 / 8) : ℝ)) := by
      simpa only [sub_self, zpow_zero, div_one, mul_one, ENNReal.ofReal_one, one_mul] using
        (regSkewSize_le_of_subset one_pos one_pos hsubV (le_refl L)).trans (mul_le_mul_right hup _)
    obtain ⟨hosc, -, c', η, -, -, hmean, hcmp'⟩ :=
      H₁ γ M hM (hγ.trans (min_le_right _ _)) hh ω ω' y (by omega) hL (hagree.mono hsubV) hgood.fine hup' u'
        (isDivFormWeakSolutionOn_restrict (cube_isDomain (latticePt k y) (k + 2 + b)).1 hsubV hu)
    set N' := cubeOscillation (cube (latticePt k y) (k + 2 + b)) (k + 2 + b) u'.toFun with hN'
    have hN'0 : 0 ≤ N' := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
    have hN'K : N' ≤ K * N := by
      refine le_of_sq_le_sq (?_ : N' ^ 2 ≤ (K * N) ^ 2) (by positivity)
      rw [mul_pow, hKsq]
      have h₁ : sigmaBar M (k + 2) * N' ^ 2 ≤ C * a₂ := hosc.trans (mul_le_mul_of_nonneg_left hEy hC0.le)
      have h₂ := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ C * (100 * (3 ^ d * (C * N ^ 2))))
      refine le_of_mul_le_mul_left ?_ (hσ (k + 2))
      dsimp only [a₂] at h₁
      linarith only [h₁, h₂]
    have hτN : τ * N' ≤ T.δ₀ * R / 4 := by
      have h₁ := mul_le_mul_of_nonneg_left (hN'K.trans (mul_le_mul_of_nonneg_left hNζ hK.le)) hτ.le
      have h₂ := mul_le_mul_of_nonneg_right hτ₂ hζ0.le
      linarith only [h₁, h₂]
    have hτK : τ * N' * T.K₃ ≤ T.cdir * T.δ₀ * R / 2 := by
      have h₁ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hN'K.trans (mul_le_mul_of_nonneg_left hNζ hK.le)) hτ.le) hK₃.le
      have h₂ := mul_le_mul_of_nonneg_right hτ₃ hζ0.le
      linarith only [h₁, h₂]
    -- the mean gradient of the small cell
    have hXy' : vecNorm (g y - matVecMul (B y) ζ) ≤ T.δ₀ * R / 4 := le_of_sq_le_sq hXy (by positivity)
    have hBζ : vecNorm (matVecMul (B y) ζ) ≤ T.C₂ * R :=
      (vecNorm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hhigh.1 hζ0.le)
    have hfB : 2 * T.δ₀ * R ≤ |vecDot f (matVecMul (B y) ζ)| := by
      have h₁ := abs_vecDot_sub_le hf (matVecMul (B y) ζ₀) (matVecMul (B y) (R⁻¹ • ζ))
      have h₂ : matVecMul (B y) ζ₀ - matVecMul (B y) (R⁻¹ • ζ) = matVecMul (B y) (ζ₀ - R⁻¹ • ζ) :=
        (Matrix.mulVec_sub _ _ _).symm
      have h₃ := vecNorm_matVecMul_le (B y) (ζ₀ - R⁻¹ • ζ)
      rw [vecNorm_sub_comm ζ₀] at h₃
      have h₄ := mul_le_mul_of_nonneg_right hhigh.1 (vecNorm_nonneg (R⁻¹ • ζ - ζ₀))
      rw [h₂, matVecMul_smul, vecDot_smul_right, abs_mul, abs_of_pos (inv_pos.2 hζ0)] at h₁
      have h₅ : 2 * T.δ₀ ≤ R⁻¹ * |vecDot f (matVecMul (B y) ζ)| := by linarith only [h₁, h₃, h₄, hnet, hhigh.2]
      rwa [← div_eq_inv_mul, le_div_iff₀ hζ0] at h₅
    have hη₁ := abs_vecDot_sub_le hf (matVecMul (B y) ζ) (g y)
    have hη₂ := abs_vecDot_sub_le hf (g y) η
    rw [vecNorm_sub_comm] at hη₁
    have hmean' : vecNorm (g y - η) ≤ T.δ₀ * R / 4 := hmean.trans hτN
    have hsize : vecNorm η ≤ (T.C₂ + 2) * R := by
      have h₁ := rootVecNorm_sub_le η (g y) 0
      have h₂ := rootVecNorm_sub_le (g y) (matVecMul (B y) ζ) 0
      simp only [sub_zero] at h₁ h₂
      rw [vecNorm_sub_comm η] at h₁
      have h₃ := mul_le_mul_of_nonneg_right hT.δ₀_le hζ0.le
      linarith only [h₁, h₂, h₃, hBζ, hXy', hmean', hζ0]
    exact smallCell_moment hT hgood hn hp hf _ (mul_nonneg hτ.le hN'0) hζ0
      (hcmp' (n := n) (top := k + 2) hn le_rfl p hp0) (by linarith only [hfB, hη₁, hη₂, hXy', hmean']) hsize hτK hv hve
  have hhalf := qilowC_retained_moment_of_slope_moment hn hkl₀ w G (fun y hy ↦ hmemD.1 (Finset.mem_filter.1 hy).1)
    (fun _ ↦ 1) q (fun _ ↦ zero_le_one) (fun _ ↦ by positivity) (p := 1) (a := (T.cdir * T.δ₀ * R) ^ p) (Y := 1 / 2)
    (by positivity) S (by
      rw [le_div_iff₀ (Nat.cast_pos.2 (lowCellsOf_ncard_pos hkl₀ w))]
      have h : ((lowCellsOf k l w).ncard : ℝ) ≤ 2 * G.card := by exact_mod_cast hcard
      simp only [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith only [h]) fun y hy ↦ by simpa only [Real.one_rpow, mul_one] using (hcell y hy).2
  refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) hhalf
  rw [mul_one_div]
  have h₁ : T.cdir * T.δ₀ / (2 * A) * N ≤ T.cdir * T.δ₀ * R / 2 := by
    have := mul_le_mul_of_nonneg_left hNζ (by positivity : 0 ≤ T.cdir * T.δ₀ / (2 * A))
    refine this.trans_eq ?_
    field_simp
  refine (Real.rpow_le_rpow (by positivity) h₁ hp0.le).trans ?_
  rw [Real.div_rpow (by positivity) two_pos.le]
  refine div_le_div_of_nonneg_left (by positivity) two_pos ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_two : (1 : ℝ) ≤ 2) hp

end ScalarMultifractal.Viscous
