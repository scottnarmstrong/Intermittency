module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Radial
public import QuenchedIntermittency.Frozen.Defs.Separation_qidirB_strain
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Separation.DirMain.Energy
import QuenchedIntermittency.Separation.DirMain.Projection
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The direction of the added bumps

Step B2 of `sections/13-bshells.tex`, in the form which the shifted-shell induction of Section 10
takes. One bump of the potential in each coordinate plane `(0, p)`, `p ≠ 0`, at the points of Step
B0, gives the strain `λ diag(1, -1/(d-1), …, -1/(d-1))` at the origin. For `d = 2` this is the
single bump and the matrix `λ diag(1, -1)` of the paper.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.Separation
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The potential `∑_p φ(· - z_p) E_p` of finitely many bumps. -/
@[expose] noncomputable def bumpPotential {ι : Type*} [Fintype ι] (φ : Vec d → ℝ) (z : ι → Vec d)
    (E : ι → Mat d) (x : Vec d) : Mat d :=
  fun a b ↦ ∑ p, φ (x - z p) * E p a b

theorem contDiff_bumpPotential {ι : Type*} [Fintype ι] {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (z : ι → Vec d) (E : ι → Mat d) (a b : Fin d) :
    ContDiff ℝ ∞ fun x ↦ bumpPotential φ z E x a b :=
  ContDiff.sum fun _ _ ↦ (hφ.comp (contDiff_id.sub contDiff_const)).mul contDiff_const

theorem bumpPotential_skew {ι : Type*} [Fintype ι] (φ : Vec d → ℝ) (z : ι → Vec d)
    {E : ι → Mat d} (hE : ∀ p a b, E p a b = -E p b a) (x : Vec d) (a b : Fin d) :
    bumpPotential φ z E x a b = -bumpPotential φ z E x b a := by
  simp only [bumpPotential, hE _ a b, mul_neg, Finset.sum_neg_distrib]

private theorem coordDeriv_comp_sub (f : Vec d → ℝ) (z : Vec d) (a : Fin d) :
    (coordDeriv a fun y ↦ f (y - z)) = fun y ↦ coordDeriv a f (y - z) := by
  funext x
  simp only [coordDeriv, fderiv_comp_sub]

private theorem coordDeriv_coordDeriv_bumpPotential {ι : Type*} [Fintype ι] {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z : ι → Vec d) (E : ι → Mat d) (a b c e : Fin d) (x : Vec d) :
    coordDeriv c (coordDeriv e fun y ↦ bumpPotential φ z E y a b) x =
      ∑ p, coordDeriv c (coordDeriv e φ) (x - z p) * E p a b := by
  have h (p : ι) : ContDiff ℝ ∞ fun y ↦ φ (y - z p) := hφ.comp (contDiff_id.sub contDiff_const)
  have h1 : (coordDeriv e fun y ↦ bumpPotential φ z E y a b) =
      fun y ↦ ∑ p, coordDeriv e φ (y - z p) * E p a b := by
    funext y
    unfold bumpPotential
    rw [coordDeriv_sum _ fun p _ ↦ (h p).mul contDiff_const]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coordDeriv_mul_const (h p), coordDeriv_comp_sub]
  have h2 (p : ι) : ContDiff ℝ ∞ fun y ↦ coordDeriv e φ (y - z p) :=
    (contDiff_coordDeriv hφ e).comp (contDiff_id.sub contDiff_const)
  rw [h1, coordDeriv_sum _ fun p _ ↦ (h2 p).mul contDiff_const]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coordDeriv_mul_const (h2 p), coordDeriv_comp_sub]

/-- The generator `s (e₀ ⊗ e_p - e_p ⊗ e₀)` of the coordinate plane `(0, p)`; zero for `p = 0`. -/
@[expose] noncomputable def planeSkew [NeZero d] (s : ℝ) (p : Fin d) : Mat d :=
  fun a b ↦ s * ((if a = 0 then 1 else 0) * (if b = p then 1 else 0) -
    (if a = p then 1 else 0) * (if b = 0 then 1 else 0))

@[simp] theorem planeSkew_zero [NeZero d] (s : ℝ) : planeSkew s (0 : Fin d) = 0 := by
  funext a b
  simp [planeSkew]

theorem planeSkew_skew [NeZero d] (s : ℝ) (p a b : Fin d) :
    planeSkew s p a b = -planeSkew s p b a := by
  unfold planeSkew
  ring

private theorem planeSkew_pairing [NeZero d] (s : ℝ) (p : Fin d) (X ξ : Vec d) :
    ∑ a, ∑ b, X a * planeSkew s p a b * -ξ b = s * (X p * ξ 0 - X 0 * ξ p) := by
  have h (a : Fin d) : ∑ b, X a * planeSkew s p a b * -ξ b =
      s * ((if a = p then X a * ξ 0 else 0) - if a = 0 then X a * ξ p else 0) := by
    have hb (b : Fin d) : X a * planeSkew s p a b * -ξ b =
        (if b = 0 then s * (if a = p then X a * ξ b else 0) else 0) -
          if b = p then s * (if a = 0 then X a * ξ b else 0) else 0 := by
      unfold planeSkew
      split_ifs <;> ring
    simp only [hb, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The strain at the origin of one bump in each plane `(0, p)`. -/
private theorem gradient_at_zero [NeZero d] (hd : 2 ≤ d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {z : Fin d → Vec d} {h : ℝ}
    (hH : ∀ p : Fin d, p ≠ 0 → ∀ c : Fin d,
      coordDeriv c (coordDeriv 0 φ) (-z p) = (if c = p then h else 0) ∧
      coordDeriv c (coordDeriv p φ) (-z p) = if c = 0 then h else 0)
    (s : ℝ) (ξ : Vec d) (c : Fin d) :
    coordDeriv c (potentialSolution (bumpPotential φ z (planeSkew s)) ξ) 0 =
      ((d : ℝ) - 1) * (s * h) * (if c = 0 then 1 else -(1 / ((d : ℝ) - 1))) * ξ c := by
  have hd' : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [this]
  rw [coordDeriv_potentialSolution (contDiff_bumpPotential hφ z _)]
  simp only [coordDeriv_coordDeriv_bumpPotential hφ, zero_sub, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hterm (p : Fin d) :
      ∑ a, ∑ b, coordDeriv c (coordDeriv a φ) (-z p) * planeSkew s p a b * -ξ b =
        s * h * ((if c = 0 then ξ 0 else 0) - if c = p then ξ p else 0) -
          if p = 0 then s * h * ((if c = 0 then ξ 0 else 0) - if c = 0 then ξ 0 else 0) else 0 := by
    rw [planeSkew_pairing s p (fun a ↦ coordDeriv c (coordDeriv a φ) (-z p))]
    by_cases hp : p = 0
    · subst hp
      rw [ite_eq_left rfl]
      ring
    · obtain ⟨h1, h2⟩ := hH p hp c
      rw [h1, h2, ite_eq_right hp]
      split_ifs <;> ring
  simp only [hterm, sub_self, mul_zero, ite_self, sub_zero]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true]
  by_cases hc : c = 0
  · subst hc
    simp only [ite_true]
    ring
  · simp only [hc, ite_false]
    field_simp
    ring

private theorem planeSkew_size [NeZero d] (s : ℝ) (p : Fin d) :
    √(∑ a, ∑ b, planeSkew s p a b ^ 2) ≤ 2 * |s| := by
  have h (a b : Fin d) : planeSkew s p a b ^ 2 ≤
      2 * s ^ 2 * (if a = 0 then (if b = p then 1 else 0) else 0) +
        2 * s ^ 2 * (if a = p then (if b = 0 then 1 else 0) else 0) := by
    have hs := sq_nonneg s
    unfold planeSkew
    split_ifs <;> nlinarith only [hs]
  have hsum : ∑ a, ∑ b, planeSkew s p a b ^ 2 ≤ (2 * |s|) ^ 2 := by
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h a b).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd (q r : Fin d) : ∑ a : Fin d, ∑ b : Fin d,
        (if a = q then (if b = r then (1 : ℝ) else 0) else 0) = 1 := by
      rw [Finset.sum_eq_single q (fun a _ ha ↦ by simp [ha]) (by simp)]
      simp
    rw [hd, hd, mul_pow, sq_abs]
    ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsum⟩

/-- The potential of the bumps is supported in the ball of radius `2/5`. -/
private theorem bumpPotential_tsupport [NeZero d] {φ : Vec d → ℝ}
    (hsupp : ∀ x, 1 / 5 ≤ vecNorm x → φ x = 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 5)
    (s : ℝ) (a b : Fin d) :
    tsupport (fun x ↦ bumpPotential φ (strainPoint r) (planeSkew s) x a b) ⊆
      Metric.closedBall (0 : Vec d) (2 / 5) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hball
  refine hx (Finset.sum_eq_zero fun p _ ↦ ?_)
  by_cases hp : p = 0
  · rw [hp, planeSkew_zero]
    exact mul_zero _
  rw [hsupp _ ?_, zero_mul]
  rw [mem_closedBall_zero_iff, not_le] at hball
  have h1 := norm_strainPoint_le hr hp
  have h2 := norm_sub_norm_le x (strainPoint r p)
  have h3 : ‖x - strainPoint r p‖ ≤ vecNorm (x - strainPoint r p) :=
    ShellField.norm_vec_le_vecNorm _
  linarith only [hball, h1, h2, h3, hr']

/-- A common Lipschitz bound for the gradients of the solutions `w[ξ]`. -/
private theorem gradient_lipschitz {Φ : Vec d → Mat d}
    (hΦ : ∀ a b, ContDiff ℝ ∞ fun x ↦ Φ x a b)
    (hc : ∀ a b, HasCompactSupport fun x ↦ Φ x a b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ξ : Vec d) (c : Fin d) (x : Vec d),
      |coordDeriv c (potentialSolution Φ ξ) x - coordDeriv c (potentialSolution Φ ξ) 0| ≤
        A * ‖x‖ * vecNorm ξ := by
  have hL (c a b : Fin d) : ∃ K, LipschitzWith K (coordDeriv c (coordDeriv a fun y ↦ Φ y a b)) :=
    (contDiff_coordDeriv (contDiff_coordDeriv (hΦ a b) a) c).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv (hc a b) a) c) (by simp)
  choose K hK using hL
  refine ⟨∑ c, ∑ a, ∑ b, (K c a b : ℝ), by positivity, fun ξ c x ↦ ?_⟩
  rw [coordDeriv_potentialSolution hΦ, coordDeriv_potentialSolution hΦ, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  have hterm (a b : Fin d) : |(coordDeriv c (coordDeriv a fun y ↦ Φ y a b) x -
      coordDeriv c (coordDeriv a fun y ↦ Φ y a b) 0) * -ξ b| ≤ K c a b * (‖x‖ * vecNorm ξ) := by
    rw [abs_mul, abs_neg, ← mul_assoc]
    have h := (hK c a b).dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at h
    exact mul_le_mul h (compare_abs_le_vecNorm ξ b) (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∑ a, ∑ b, (K c a b : ℝ) * (‖x‖ * vecNorm ξ) :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ ↦
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ ↦ hterm a b))
    _ = (∑ a, ∑ b, (K c a b : ℝ)) * (‖x‖ * vecNorm ξ) := by simp only [Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (vecNorm_nonneg _))
      exact Finset.single_le_sum (f := fun c ↦ ∑ a, ∑ b, (K c a b : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ c)

/-- Steps B0 and B2. For a radial profile `φ` supported in the ball of radius `1/5` there are
points `z_p` and planes `E_p`, `p ≠ 0`, such that the shell field `f = Δ ∑_p φ(· - z_p) E_p`
satisfies the hypotheses of the shifted-shell induction of Proposition 10.3 for every `r₀ ≥ 0`
with the strain `λ diag(1, -1/(d-1), …)`, `λ > 0`, and with constants which depend on `φ` only.
The points lie in the closed positive orthant, and the sizes of the `E_p` sum to at most
one half. -/
theorem exists_bump_direction (d : ℕ) [NeZero d] (hd : 2 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ x, 1 / 5 ≤ vecNorm x → φ x = 0) (hne : ∃ x, φ x ≠ 0)
    (hrad : ∀ x y, vecNorm x = vecNorm y → φ x = φ y) :
    ∃ (z : Fin d → Vec d) (E : Fin d → Mat d) (cG Cf : ℝ) (f : ShellField d),
      0 < cG ∧ 0 < Cf ∧ E 0 = 0 ∧ (∀ p a b, E p a b = -E p b a) ∧
      ∑ p, √(∑ a, ∑ b, E p a b ^ 2) ≤ 1 / 2 ∧
      (∀ p, p ≠ 0 → ‖z p‖ ≤ 1 / 5 ∧ ∀ a, 0 ≤ z p a) ∧
      (∀ x, f x = entryLaplacian (bumpPotential φ z E) x) ∧
      (∀ x, x ∉ cube (0 : Vec d) 0 → f x = 0) ∧
      (∀ r₀ : ℤ, 0 ≤ r₀ → tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2)) ∧
      (∀ x, shellWeight 0 f x ≤ Cf) ∧
      ∀ (r₀ L J : ℤ) (_hr₀ : 0 ≤ r₀) (_hL : r₀ + 3 ≤ L) (_hJ : 2 ≤ J), ∀ ξ : Vec d,
        ∃ w : H10Function (cube (0 : Vec d) L),
        IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
          w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
        cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
          Cf * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
        let V := cube (0 : Vec d) (-J)
        let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
          (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
        vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
          (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
          affineExcessScaled (-J) V u.toFun ≤
          Cf * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
            vecNorm ξ := by
  obtain ⟨r, h, hr, hr', hh, hH⟩ := exists_strainPoint (by norm_num) hφ hsupp hne hrad
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let s : ℝ := h / (4 * d * |h|)
  have hh' : 0 < |h| := abs_pos.2 hh
  have hs : |s| = 1 / (4 * d) := by
    rw [abs_div, abs_mul, abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * d)]
    field_simp
  have hsh : 0 < s * h := by
    have : s * h = |h| / (4 * d) := by
      dsimp only [s]
      rw [div_mul_eq_mul_div, ← sq, ← sq_abs]
      field_simp
    rw [this]
    positivity
  let lam : ℝ := ((d : ℝ) - 1) * (s * h)
  have hlam : 0 < lam := mul_pos (by linarith only [hd']) hsh
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let cG : ℝ := lam ^ 2 * (d + 2) / Real.log 3
  have hcG : 0 < cG := by positivity
  have hlamG : qidirB_lambdaG d cG = lam := by
    have : cG * Real.log 3 / ((d : ℝ) + 2) = lam ^ 2 := by
      dsimp only [cG]
      field_simp
    rw [qidirB_lambdaG, this, Real.sqrt_sq hlam.le]
  let z : Fin d → Vec d := strainPoint r
  let E : Fin d → Mat d := planeSkew s
  let Φ := bumpPotential φ z E
  have hΦ (a b : Fin d) : ContDiff ℝ ∞ fun x ↦ Φ x a b := contDiff_bumpPotential hφ z E a b
  have hΦs := bumpPotential_skew φ z (planeSkew_skew (d := d) s)
  let S : Set (Vec d) := Metric.closedBall 0 (2 / 5)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hΦS (a b : Fin d) : tsupport (fun x ↦ Φ x a b) ⊆ S :=
    bumpPotential_tsupport hsupp hr.le hr' s a b
  let f : ShellField d := shellOfEntries (entryLaplacian Φ)
    (fun a b ↦ (contDiff_entryLaplacian hΦ a b).of_le (by simp)) (entryLaplacian_skew hΦs)
  have hfS (x : Vec d) (hx : x ∉ S) : f x = 0 := by
    funext a b
    change ∑ c, coordDeriv c (coordDeriv c fun y ↦ Φ y a b) x = 0
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    refine image_eq_zero_of_notMem_tsupport (f := coordDeriv c (coordDeriv c fun y ↦ Φ y a b))
      fun hx' ↦ hx ?_
    exact hΦS a b (tsupport_coordDeriv_subset _ c (tsupport_coordDeriv_subset _ c hx'))
  have hcube {k : ℤ} (hk : 0 ≤ k) : S ⊆ cube (0 : Vec d) k := by
    intro x hx
    rw [mem_cube_iff_norm_sub_lt, sub_zero]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_zpow₀ (by norm_num) hk
    have h2 := mem_closedBall_zero_iff.1 hx
    linarith only [h1, h2]
  have hfts : tsupport (fun x ↦ f x) ⊆ S :=
    closure_minimal (fun x hx ↦ by by_contra h; exact hx (hfS x h)) hS.isClosed
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (rootContinuous_shellWeight 0 f).continuousOn
  let W : ℝ := matrixOperatorNorm (0 : Mat d) +
    (3 : ℝ) ^ (0 : ℤ) * ShellField.matrixDerivativeNorm (d := d) 0 +
    (3 : ℝ) ^ (2 * (0 : ℤ)) * ShellField.matrixSecondDerivativeNorm (d := d) 0
  let M : ℝ := max B (max W 1)
  have hfB (x : Vec d) : shellWeight 0 f x ≤ M := by
    by_cases hx : x ∈ S
    · exact ((le_abs_self _).trans (hB x hx)).trans (le_max_left ..)
    have hnear : ∀ᶠ y in nhds x, y ∉ S := hS.isClosed.isOpen_compl.mem_nhds hx
    have h1 (y : Vec d) (hy : y ∉ S) : ShellField.deriv f y = 0 := by
      have h0 : (fun y ↦ f y) =ᶠ[nhds y] fun _ ↦ (0 : Mat d) :=
        Filter.mem_of_superset (hS.isClosed.isOpen_compl.mem_nhds hy) hfS
      exact (ShellField.hasFDerivAt f y).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h0)
    have h2 : ShellField.secondDeriv f x = 0 :=
      (ShellField.deriv_hasFDerivAt f x).unique
        ((hasFDerivAt_const _ _).congr_of_eventuallyEq (hnear.mono h1))
    refine Eq.trans_le ?_ ((le_max_left W 1).trans (le_max_right B _))
    rw [shellWeight, hfS x hx, h1 x hx, h2]
  have hB1 : 0 < M := lt_max_of_lt_right (lt_max_of_lt_right one_pos)
  have hf0 (x : Vec d) (hx : x ∉ cube (0 : Vec d) 0) : f x = 0 :=
    hfS x fun h ↦ hx (hcube le_rfl h)
  obtain ⟨A, hA, hgrad⟩ := gradient_lipschitz hΦ fun a b ↦
    hS.of_isClosed_subset (isClosed_tsupport _) (hΦS a b)
  obtain ⟨D, hD, hfit⟩ := qidirC_projection d
  let K := schauderDirichletPoincareConst d * d * M
  let C := max (M) (max K (D * A))
  have hBC : M ≤ C := le_max_left ..
  have hKC : K ≤ C := (le_max_left K _).trans (le_max_right ..)
  have hDC : D * A ≤ C := (le_max_right K _).trans (le_max_right ..)
  have hC : 0 < C := hB1.trans_le hBC
  refine ⟨z, E, cG, C, f, hcG, hC, planeSkew_zero s, planeSkew_skew s, ?_,
    fun p hp ↦ ⟨(norm_strainPoint_le hr.le hp).trans hr', fun a ↦ ?_⟩, fun x ↦ rfl, hf0,
    fun r₀ h₀ ↦ hfts.trans (hcube (by omega)), fun x ↦ (hfB x).trans hBC,
    fun r₀ L J h₀ hL hJ ξ ↦ ?_⟩
  · calc
      _ ≤ ∑ _p : Fin d, 2 * |s| := Finset.sum_le_sum fun p _ ↦ planeSkew_size s p
      _ = 1 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
        field_simp
        norm_num
  · refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;>
      exact (Pi.single_nonneg.2 zero_le_one : (0 : Vec d) ≤ _) a
  have hU := (cube_isDomain (0 : Vec d) L).1
  have hw := isDivFormWeakSolutionOn_potentialSolution hΦ hS hΦS hU (hcube (by omega : 0 ≤ L)) ξ
  refine ⟨_, hw, ?_, ?_⟩
  · have hen := qidirC_energy (by omega : (0 : ℤ) ≤ L) hB1.le f hfB hf0 ξ _ hw
    have hK : 0 ≤ K := by
      have := schauderDirichletPoincareConst_nonneg d
      dsimp only [K]
      positivity
    have hweight : (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - ((0 : ℤ) : ℝ)) / 2)) ≤
        (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h0 : (0 : ℝ) ≤ r₀ := by exact_mod_cast h₀
      have := mul_nonneg (show (0 : ℝ) ≤ d by positivity) (by linarith only [h0] : 0 ≤ (r₀ : ℝ) + 2)
      push_cast
      linarith only [this]
    exact hen.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hKC hweight (by positivity) hC.le) (vecNorm_nonneg _))
  intro V u
  let t := (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2))
  let q := (3 : ℝ) ^ (-J)
  have ht : 0 ≤ t := by positivity
  have hq : 0 < q := by positivity
  have hstrain (c : Fin d) : matVecMul (qidirB_strain d cG) ξ c =
      coordDeriv c (potentialSolution Φ ξ) 0 := by
    rw [gradient_at_zero hd hφ hH s ξ c]
    exact (Matrix.mulVec_diagonal _ _ _).trans (by rw [hlamG])
  have hu : ∀ᵐ x ∂volume.restrict V, ∀ k,
      |u.grad x k - matVecMul (qidirB_strain d cG) ξ k| ≤ A * q * vecNorm ξ := by
    filter_upwards [ae_restrict_mem (cube_isDomain (0 : Vec d) (-J)).1.measurableSet] with x hx k
    rw [hstrain]
    refine (hgrad ξ k x).trans ?_
    have hx' := mem_cube_iff_norm_sub_lt.1 hx
    rw [sub_zero] at hx'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hx', hq]) hA) (vecNorm_nonneg _)
  refine (hfit (0 : Vec d) (-J) u _
    (mul_nonneg (mul_nonneg hA hq.le) (vecNorm_nonneg ξ)) hu).trans ?_
  have hJ' : (0 : ℝ) ≤ J := by exact_mod_cast (by omega : 0 ≤ J)
  have hsum : q ≤ t + (1 + (J : ℝ)) * q := by
    linarith only [ht, mul_nonneg hJ' hq.le]
  calc
    _ = D * A * q * vecNorm ξ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hDC hsum hq.le hC.le) (vecNorm_nonneg _)

end QuenchedIntermittency.ShellGrowth
