module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShell
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Shell.Tail

/-! # The clipped shells are bounded Laplacian shells

For every noise field `H` the shell `clipShell A amp H` is the Laplacian of the smooth potential
`clipPotential A amp H`, and both are bounded with their derivatives by `C(d) A (1 + amp)`: the
derivatives fall on the kernels and the clipped field is bounded by `1 + amp`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

private theorem clm_eq_sum (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = ∑ c, v c * L (Pi.single c 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [show Pi.single c (v c) = v c • (Pi.single c 1 : Vec d) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private theorem basisVec_eq_single (c : Fin d) : basisVec c = (Pi.single c 1 : Vec d) := by
  funext i
  simp [basisVec_apply, Pi.single_apply, eq_comm]

/-- The stored first derivative of a shell, in terms of the partial derivatives of its entries. -/
theorem shell_deriv_entry (j : ShellField d) (x v : Vec d) (a b : Fin d) :
    ShellField.deriv j x v a b = ∑ c, v c * coordDerivs [c] (fun y ↦ j y a b) x := by
  have h := Algsuperdiff.Section3.Provider.BadEvents.hasFDerivAt_entry j a b x
  refine (clm_eq_sum ((Algsuperdiff.Section3.Provider.BadEvents.entryCLM a b).comp
    (ShellField.deriv j x)) v).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [← h.fderiv]
  rfl

/-- The stored second derivative of a shell, in terms of the partial derivatives of its entries. -/
theorem shell_secondDeriv_entry (j : ShellField d) (x v w : Vec d) (a b : Fin d) :
    ShellField.secondDeriv j x v w a b =
      ∑ c, ∑ e, v c * (w e * coordDerivs [c, e] (fun y ↦ j y a b) x) := by
  have h1 (e : Fin d) : (fun y ↦ ShellField.deriv j y (basisVec e) a b) =
      coordDeriv e fun y ↦ j y a b := by
    funext y
    rw [coordDeriv, (Algsuperdiff.Section3.Provider.BadEvents.hasFDerivAt_entry j a b y).fderiv,
      ← basisVec_eq_single]
    rfl
  have h2 (e : Fin d) := Algsuperdiff.Section3.Provider.BadEvents.hasFDerivAt_deriv_entry j e a b x
  have h3 (c e : Fin d) : ShellField.secondDeriv j x (Pi.single c 1) (basisVec e) a b =
      coordDerivs [c, e] (fun y ↦ j y a b) x := by
    change _ = fderiv ℝ (coordDeriv e fun y ↦ j y a b) x (Pi.single c 1)
    rw [← h1, (h2 e).fderiv]
    rfl
  let E : Mat d →L[ℝ] ℝ := Algsuperdiff.Section3.Provider.BadEvents.entryCLM a b
  have hw : ShellField.secondDeriv j x v w a b =
      ∑ e, w e * ShellField.secondDeriv j x v (basisVec e) a b := by
    simp only [basisVec_eq_single]
    exact clm_eq_sum (E.comp (ShellField.secondDeriv j x v)) w
  have hv (e : Fin d) : ShellField.secondDeriv j x v (basisVec e) a b =
      ∑ c, v c * coordDerivs [c, e] (fun y ↦ j y a b) x := by
    simp only [← h3]
    exact clm_eq_sum ((E.comp (Algsuperdiff.Section3.Provider.BadEvents.evalCLM (basisVec e))).comp
      (ShellField.secondDeriv j x)) v
  rw [hw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private theorem operatorNorm_le {B : Mat d} {K : ℝ} (h : ∀ a b, |B a b| ≤ K) :
    matrixOperatorNorm B ≤ (d : ℝ) ^ 2 * K := by
  refine (matrixOperatorNorm_le_matrixFrobeniusNorm B).trans
    ((matrixFrobeniusNorm_le_sum_abs_entries B).trans
      ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_card_nsmul _ _ K fun b _ ↦ h a b).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The three pointwise norms of a shell are bounded by the partial derivatives of its entries. -/
theorem shell_norms_le {j : ShellField d} {x : Vec d} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ l : List (Fin d), l.length < 3 → ∀ a b, |coordDerivs l (fun y ↦ j y a b) x| ≤ K) :
    matrixOperatorNorm (j x) ≤ (1 + d : ℝ) ^ 4 * K ∧
      ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ (1 + d : ℝ) ^ 4 * K ∧
        ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) ≤
          (1 + d : ℝ) ^ 4 * K := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hv {v : Vec d} (hv : vecNorm v ≤ 1) (c : Fin d) : |v c| ≤ 1 :=
    (norm_le_pi_norm v c).trans ((ShellField.norm_vec_le_vecNorm v).trans hv)
  have hsum {f : Fin d → ℝ} {C : ℝ} (hf : ∀ c, |f c| ≤ C) : |∑ c, f c| ≤ d * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ C fun c _ ↦ hf c).trans_eq ?_)
    simp
  have hmul {r s C : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ C) : |r * s| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg s) hr).trans hs
  have h0 : 0 ≤ (1 + d : ℝ) ^ 4 * K := by positivity
  have hle {n : ℕ} (hn : n ≤ 4) : (d : ℝ) ^ n * K ≤ (1 + d : ℝ) ^ 4 * K := by
    refine mul_le_mul_of_nonneg_right ?_ hK
    exact (pow_le_pow_left₀ hd (by linarith only) n).trans
      (pow_le_pow_right₀ (by linarith only [hd]) hn)
  refine ⟨(operatorNorm_le (h [] (by simp))).trans (hle (by norm_num)), ?_, ?_⟩
  · refine (Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_le_iff _ _).2
      ⟨h0, fun v hv' ↦ ?_⟩
    refine (operatorNorm_le (K := d * K) fun a b ↦ ?_).trans
      (le_of_eq_of_le (by ring) (hle (n := 3) (by norm_num)))
    rw [shell_deriv_entry]
    exact hsum fun c ↦ hmul (hv hv' c) (h _ (by simp) a b)
  · refine (ShellField.matrixSecondDerivativeNorm_le_iff _ _).2 ⟨h0, fun v hv' ↦
      (Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_le_iff _ _).2
        ⟨h0, fun w hw ↦ ?_⟩⟩
    refine (operatorNorm_le (K := d * (d * K)) fun a b ↦ ?_).trans
      (le_of_eq_of_le (by ring) (hle (n := 4) le_rfl))
    rw [shell_secondDeriv_entry]
    exact hsum fun c ↦ hsum fun e ↦ hmul (hv hv' c) (hmul (hv hw e) (h _ (by simp) a b))

/-- The constant of the bounds on the shells. It depends only on the dimension. -/
@[expose] noncomputable def shellConst (d : ℕ) : ℝ :=
  1 + 8 * (1 + d : ℝ) ^ 5 *
    (kernelMass (bumpKernel : Vec d → ℝ) + kernelMass (lapKernel : Vec d → ℝ))

theorem one_le_shellConst (d : ℕ) : 1 ≤ shellConst d := by
  have h1 := kernelMass_nonneg (bumpKernel : Vec d → ℝ)
  have h2 := kernelMass_nonneg (lapKernel : Vec d → ℝ)
  exact le_add_of_nonneg_right (by positivity)

private theorem coordDerivs_const_mul {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (A : ℝ) :
    ∀ l : List (Fin d), coordDerivs l (fun y ↦ A * f y) = fun y ↦ A * coordDerivs l f y
  | [] => rfl
  | c :: l => by
    funext x
    rw [coordDerivs, List.foldr_cons, ← coordDerivs, coordDerivs_const_mul hf A l]
    simp only [mul_comm A]
    exact coordDeriv_mul_const (contDiff_coordDerivs hf l) A c x

private theorem abs_coordDerivs_kernel_le {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {A : ℝ} (hA : 0 ≤ A) (amp : ℝ) (H : NoiseField d) {K : ℝ}
    (hK0 : 0 ≤ K) {x : Vec d} (a b : Fin d)
    (hK : ∀ t ∈ tsupport ψ, |clipEntry amp H a b (x - t)| ≤ K) (l : List (Fin d))
    (hl : l.length < 4) :
    |coordDerivs l (fun y ↦ A * mollify ψ (clipEntry amp H a b) y) x| ≤ kernelMass ψ * (A * K) := by
  rw [coordDerivs_const_mul (contDiff_mollify hψ hc (continuous_clipEntry amp H a b)), abs_mul,
    abs_of_nonneg hA, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_coordDerivs_mollify_le hψ hc (continuous_clipEntry amp H a b)
    hK0 hK l hl) hA

/-- The size of the shell at a point, in terms of a bound for the clipped noise at distance at most
`1/10` from the point. -/
theorem clipShell_norms_le {A : ℝ} (hA : 0 ≤ A) (amp : ℝ) (H : NoiseField d) {K : ℝ} (hK0 : 0 ≤ K)
    {x : Vec d} (hK : ∀ y, vecNorm (x - y) ≤ 1 / 10 → ∀ a b, |clipEntry amp H a b y| ≤ K) :
    let j := clipShell A amp H
    let C := (1 + d : ℝ) ^ 4 * (kernelMass (lapKernel : Vec d → ℝ) * (A * K))
    matrixOperatorNorm (j x) ≤ C ∧ ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ C ∧
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) ≤ C := by
  refine shell_norms_le (mul_nonneg (kernelMass_nonneg _) (mul_nonneg hA hK0)) fun l hl a b ↦ ?_
  exact abs_coordDerivs_kernel_le contDiff_lapKernel hasCompactSupport_lapKernel hA amp H hK0 a b
    (fun t ht ↦ hK (x - t) (by simpa using tsupport_lapKernel_subset ht) a b) l (hl.trans (by simp))

/-! ## The potential -/

private theorem iteratedFDeriv_single {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (k : ℕ) (ι : Fin k → Fin d) (x : Vec d),
      iteratedFDeriv ℝ k f x (fun l ↦ (Pi.single (ι l) 1 : Vec d)) =
        coordDerivs (List.ofFn ι) f x
  | 0, ι, x => by simp [coordDerivs]
  | k + 1, ι, x => by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)) x
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    change _ = fderiv ℝ (coordDerivs (List.ofFn fun i ↦ ι i.succ) f) x (Pi.single (ι 0) 1)
    congr 2
    funext y
    exact iteratedFDeriv_single hf k (fun i ↦ ι i.succ) y

private theorem iteratedFDeriv_two_single {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (c e : Fin d)
    (x : Vec d) :
    iteratedFDeriv ℝ 2 f x ![(Pi.single c 1 : Vec d), Pi.single e 1] =
      coordDerivs [c, e] f x := by
  have h := iteratedFDeriv_single hf 2 ![c, e] x
  rw [show (fun l ↦ (Pi.single (![c, e] l) 1 : Vec d)) = ![Pi.single c 1, Pi.single e 1] by
    funext l
    fin_cases l <;> rfl] at h
  simpa using h

/-- The shell is the Laplacian of its potential. -/
theorem clipShell_eq_laplacian (A amp : ℝ) (H : NoiseField d) (x : Vec d) (a b : Fin d) :
    clipShell A amp H x a b = ∑ c, coordDerivs [c, c] (fun y ↦ clipPotential A amp H y a b) x := by
  have hg := continuous_clipEntry amp H a b
  have hφ := contDiff_bumpKernel (d := d)
  have hc := hasCompactSupport_bumpKernel (d := d)
  have h (c : Fin d) : coordDerivs [c, c] (fun y ↦ clipPotential A amp H y a b) x =
      A * mollify (coordDerivs [c, c] bumpKernel) (clipEntry amp H a b) x := by
    unfold clipPotential
    rw [coordDerivs_const_mul (contDiff_mollify hφ hc hg), coordDerivs_mollify hφ hc hg]
  simp only [h]
  rw [clipShell_apply, ← Finset.mul_sum]
  congr 1
  simp only [mollify]
  rw [← integral_finsetSum _ fun c _ ↦ integrable_mollify (contDiff_coordDerivs hφ _).continuous
    (hasCompactSupport_coordDerivs hc _) hg x]
  simp only [← Finset.sum_mul]
  rfl

private theorem sqrt_sum_le {k : ℕ} (hk : k ≤ 3) {F : (Fin k → Fin d) → Mat d} {K : ℝ}
    (hK : 0 ≤ K) (hF : ∀ ι a b, |F ι a b| ≤ K) :
    √(∑ ι, ∑ a, ∑ b, F ι a b ^ 2) ≤ (1 + d : ℝ) ^ 3 * K := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h (ι : Fin k → Fin d) (a b : Fin d) : F ι a b ^ 2 ≤ K ^ 2 :=
    sq_le_sq' (abs_le.1 (hF ι a b)).1 (abs_le.1 (hF ι a b)).2
  calc
    _ ≤ ∑ _ι : Fin k → Fin d, ∑ _a : Fin d, ∑ _b : Fin d, K ^ 2 :=
      Finset.sum_le_sum fun ι _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ h ι a b
    _ = (d : ℝ) ^ (k + 2) * K ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
        Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
      ring
    _ ≤ (1 + d : ℝ) ^ 6 * K ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg K)
      exact (pow_le_pow_left₀ hd (by linarith only) _).trans
        (pow_le_pow_right₀ (by linarith only [hd]) (by omega))
    _ = _ := by ring

/-- Every clipped shell is a bounded Laplacian shell, with a constant of the form
`C(d) A (1 + amp)`. -/
theorem isLaplacianShell_clipShell {A amp : ℝ} (hA : 0 ≤ A) (hamp : 0 ≤ amp) (H : NoiseField d) :
    IsLaplacianShell (clipShell A amp H) (shellConst d * (A * (1 + amp))) := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := kernelMass_nonneg (bumpKernel : Vec d → ℝ)
  have h2 := kernelMass_nonneg (lapKernel : Vec d → ℝ)
  have hK : (0 : ℝ) ≤ 1 + amp := by linarith only [hamp]
  have hA1 : 0 ≤ A * (1 + amp) := mul_nonneg hA hK
  have hpow {n : ℕ} (hn : n ≤ 5) : (1 + d : ℝ) ^ n ≤ (1 + d : ℝ) ^ 5 :=
    pow_le_pow_right₀ (by linarith only [hd]) hn
  set K₁ : ℝ := kernelMass (bumpKernel : Vec d → ℝ) * (A * (1 + amp)) with hK₁
  have hK₁0 : 0 ≤ K₁ := mul_nonneg h1 hA1
  have hm (a b : Fin d) := contDiff_clipPotential A amp H a b
  have hbound (l : List (Fin d)) (hl : l.length < 4) (x : Vec d) (a b : Fin d) :
      |coordDerivs l (fun y ↦ clipPotential A amp H y a b) x| ≤ K₁ :=
    abs_coordDerivs_kernel_le contDiff_bumpKernel hasCompactSupport_bumpKernel hA amp H hK a b
      (fun t _ ↦ abs_clipPair_le hamp _ a b) l hl
  refine ⟨fun x ↦ ?_, clipPotential A amp H, fun a b ↦ (hm a b).of_le (by simp), fun x a b ↦ ?_,
    fun x ι a b ↦ coordDerivs [ι 0, ι 1, ι 2] (fun y ↦ clipPotential A amp H y a b) x, ?_, ?_, ?_⟩
  · obtain ⟨b0, b1, b2⟩ := clipShell_norms_le hA amp H hK (x := x)
      fun y _ a b ↦ abs_clipPair_le hamp _ a b
    have h3 : (1 + d : ℝ) ^ 4 * (kernelMass (lapKernel : Vec d → ℝ) * (A * (1 + amp))) ≤
        (1 + d : ℝ) ^ 5 * (kernelMass (lapKernel : Vec d → ℝ) * (A * (1 + amp))) :=
      mul_le_mul_of_nonneg_right (hpow (by norm_num)) (mul_nonneg h2 hA1)
    have h4 : 0 ≤ (1 + d : ℝ) ^ 5 * (kernelMass (lapKernel : Vec d → ℝ) * (A * (1 + amp))) := by
      positivity
    have h5 : 0 ≤ (1 + d : ℝ) ^ 5 * K₁ := by positivity
    refine (add_le_add (add_le_add b0 b1) b2).trans ?_
    have h6 : shellConst d * (A * (1 + amp)) = A * (1 + amp) + 8 * ((1 + d : ℝ) ^ 5 * K₁) +
        8 * ((1 + d : ℝ) ^ 5 * (kernelMass (lapKernel : Vec d → ℝ) * (A * (1 + amp)))) := by
      rw [shellConst, hK₁]
      ring
    rw [h6]
    linarith only [h3, h4, h5, hA1]
  · simp only [iteratedFDeriv_two_single (hm a b)]
    exact clipShell_eq_laplacian A amp H x a b
  · have : TopologicalSpace.PseudoMetrizableSpace ((Fin 3 → Fin d) → Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace ((Fin 3 → Fin d) → Fin d → Fin d → ℝ))
    exact Continuous.aestronglyMeasurable (continuous_pi fun ι ↦ continuous_pi fun a ↦
      continuous_pi fun b ↦ (contDiff_coordDerivs (hm a b) _).continuous)
  · intro φ hφ hφc ι a b
    simp only [iteratedFDeriv_two_single (hm a b)]
    have hu := contDiff_coordDerivs (hm a b) [ι 1, ι 2]
    have hφ1 : Continuous fun x ↦ fderiv ℝ φ x (Pi.single (ι 0) 1) :=
      (contDiff_coordDeriv hφ (ι 0)).continuous
    have hu1 : Continuous fun x ↦ fderiv ℝ
        (coordDerivs [ι 1, ι 2] fun y ↦ clipPotential A amp H y a b) x (Pi.single (ι 0) 1) :=
      (contDiff_coordDeriv hu (ι 0)).continuous
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hu1.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      ((hu.continuous.mul hφ1).integrable_of_hasCompactSupport (hφc.fderiv_apply ℝ _).mul_left)
      ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ ↦ hu.differentiable (by simp) x) (fun x _ ↦ hφ.differentiable (by simp) x)
  · have hn (k : ℕ) (hk : k ≤ 3) (x : Vec d) : ENNReal.ofReal (√(∑ ι : Fin k → Fin d, ∑ a, ∑ b,
        (iteratedFDeriv ℝ k (fun y ↦ clipPotential A amp H y a b) x
          fun l ↦ (Pi.single (ι l) 1 : Vec d)) ^ 2)) ≤ ENNReal.ofReal ((1 + d : ℝ) ^ 3 * K₁) := by
      refine ENNReal.ofReal_le_ofReal (sqrt_sum_le hk (F := fun ι a b ↦
        iteratedFDeriv ℝ k (fun y ↦ clipPotential A amp H y a b) x
          fun l ↦ (Pi.single (ι l) 1 : Vec d)) hK₁0 fun ι a b ↦ ?_)
      rw [iteratedFDeriv_single (hm a b)]
      exact hbound _ (by simpa using by omega) x a b
    have h3 : eLpNorm (fun x ↦ √(∑ ι : Fin 3 → Fin d, ∑ a, ∑ b,
        coordDerivs [ι 0, ι 1, ι 2] (fun y ↦ clipPotential A amp H y a b) x ^ 2)) ⊤ volume ≤
        ENNReal.ofReal ((1 + d : ℝ) ^ 3 * K₁) := by
      have hc : Continuous fun x ↦ √(∑ ι : Fin 3 → Fin d, ∑ a, ∑ b,
          coordDerivs [ι 0, ι 1, ι 2] (fun y ↦ clipPotential A amp H y a b) x ^ 2) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun ι _ ↦ continuous_finsetSum _ fun a _ ↦
          continuous_finsetSum _ fun b _ ↦ (contDiff_coordDerivs (hm a b) _).continuous.pow 2)
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_sum_le le_rfl (F := fun ι a b ↦
        coordDerivs [ι 0, ι 1, ι 2] (fun y ↦ clipPotential A amp H y a b) x) hK₁0
          fun ι a b ↦ hbound _ (by simp) x a b
    refine (add_le_add (add_le_add (add_le_add (iSup_le (hn 0 (by simp)))
      (iSup_le (hn 1 (by simp)))) (iSup_le (hn 2 (by simp)))) h3).trans ?_
    have h0 : 0 ≤ (1 + d : ℝ) ^ 3 * K₁ := by positivity
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) h0,
      ← ENNReal.ofReal_add (by positivity) h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (1 + d : ℝ) ^ 3 * K₁ ≤ (1 + d : ℝ) ^ 5 * K₁ :=
      mul_le_mul_of_nonneg_right (hpow (by norm_num)) hK₁0
    have h5 : 0 ≤ (1 + d : ℝ) ^ 5 * (kernelMass (lapKernel : Vec d → ℝ) * (A * (1 + amp))) := by
      positivity
    have h6 : shellConst d * (A * (1 + amp)) = A * (1 + amp) + 8 * ((1 + d : ℝ) ^ 5 * K₁) +
        8 * ((1 + d : ℝ) ^ 5 * (kernelMass (lapKernel : Vec d → ℝ) * (A * (1 + amp)))) := by
      rw [shellConst, hK₁]
      ring
    rw [h6]
    linarith only [h4, h5, h0, hA1]

end QuenchedIntermittency.ShellGrowth
