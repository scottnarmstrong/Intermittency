module

public import AnomalousScaling.Model.Core.Model
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
public import QuenchedIntermittency.Ext.UpdB.Shells.Cutoffs
import Mathlib.Analysis.Calculus.MeanValue
import QuenchedIntermittency.Ext.UpdB.Shells.DivScaling
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianLimit
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianRegularity

/-! # The gradient and the antisymmetric part of a Laplacian shell

The decomposition `𝐣_j p = ∇φ_j + ∇·𝐌_j` of Step A4.3 of
`sections/13-bshells.tex` (line 66), with the sizes of (e.bsA.pot) at the scale of the shell, for
every shell on one event of full probability.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A vector field is the sum of a gradient and of the divergence of an antisymmetric matrix
field, whose potentials have the size `B ρ` and vary at the scale `ρ`. -/
@[expose] def HasHodgePair (f : Vec d → Vec d) (B ρ : ℝ) : Prop :=
  ∃ (φ : Vec d → ℝ) (S : Fin d → Fin d → Vec d → ℝ),
    ContDiff ℝ 1 φ ∧ (∀ a b, ContDiff ℝ 1 (S a b)) ∧ (∀ a b x, S a b x = -S b a x) ∧
    (∀ x b, f x b = fderiv ℝ φ x (basisVec b) + ∑ a, fderiv ℝ (S a b) x (basisVec a)) ∧
    HasSize φ (B * ρ) B ∧ (∀ a b, HasSize (S a b) (B * ρ) B) ∧
    (∀ a, HasSize (fun x ↦ fderiv ℝ φ x (basisVec a)) B (B / ρ)) ∧
    ∀ a b c, HasSize (fun x ↦ fderiv ℝ (S a b) x (basisVec c)) B (B / ρ)

/-- Bounded partial derivatives give a Lipschitz bound. -/
theorem abs_sub_le_of_partials {f : Vec d → ℝ} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ x a, |fderiv ℝ f x (basisVec a)| ≤ C) (x y : Vec d) :
    |f x - f y| ≤ d * C * ‖x - y‖ := by
  by_cases hd : IsEmpty (Fin d)
  · rw [Subsingleton.elim x y]; simp
  · obtain ⟨a₀⟩ := not_isEmpty_iff.1 hd
    have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0 a₀)
    have hop (z : Vec d) : ‖fderiv ℝ f z‖ ≤ d * C := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv : v = ∑ a, v a • (basisVec a : Vec d) := by
        funext i
        simp [Finset.sum_apply]
      have hh : fderiv ℝ f z v = ∑ a, v a * fderiv ℝ f z (basisVec a) := by
        conv_lhs => rw [hv, map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hh]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖v‖ * C)
        fun a _ ↦ ?_).trans_eq ?_)
      · rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm v a) (hC z a) (abs_nonneg _) (norm_nonneg _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z) (fun z _ ↦ hop z)
      (Set.mem_univ y) (Set.mem_univ x)

/-- The entrywise bounds on the first and second derivatives of the potential of a Laplacian
shell, and the Lipschitz bound on the second derivatives. -/
theorem laplacianShell_potential_partials {j : ShellField d} {M : ℝ} (hM : 0 ≤ M)
    (hj : IsLaplacianShell j M) :
    ∃ m : Vec d → Mat d, (∀ a b, ContDiff ℝ 2 fun x ↦ m x a b) ∧
      (∀ x a b, j.val.1 x a b = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z a b) y (basisVec i)) x
        (basisVec i)) ∧
      ∀ a b c : Fin d, (∀ x, |fderiv ℝ (fun z ↦ m z a b) x (basisVec c)| ≤ M) ∧
        ∀ e : Fin d, HasSize (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z a b) y (basisVec c)) x
          (basisVec e)) M (d * M) := by
  obtain ⟨-, m, hm, hΔ, g, hg, hweak, hbudget⟩ := hj
  have hsecond (a b c e : Fin d) (x : Vec d) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z a b) y (basisVec c)) x (basisVec e) =
        iteratedFDeriv ℝ 2 (fun y ↦ m y a b) x ![(Pi.single e 1 : Vec d), Pi.single c 1] := by
    have hd := (hm a b).differentiable_iteratedFDeriv (m := 1) (by norm_num) x
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [iteratedFDeriv_one_apply]
    rfl
  let N (k : ℕ) (x : Vec d) : ℝ := Real.sqrt (∑ ι : Fin k → Fin d, ∑ a, ∑ b,
    (iteratedFDeriv ℝ k (fun y ↦ m y a b) x fun l ↦ (Pi.single (ι l) 1 : Vec d)) ^ 2)
  let V (x : Vec d) := Real.sqrt (∑ ι : Fin 3 → Fin d, ∑ a, ∑ b, g x ι a b ^ 2)
  change (⨆ x, ENNReal.ofReal (N 0 x)) + (⨆ x, ENNReal.ofReal (N 1 x)) +
    (⨆ x, ENNReal.ofReal (N 2 x)) + eLpNorm V ⊤ volume ≤ ENNReal.ofReal M at hbudget
  have hN₁ (x : Vec d) : N 1 x ≤ M := by
    refine (ENNReal.ofReal_le_ofReal_iff hM).1 (le_trans (le_iSup (fun x ↦ ENNReal.ofReal (N 1 x)) x)
      (le_trans ?_ hbudget))
    exact (le_add_of_nonneg_left bot_le).trans
      ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  have hN₂ (x : Vec d) : N 2 x ≤ M := by
    refine (ENNReal.ofReal_le_ofReal_iff hM).1 (le_trans (le_iSup (fun x ↦ ENNReal.ofReal (N 2 x)) x)
      (le_trans ?_ hbudget))
    exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  have hVm : AEStronglyMeasurable V volume := by
    have hc : Continuous fun u : (Fin 3 → Fin d) → Mat d ↦
        Real.sqrt (∑ ι : Fin 3 → Fin d, ∑ a, ∑ b, u ι a b ^ 2) :=
      Continuous.sqrt (continuous_finsetSum _ fun ι _ ↦ continuous_finsetSum _ fun a _ ↦
        continuous_finsetSum _ fun b _ ↦
          ((continuous_apply_apply a b).comp (continuous_apply ι)).pow 2)
    exact hc.comp_aestronglyMeasurable hg
  have hV : ∀ᵐ x ∂volume, V x ≤ M := by
    have h := (le_add_of_nonneg_left bot_le).trans hbudget
    rw [eLpNorm_exponent_top hVm] at h
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := V)] with x hx
    have h' := hx.trans h
    rwa [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff hM] at h'
  have hD₁ (a b c : Fin d) (x : Vec d) : |fderiv ℝ (fun z ↦ m z a b) x (basisVec c)| ≤ M := by
    have h := laplacianArray_entry_le (fun (ι : Fin 1 → Fin d) a b ↦
      iteratedFDeriv ℝ 1 (fun y ↦ m y a b) x fun l ↦ (Pi.single (ι l) 1 : Vec d)) (fun _ ↦ c) a b
    simp only [iteratedFDeriv_one_apply] at h
    refine h.trans ((le_of_eq ?_).trans (hN₁ x))
    simp only [N, iteratedFDeriv_one_apply]
  have hvec (e c : Fin d) : (fun l : Fin 2 ↦ (Pi.single ((![e, c] : Fin 2 → Fin d) l) 1 : Vec d)) =
      ![(Pi.single e 1 : Vec d), Pi.single c 1] := by
    funext l
    fin_cases l <;> rfl
  have hD₂ (a b c e : Fin d) (x : Vec d) :
      |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z a b) y (basisVec c)) x (basisVec e)| ≤ M := by
    have h := laplacianArray_entry_le (fun (ι : Fin 2 → Fin d) a b ↦
      iteratedFDeriv ℝ 2 (fun y ↦ m y a b) x fun l ↦ (Pi.single (ι l) 1 : Vec d)) ![e, c] a b
    beta_reduce at h
    rw [hvec, ← hsecond] at h
    exact h.trans (hN₂ x)
  have hcont (a b c e : Fin d) : Continuous fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z a b) y (basisVec c)) x (basisVec e) := by
    have h : ContDiff ℝ 1 fun y ↦ fderiv ℝ (fun z ↦ m z a b) y (basisVec c) :=
      ((hm a b).fderiv_right (by norm_num)).clm_apply contDiff_const
    exact (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine ⟨m, hm, fun x a b ↦ ?_, fun a b c ↦ ⟨hD₁ a b c, fun e ↦ ⟨hcont a b c e, hD₂ a b c e, ?_⟩⟩⟩
  · rw [hΔ]
    exact Finset.sum_congr rfl fun i _ ↦ (hsecond a b i i x).symm
  · have hl := shellPotential_lipschitzWith_of_weakPartials hM (hcont a b c e) (hD₂ a b c e)
      (g := fun i x ↦ g x ![i, e, c] a b) (fun i ↦ by
        have hc : Continuous fun V : (Fin 3 → Fin d) → Mat d ↦ V ![i, e, c] a b :=
          (continuous_apply_apply a b).comp (continuous_apply _)
        exact hc.comp_aestronglyMeasurable hg)
      (fun i ↦ hV.mono fun x hx ↦ (laplacianArray_entry_le (g x) _ a b).trans hx)
      (fun φ hφ hφc i ↦ by
        refine Eq.trans ?_ (hweak φ hφ hφc ![i, e, c] a b)
        simp only [hsecond]
        rfl)
    intro x y
    have h := hl.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h

/-- A column of a Laplacian shell of scale one is the sum of a gradient and of the divergence of
an antisymmetric field with bounded potentials. -/
theorem hasHodgePair_of_isLaplacianShell {j : ShellField d} {M : ℝ} (hM : 0 ≤ M)
    (hj : IsLaplacianShell j M) (c : Fin d) :
    HasHodgePair (fun x b ↦ j.val.1 x b c) (2 * (d + 1) ^ 2 * M) 1 := by
  obtain ⟨m, hm, hΔ, hb⟩ := laplacianShell_potential_partials hM hj
  let D (a b : Fin d) (x : Vec d) := fderiv ℝ (fun z ↦ m z b c) x (basisVec a)
  have hD (a b : Fin d) : ContDiff ℝ 1 (D a b) :=
    ((hm b c).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdM : 0 ≤ d * M := mul_nonneg hd hM
  have hddM : 0 ≤ d * (d * M) := mul_nonneg hd hdM
  have hB : 2 * (d + 1 : ℝ) ^ 2 * M = 2 * (d * (d * M)) + 4 * (d * M) + 2 * M := by ring
  have hDs (a b : Fin d) : HasSize (D a b) M (d * M) :=
    ⟨(hD a b).continuous, (hb b c a).1, abs_sub_le_of_partials
      ((hD a b).differentiable (by norm_num)) fun x e ↦ ((hb b c a).2 e).2.1 x⟩
  have hsymm (a b e : Fin d) (x : Vec d) :
      fderiv ℝ (D a e) x (basisVec b) = fderiv ℝ (D b e) x (basisVec a) := by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ m z e c)) x :=
      (((hm e c).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    have happ (u v : Vec d) : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z e c) y u) x v =
        fderiv ℝ (fderiv ℝ (fun z ↦ m z e c)) x v u := by
      rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
      simp
    change fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z e c) y (basisVec a)) x (basisVec b) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ m z e c) y (basisVec b)) x (basisVec a)
    rw [happ, happ]
    exact ((hm e c).contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  let φ (x : Vec d) := ∑ b, D b b x
  let S (a b : Fin d) (x : Vec d) := D a b x - D b a x
  have hφd (x : Vec d) (e : Fin d) : fderiv ℝ φ x (basisVec e) =
      ∑ b, fderiv ℝ (D b b) x (basisVec e) := by
    change fderiv ℝ (fun x ↦ ∑ b, D b b x) x (basisVec e) = _
    rw [fderiv_fun_sum fun b _ ↦ ((hD b b).differentiable (by norm_num)) x, sum_apply]
  have hSd (a b e : Fin d) (x : Vec d) : fderiv ℝ (S a b) x (basisVec e) =
      fderiv ℝ (D a b) x (basisVec e) - fderiv ℝ (D b a) x (basisVec e) := by
    change fderiv ℝ (fun x ↦ D a b x - D b a x) x (basisVec e) = _
    rw [fderiv_fun_sub (((hD a b).differentiable (by norm_num)) x)
      (((hD b a).differentiable (by norm_num)) x)]
    rfl
  refine ⟨φ, S, ContDiff.sum fun b _ ↦ hD b b, fun a b ↦ (hD a b).sub (hD b a),
    fun a b x ↦ (neg_sub _ _).symm, fun x b ↦ ?_, ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a b e ↦ ?_⟩
  · change j.val.1 x b c = _
    rw [hΔ, hφd]
    simp only [hSd, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun a _ ↦ hsymm a b a x]
    exact (add_sub_cancel _ _).symm
  · refine (HasSize.sum Finset.univ fun b _ ↦ hDs b b).mono ?_ ?_ <;>
      rw [Finset.card_univ, Fintype.card_fin, hB] <;> linarith only [hM, hdM, hddM]
  · refine ((hDs a b).sub (hDs b a)).mono ?_ ?_ <;>
      rw [hB] <;> linarith only [hM, hdM, hddM]
  · simp only [hφd]
    refine (HasSize.sum Finset.univ fun b _ ↦ (hb b c b).2 a).mono ?_ ?_ <;>
      rw [Finset.card_univ, Fintype.card_fin, hB] <;> linarith only [hM, hdM, hddM]
  · simp only [hSd]
    refine (((hb b c a).2 e).sub ((hb a c b).2 e)).mono ?_ ?_ <;>
      rw [hB] <;> linarith only [hM, hdM, hddM]

private theorem HasSize.rescale {f : Vec d → ℝ} {A L : ℝ} (hf : HasSize f A L) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) : HasSize (fun x ↦ c * f (r⁻¹ • x)) (c * A) (c * L * r⁻¹) :=
  ⟨continuous_const.mul (hf.1.comp (continuous_const_smul _)), fun x ↦ by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_left (hf.2.1 _) hc, fun x y ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (hf.2.2 _ _) hc).trans_eq ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    ring⟩

/-- The decomposition at another scale. -/
theorem HasHodgePair.rescale {f : Vec d → Vec d} {B : ℝ} (hf : HasHodgePair f B 1) {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) :
    HasHodgePair (fun x ↦ A • f (r⁻¹ • x)) (B * A) r := by
  obtain ⟨φ, S, hφ, hS, hskew, hfe, sφ, sS, sφ', sS'⟩ := hf
  have hAr : 0 ≤ A * r := mul_nonneg hA hr.le
  have hder {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) (x : Vec d) (e : Fin d) :
      fderiv ℝ (fun y ↦ A * r * h (r⁻¹ • y)) x (basisVec e) =
        A * fderiv ℝ h (r⁻¹ • x) (basisVec e) := by
    have hd : DifferentiableAt ℝ (fun y ↦ h (r⁻¹ • y)) x :=
      ((hh.comp (contDiff_const_smul r⁻¹)).differentiable (by norm_num)) x
    rw [fderiv_const_mul hd, show fderiv ℝ (fun y ↦ h (r⁻¹ • y)) x = r⁻¹ • fderiv ℝ h (r⁻¹ • x) from
      fderiv_comp_smul r⁻¹]
    simp only [smul_apply, smul_eq_mul]
    field_simp
  have hsmooth {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) : ContDiff ℝ 1 fun y ↦ A * r * h (r⁻¹ • y) :=
    contDiff_const.mul (hh.comp (contDiff_const_smul _))
  refine ⟨fun x ↦ A * r * φ (r⁻¹ • x), fun a b x ↦ A * r * S a b (r⁻¹ • x), hsmooth hφ,
    fun a b ↦ hsmooth (hS a b), fun a b x ↦ ?_, fun x b ↦ ?_, ?_, fun a b ↦ ?_, fun a ↦ ?_,
    fun a b e ↦ ?_⟩
  · beta_reduce
    rw [hskew a b, mul_neg]
  · simp only [hder hφ, hder (hS _ _), Pi.smul_apply, smul_eq_mul]
    rw [hfe, mul_add, Finset.mul_sum]
  · exact (sφ.rescale hAr hr).mono (le_of_eq (by ring)) (le_of_eq (by field_simp))
  · exact ((sS a b).rescale hAr hr).mono (le_of_eq (by ring)) (le_of_eq (by field_simp))
  · simp only [hder hφ]
    exact ((sφ' a).rescale hA hr).mono (le_of_eq (by ring)) (le_of_eq (by field_simp))
  · simp only [hder (hS _ _)]
    exact ((sS' a b e).rescale hA hr).mono (le_of_eq (by ring)) (le_of_eq (by field_simp))

/-- The potentials (e.bsA.pot) of the columns of every shell, for a law with bounded Laplacian
shells, on one event of full probability. -/
theorem ae_laplacianShell_hodgePairs (M : ABKModel d) {M₂ : ℝ} (hM₂ : 0 < M₂)
    (h₀ : ∀ᵐ ω ∂M.P.toMeasure, IsLaplacianShell (ω 0) M₂) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (k : ℤ) (c : Fin d), HasHodgePair (fun x b ↦ (ω k).val.1 x b c)
      (2 * (d + 1) ^ 2 * M₂ * (3 : ℝ) ^ (M.gamma * (k : ℝ))) ((3 : ℝ) ^ k) := by
  filter_upwards [ae_exists_rescaled_shell M (isClosed_laplacianShell_divFormShell d M₂ hM₂).1 h₀]
    with ω hω k c
  obtain ⟨j, hj, he⟩ := hω k
  rw [he]
  exact (hasHodgePair_of_isLaplacianShell hM₂.le hj c).rescale (by positivity) (by positivity)

end QuenchedIntermittency
