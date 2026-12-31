module

public import AnomalousScaling.Ext.Readout.Homogenization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Cutoffs with a boundary layer of a given width

The cutoffs `χ_j` of Step A4.3 of `sections/13-bshells.tex` (line 66), and the calculus of bounded
Lipschitz functions which is used to follow the sizes at one scale.
-/

public section

open Homogenization Set

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A continuous function on `ℝ^d` with size `A` and Lipschitz constant `L`. -/
@[expose] def HasSize (f : Vec d → ℝ) (A L : ℝ) : Prop :=
  Continuous f ∧ (∀ x, |f x| ≤ A) ∧ ∀ x y, |f x - f y| ≤ L * ‖x - y‖

namespace HasSize

variable {f g : Vec d → ℝ} {A A' L L' : ℝ}

theorem nonneg (hf : HasSize f A L) : 0 ≤ A := (abs_nonneg _).trans (hf.2.1 0)

theorem mono (hf : HasSize f A L) (hA : A ≤ A') (hL : L ≤ L') : HasSize f A' L' :=
  ⟨hf.1, fun x ↦ (hf.2.1 x).trans hA, fun x y ↦
    (hf.2.2 x y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))⟩

theorem add (hf : HasSize f A L) (hg : HasSize g A' L') :
    HasSize (fun x ↦ f x + g x) (A + A') (L + L') :=
  ⟨hf.1.add hg.1, fun x ↦ (abs_add_le _ _).trans (add_le_add (hf.2.1 x) (hg.2.1 x)), fun x y ↦ by
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.2.2 x y) (hg.2.2 x y))⟩

theorem neg (hf : HasSize f A L) : HasSize (fun x ↦ -f x) A L :=
  ⟨hf.1.neg, fun x ↦ (abs_neg _).trans_le (hf.2.1 x), fun x y ↦ by
    rw [neg_sub_neg, abs_sub_comm]; exact hf.2.2 x y⟩

theorem sub (hf : HasSize f A L) (hg : HasSize g A' L') :
    HasSize (fun x ↦ f x - g x) (A + A') (L + L') := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : HasSize f A L) (hg : HasSize g A' L') :
    HasSize (fun x ↦ f x * g x) (A * A') (A * L' + L * A') :=
  ⟨hf.1.mul hg.1, fun x ↦ by
    rw [abs_mul]; exact mul_le_mul (hf.2.1 x) (hg.2.1 x) (abs_nonneg _) hf.nonneg, fun x y ↦ by
    rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (hf.2.1 x) (hg.2.2 x y) (abs_nonneg _) hf.nonneg
    have h₂ := mul_le_mul (hf.2.2 x y) (hg.2.1 y) (abs_nonneg _) ((abs_nonneg _).trans (hf.2.2 x y))
    linarith only [h₁, h₂]⟩

theorem const (c : ℝ) : HasSize (fun _ : Vec d ↦ c) |c| 0 :=
  ⟨continuous_const, fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} (hf : ∀ i ∈ s, HasSize (f i) A L) :
    HasSize (fun x ↦ ∑ i ∈ s, f i x) (s.card * A) (s.card * L) := by
  refine ⟨continuous_finsetSum _ fun i hi ↦ (hf i hi).1, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i hi ↦ (hf i hi).2.1 x).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i hi ↦ (hf i hi).2.2 x y).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} (hf : ∀ i ∈ s, HasSize (f i) 1 L) :
    HasSize (fun x ↦ ∏ i ∈ s, f i x) 1 (s.card * L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (d := d) 1
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine h.mono (by norm_num) (le_of_eq ?_)
    push_cast
    ring

end HasSize

private theorem transition_bounds : ∃ K : ℝ, 1 ≤ K ∧
    (∀ x, |deriv Real.smoothTransition x| ≤ K) ∧
    (∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ K * |x - y|) ∧
    ∀ x y, |deriv Real.smoothTransition x - deriv Real.smoothTransition y| ≤ K * |x - y| := by
  let s := Real.smoothTransition
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := Real.smoothTransition.contDiff
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (deriv s) := hs.deriv'
  have hzero (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : deriv s x = 0 := by
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; exact hx (by simp)) with h | h
    · have : s =ᶠ[nhds x] fun _ ↦ 0 := (gt_mem_nhds h).mono fun y hy ↦
        Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have h1 : 1 < x := not_le.1 fun h1 ↦ hx ⟨h.le, h1⟩
      have : s =ᶠ[nhds x] fun _ ↦ 1 := (lt_mem_nhds h1).mono fun y hy ↦
        Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  have hc : HasCompactSupport (deriv s) := HasCompactSupport.intro isCompact_Icc hzero
  obtain ⟨K₁, hK₁⟩ := hc.exists_bound_of_continuous hs'.continuous
  obtain ⟨K₂, hK₂⟩ := hc.deriv.exists_bound_of_continuous (hs'.continuous_deriv (by simp))
  have hlip {f : ℝ → ℝ} (hf : Differentiable ℝ f) {C : ℝ} (h : ∀ x, ‖deriv f x‖ ≤ C) (x y : ℝ) :
      |f x - f y| ≤ C * |x - y| :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf z) (fun z _ ↦ h z)
      (mem_univ y) (mem_univ x)
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, fun x ↦ (hK₁ x).trans ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · refine (hlip (hs.differentiable (by simp)) hK₁ x y).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)
  · refine (hlip (hs'.differentiable (by simp)) hK₂ x y).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _)

/-- The cutoff on an interval. -/
private theorem interval_cutoff : ∃ K : ℝ, 1 ≤ K ∧ ∀ R ρ : ℝ, 0 < ρ → ∃ g : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧ (∀ t, g t ≠ 0 → |t| ≤ R - ρ / 4) ∧
    (∀ t, |t| ≤ R - 3 / 4 * ρ → g t = 1) ∧ (∀ t u, |g t - g u| ≤ K / ρ * |t - u|) ∧
    (∀ t, |deriv g t| ≤ K / ρ) ∧ ∀ t u, |deriv g t - deriv g u| ≤ K / ρ ^ 2 * |t - u| := by
  obtain ⟨K, hK, hb, hl, hl'⟩ := transition_bounds
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨16 * K ^ 2, by nlinarith only [hK], fun R ρ hρ ↦ ?_⟩
  let s := Real.smoothTransition
  let p (t : ℝ) := 2 / ρ * (R - t) - 1 / 2
  let q (t : ℝ) := 2 / ρ * (R + t) - 1 / 2
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := Real.smoothTransition.contDiff
  have hs₀ (x : ℝ) : |s x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]; exact Real.smoothTransition.le_one x
  have hpd (t : ℝ) : HasDerivAt p (-(2 / ρ)) t := by
    have h := (((hasDerivAt_id' t).const_sub R).const_mul (2 / ρ)).sub_const (1 / 2)
    rwa [mul_neg, mul_one] at h
  have hqd (t : ℝ) : HasDerivAt q (2 / ρ) t := by
    have h := (((hasDerivAt_id' t).const_add R).const_mul (2 / ρ)).sub_const (1 / 2)
    rwa [mul_one] at h
  have hsd (x : ℝ) : HasDerivAt s (deriv s x) x := ((hs.differentiable (by simp)) x).hasDerivAt
  let g (t : ℝ) := s (p t) * s (q t)
  have hgd (t : ℝ) : deriv g t = 2 / ρ * (s (p t) * deriv s (q t) - deriv s (p t) * s (q t)) := by
    have h := (((hsd (p t)).comp t (hpd t)).mul ((hsd (q t)).comp t (hqd t))).deriv
    refine h.trans ?_
    simp only [Function.comp]
    ring
  have hρ2 : 0 < 2 / ρ := by positivity
  have hpp (t u : ℝ) : |p t - p u| = 2 / ρ * |t - u| := by
    rw [show p t - p u = 2 / ρ * (u - t) by dsimp only [p]; ring, abs_mul, abs_of_pos hρ2,
      abs_sub_comm]
  have hqq (t u : ℝ) : |q t - q u| = 2 / ρ * |t - u| := by
    rw [show q t - q u = 2 / ρ * (t - u) by dsimp only [q]; ring, abs_mul, abs_of_pos hρ2]
  have hprod {a b a' b' α β δ : ℝ} (ha : |a| ≤ α) (hb' : |b'| ≤ β) (h₁ : |a - a'| ≤ K * δ)
      (h₂ : |b - b'| ≤ K * δ) (hα : 0 ≤ α) : |a * b - a' * b'| ≤ (α + β) * (K * δ) := by
    rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e₁ := mul_le_mul ha h₂ (abs_nonneg _) hα
    have e₂ := mul_le_mul h₁ hb' (abs_nonneg _) ((abs_nonneg _).trans h₁)
    linarith only [e₁, e₂]
  refine ⟨g, (hs.comp (by fun_prop)).mul (hs.comp (by fun_prop)), fun t ↦ ⟨mul_nonneg
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t u ↦ ?_, fun t ↦ ?_,
    fun t u ↦ ?_⟩
  · have h₁ : 0 < p t := not_le.1 fun h ↦ ht (by
      dsimp only [g]; rw [show s (p t) = 0 from Real.smoothTransition.zero_of_nonpos h, zero_mul])
    have h₂ : 0 < q t := not_le.1 fun h ↦ ht (by
      dsimp only [g]; rw [show s (q t) = 0 from Real.smoothTransition.zero_of_nonpos h, mul_zero])
    have e₁ : ρ * p t = 2 * (R - t) - ρ / 2 := by dsimp only [p]; field_simp
    have e₂ : ρ * q t = 2 * (R + t) - ρ / 2 := by dsimp only [q]; field_simp
    have f₁ := mul_pos hρ h₁
    have f₂ := mul_pos hρ h₂
    rw [abs_le]
    constructor <;> linarith only [e₁, e₂, f₁, f₂]
  · have h := abs_le.1 ht
    have h₁ : 1 ≤ p t := by
      have : 2 / ρ * (3 / 4 * ρ) ≤ 2 / ρ * (R - t) :=
        mul_le_mul_of_nonneg_left (by linarith only [h.2]) hρ2.le
      have e : 2 / ρ * (3 / 4 * ρ) = 3 / 2 := by field_simp; norm_num
      dsimp only [p]; linarith only [this, e]
    have h₂ : 1 ≤ q t := by
      have : 2 / ρ * (3 / 4 * ρ) ≤ 2 / ρ * (R + t) :=
        mul_le_mul_of_nonneg_left (by linarith only [h.1]) hρ2.le
      have e : 2 / ρ * (3 / 4 * ρ) = 3 / 2 := by field_simp; norm_num
      dsimp only [q]; linarith only [this, e]
    dsimp only [g]
    rw [show s (p t) = 1 from Real.smoothTransition.one_of_one_le h₁,
      show s (q t) = 1 from Real.smoothTransition.one_of_one_le h₂, one_mul]
  · have h₁ := hl (p t) (p u)
    have h₂ := hl (q t) (q u)
    rw [hpp] at h₁
    rw [hqq] at h₂
    refine (hprod (hs₀ _) (hs₀ _) h₁ h₂ zero_le_one).trans ?_
    rw [show (1 + 1) * (K * (2 / ρ * |t - u|)) = 4 * K / ρ * |t - u| by ring]
    have : 4 * K ≤ 16 * K ^ 2 := by nlinarith only [hK]
    gcongr
  · rw [hgd, abs_mul, abs_of_pos hρ2]
    have h₁ : |s (p t) * deriv s (q t) - deriv s (p t) * s (q t)| ≤ 2 * K := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have e₁ := mul_le_mul (hs₀ (p t)) (hb (q t)) (abs_nonneg _) zero_le_one
      have e₂ := mul_le_mul (hb (p t)) (hs₀ (q t)) (abs_nonneg _) hK₀
      linarith only [e₁, e₂]
    refine (mul_le_mul_of_nonneg_left h₁ hρ2.le).trans ?_
    rw [show 2 / ρ * (2 * K) = 4 * K / ρ by ring]
    have : 4 * K ≤ 16 * K ^ 2 := by nlinarith only [hK]
    gcongr
  · rw [hgd, hgd, ← mul_sub, abs_mul, abs_of_pos hρ2]
    have a₁ := hl (p t) (p u)
    have a₂ := hl (q t) (q u)
    have b₁ := hl' (p t) (p u)
    have b₂ := hl' (q t) (q u)
    rw [hpp] at a₁ b₁
    rw [hqq] at a₂ b₂
    have h₁ := hprod (hs₀ (p t)) (hb (q u)) a₁ b₂ zero_le_one
    have h₂ := hprod (hb (p t)) (hs₀ (q u)) b₁ a₂ hK₀
    have h₃ : |s (p t) * deriv s (q t) - deriv s (p t) * s (q t) -
        (s (p u) * deriv s (q u) - deriv s (p u) * s (q u))| ≤
        2 * (1 + K) * (K * (2 / ρ * |t - u|)) := by
      rw [sub_sub_sub_comm]
      refine (abs_sub _ _).trans ?_
      linarith only [h₁, h₂]
    refine (mul_le_mul_of_nonneg_left h₃ hρ2.le).trans ?_
    rw [show 2 / ρ * (2 * (1 + K) * (K * (2 / ρ * |t - u|))) =
      8 * (1 + K) * K / ρ ^ 2 * |t - u| by ring]
    have : 8 * (1 + K) * K ≤ 16 * K ^ 2 := by nlinarith only [hK]
    gcongr

/-- A cutoff on a cube which is one outside a boundary layer of width `ρ`, with its derivatives. -/
theorem exists_cube_cutoff (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : Vec d) (R ρ : ℝ), 0 < ρ → 0 < R →
    ∃ θ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ {x | ∀ i, |x i - c i| < R} ∧ HasSize θ 1 (C / ρ) ∧
      (∀ a : Fin d, HasSize (fun x ↦ fderiv ℝ θ x (basisVec a)) (C / ρ) (C / ρ ^ 2)) ∧
      ∀ x, (∀ i, |x i - c i| ≤ R - 3 / 4 * ρ) →
        θ x = 1 ∧ ∀ a : Fin d, fderiv ℝ θ x (basisVec a) = 0 := by
  classical
  obtain ⟨K, hK, hcut⟩ := interval_cutoff
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨(d + 1) * K ^ 2, by
    have h₁ : (0 : ℝ) ≤ d * K ^ 2 := by positivity
    have h₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK
    linarith only [h₁, h₂], fun c R ρ hρ hR ↦ ?_⟩
  obtain ⟨g, hg, hg₀, hsupp, hone, hlip, hder, hder'⟩ := hcut R ρ hρ
  let G (i : Fin d) (x : Vec d) := g (x i - c i)
  let θ (x : Vec d) := ∏ i, G i x
  have hGc (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (G i) :=
    hg.comp ((contDiff_apply ℝ ℝ i).sub contDiff_const)
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_prod fun i _ ↦ hGc i
  have hcoord (x y : Vec d) (i : Fin d) : |x i - c i - (y i - c i)| ≤ ‖x - y‖ := by
    rw [sub_sub_sub_cancel_right]
    exact norm_le_pi_norm (x - y) i
  have hGs (i : Fin d) : HasSize (G i) 1 (K / ρ) :=
    ⟨(hGc i).continuous, fun x ↦ by rw [abs_of_nonneg (hg₀ _).1]; exact (hg₀ _).2, fun x y ↦
      (hlip _ _).trans (mul_le_mul_of_nonneg_left (hcoord x y i) (by positivity))⟩
  have hG's (i : Fin d) : HasSize (fun x ↦ deriv g (x i - c i)) (K / ρ) (K / ρ ^ 2) :=
    ⟨(hg.continuous_deriv (by simp)).comp ((continuous_apply i).sub continuous_const),
      fun x ↦ hder _, fun x y ↦
      (hder' _ _).trans (mul_le_mul_of_nonneg_left (hcoord x y i) (by positivity))⟩
  have hGd (i a : Fin d) (x : Vec d) : fderiv ℝ (G i) x (basisVec a) =
      if i = a then deriv g (x i - c i) else 0 := by
    have h₁ : HasFDerivAt (fun x : Vec d ↦ x i - c i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.sub_const _
    have h₂ := ((hg.differentiable (by simp)) (x i - c i)).hasDerivAt.comp_hasFDerivAt x h₁
    rw [show fderiv ℝ (G i) x = _ from h₂.fderiv]
    simp [basisVec, Pi.single_apply]
  have hθd (a : Fin d) (x : Vec d) : fderiv ℝ θ x (basisVec a) =
      deriv g (x a - c a) * ∏ i ∈ Finset.univ.erase a, G i x := by
    have h := HasFDerivAt.finsetProd (u := Finset.univ) (x := x)
      fun i _ ↦ (((hGc i).differentiable (by simp)) x).hasFDerivAt
    rw [show fderiv ℝ θ x = _ from h.fderiv]
    simp only [sum_apply, smul_apply, hGd, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have hin : tsupport θ ⊆ {x | ∀ i, |x i - c i| ≤ R - ρ / 4} := by
    refine closure_minimal (fun x hx i ↦ hsupp _ fun h ↦ hx ?_) ?_
    · exact Finset.prod_eq_zero (Finset.mem_univ i) h
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  refine ⟨θ, hθ, ?_, hin.trans fun x hx i ↦ (hx i).trans_lt (by linarith only [hρ]), ?_, fun a ↦ ?_,
    fun x hx ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c R)
      ((subset_tsupport θ).trans (hin.trans fun x hx ↦ ?_))
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hR.le).2 fun i ↦ (hx i).trans (by linarith only [hρ])
  · refine (HasSize.prod Finset.univ fun i _ ↦ hGs i).mono le_rfl ?_
    rw [Finset.card_univ, Fintype.card_fin, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h₁ := mul_nonneg hd₀ (mul_nonneg hK₀ (sub_nonneg.2 hK))
    nlinarith only [sq_nonneg K, h₁]
  · have h := (hG's a).mul (HasSize.prod (Finset.univ.erase a) fun i _ ↦ hGs i)
    simp only [hθd]
    have hcard : ((Finset.univ.erase a).card : ℝ) ≤ d := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hdK : K ≤ (d + 1) * K ^ 2 := by
      have h₁ : (0 : ℝ) ≤ d * K ^ 2 := by positivity
      nlinarith only [hK, h₁]
    refine h.mono ?_ ?_
    · rw [mul_one]; exact div_le_div_of_nonneg_right hdK hρ.le
    · calc
        _ ≤ K / ρ * (d * (K / ρ)) + K / ρ ^ 2 * 1 := by gcongr
        _ = (d * K ^ 2 + K) / ρ ^ 2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hK]) (by positivity)
  · have h1 : θ x = 1 := Finset.prod_eq_one fun i _ ↦ hone _ (hx i)
    refine ⟨h1, fun a ↦ ?_⟩
    have hmax : IsLocalMax θ x := Filter.Eventually.of_forall fun y ↦ by
      rw [h1]
      exact Finset.prod_le_one₀ (fun i _ ↦ (hg₀ _).1) fun i _ ↦ (hg₀ _).2
    rw [hmax.fderiv_eq_zero]
    rfl

end QuenchedIntermittency
