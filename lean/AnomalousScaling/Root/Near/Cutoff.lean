module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Root.Near.Radius
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The radius of a difference of cutoffs `k_L - k_m`, `L, m ≥ c`

AZ `sections/07-root.tex:274-275`: the field `k_L - k_m = a_L - a_m` involves only shells of
scales above `c`; it is a `W^{2,∞}` skew field, its radius is `𝒰_V`-measurable, and
`‖r_V(k_L - k_m)‖_{L^q} ≤ C √q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- `k_L - k_m` is zero on the exceptional set and `±` a finite sum of shells off it. -/
private theorem rootNear_cutoffDiff (ν : ℝ) (L m : ℤ) (ω : ℤ → ShellField d) :
    let K : Vec d → Mat d := fun x ↦ coeffField ν L ω x - coeffField ν m ω x
    let S : Vec d → Mat d := fun x ↦ ∑ k ∈ Finset.Ioc (min L m) (max L m), ω k x
    (Cutoff.LowerTailGood ω ∧ (K = S ∨ K = -S)) ∨
      (¬ Cutoff.LowerTailGood ω ∧ K = fun _ ↦ 0) := by
  intro K S
  classical
  by_cases h : Cutoff.LowerTailGood ω
  swap
  · refine Or.inr ⟨h, funext fun x ↦ ?_⟩
    simp only [K, coeffField, dite_eq_right h, sub_self]
  refine Or.inl ⟨h, ?_⟩
  have key : ∀ a b : ℤ, a ≤ b → ∀ x, coeffField ν b ω x - coeffField ν a ω x =
      ∑ k ∈ Finset.Ioc a b, ω k x := by
    intro a b hab x
    have h1 := congrArg (fun f : RegCoeffField d ↦ f x)
      (Cutoff.cutoff_add_finiteShellIncrement ⟨ω, h⟩ hab)
    ext i j
    have h2 : Cutoff.cutoff a ⟨ω, h⟩ x i j + Cutoff.finiteShellIncrement ω a b x i j =
        Cutoff.cutoff b ⟨ω, h⟩ x i j := congrFun (congrFun h1 i) j
    rw [Cutoff.finiteShellIncrement_apply_entry] at h2
    simp only [coeffField, dite_eq_left h, Cutoff.coefficientCutoff_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.sum_apply]
    linarith only [h2]
  rcases le_total m L with hml | hlm
  · refine Or.inl (funext fun x ↦ ?_)
    simp only [K, S, min_eq_right hml, max_eq_left hml]
    exact key m L hml x
  · refine Or.inr (funext fun x ↦ ?_)
    simp only [K, S, Pi.neg_apply, min_eq_left hlm, max_eq_right hlm]
    rw [← key L m hlm x, neg_sub]

/-- `k_L - k_m` is a skew field of class `W^{2,∞}` on bounded convex sets. -/
theorem rootNear_isSkewW2Infty (ν : ℝ) (L m : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)}
    (hU : Convex ℝ U) (hb : Bornology.IsBounded U) :
    IsSkewW2Infty U fun x ↦ coeffField ν L ω x - coeffField ν m ω x := by
  refine ⟨fun x _ ↦ ?_, ?_⟩
  · ext i j
    have h1 := coeffField_add_swap ν L ω x i j
    have h2 := coeffField_add_swap ν m ω x i j
    change coeffField ν L ω x j i - coeffField ν m ω x j i =
      -(coeffField ν L ω x i j - coeffField ν m ω x i j)
    linarith only [h1, h2]
  set I := Finset.Ioc (min L m) (max L m)
  have hS : ∀ x : Vec d, HasFDerivAt (fun x ↦ ∑ k ∈ I, ω k x)
      (∑ k ∈ I, ShellField.deriv (ω k) x) x := fun x ↦
    HasFDerivAt.fun_sum fun k _ ↦ ShellField.hasFDerivAt (ω k) x
  have hD : fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) = fun x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x :=
    funext fun x ↦ (hS x).fderiv
  have hLip : ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x)) U := by
    rw [hD]
    have hc : ContDiff ℝ 1 fun x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x :=
      ContDiff.sum fun k _ ↦ ShellField.contDiff_deriv (ω k)
    obtain ⟨C, hC⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero hU.closure
      hb.isCompact_closure
    exact ⟨C, hC.mono subset_closure⟩
  rcases rootNear_cutoffDiff ν L m ω with ⟨-, h | h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact ⟨fun x _ ↦ (hS x).differentiableAt, hLip⟩
  · refine ⟨fun x _ ↦ (hS x).differentiableAt.neg, ?_⟩
    obtain ⟨C, hC⟩ := hLip
    have hneg : fderiv ℝ (-fun x ↦ ∑ k ∈ I, ω k x) =
        fun x ↦ -fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) x := funext fun x ↦ fderiv_neg
    exact ⟨C, hneg ▸ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
      (dist_neg_neg _ _).trans_le (hC.dist_le_mul x hx y hy)⟩
  · refine ⟨fun x _ ↦ differentiableAt_const _, 0, ?_⟩
    have h0 : fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d)) = fun _ ↦ 0 :=
      funext fun x ↦ fderiv_const_apply _
    rw [h0]
    exact (LipschitzWith.const _).lipschitzOnWith

/-! ### Measurability -/

private theorem rootNear_exists_countable_iSup {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] (U : Set X) :
    ∃ D : Set X, D.Countable ∧ ∀ f : X → ℝ≥0∞, LowerSemicontinuous f →
      ⨆ x ∈ U, f x = ⨆ x ∈ D, f x := by
  obtain ⟨D, hDU, hD, hUD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  refine ⟨D, hD, fun f hf ↦ le_antisymm (iSup₂_le fun x hx ↦ ?_) (biSup_mono hDU)⟩
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.1 (hUD hx) _ (hf x a ha)
  exact lt_of_lt_of_le hy (le_iSup₂ (f := fun x (_ : x ∈ D) ↦ f x) y hyD)

/-- The radius of a finite sum of shells is measurable for every `σ`-algebra which makes these
shells measurable. -/
private theorem rootNear_measurable_radius_shellSum {mΩ : MeasurableSpace (ℤ → ShellField d)}
    (V : Window d) (γ : ℝ) (I : Finset ℤ)
    (hI : ∀ k ∈ I, Measurable fun ω : ℤ → ShellField d ↦ ω k) :
    Measurable fun ω : ℤ → ShellField d ↦ V.radius γ (fun x ↦ ∑ k ∈ I, ω k x) := by
  let : MeasurableSpace (Vec d →L[ℝ] Mat d) := borel _
  have : BorelSpace (Vec d →L[ℝ] Mat d) := ⟨rfl⟩
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Vec d →L[ℝ] Mat d) := (ContinuousLinearEquiv.piRing
    (𝕜 := ℝ) (E := Mat d) (Fin d)).toHomeomorph.secondCountableTopology
  set D : (ℤ → ShellField d) → Vec d → Vec d →L[ℝ] Mat d :=
    fun ω x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x with hDdef
  have hD : ∀ ω : ℤ → ShellField d, fderiv ℝ (fun x ↦ ∑ k ∈ I, ω k x) = D ω := fun ω ↦
    funext fun x ↦ (HasFDerivAt.fun_sum fun k _ ↦ ShellField.hasFDerivAt (ω k) x).fderiv
  have hDm : ∀ x : Vec d, Measurable fun ω ↦ D ω x := fun x ↦
    Finset.measurable_fun_sum _ fun k hk ↦
      (ShellField.continuous_eval_deriv x).measurable.comp (hI k hk)
  have hDc : ∀ ω, Continuous (D ω) := fun ω ↦
    continuous_finsetSum _ fun k _ ↦ (ShellField.deriv (ω k)).continuous
  set U := V.nbhd (rhoC d + 3)
  set g : (ℤ → ShellField d) → Vec d × Vec d → ℝ≥0∞ := fun ω p ↦
    ENNReal.ofReal (matrixDerivativeNorm (D ω p.1 - D ω p.2) / vecNorm (p.1 - p.2)) with hg
  have hlsc : ∀ ω, LowerSemicontinuous (g ω) := by
    intro ω p a ha
    rcases eq_or_ne p.1 p.2 with he | he
    · have h0 : g ω p = 0 := by
        have : vecNorm (p.1 - p.2) = 0 := by simp [he, vecNorm]
        simp only [hg, this, div_zero, ENNReal.ofReal_zero]
      rw [h0] at ha
      exact absurd ha not_lt_zero
    have hne : vecNorm (p.1 - p.2) ≠ 0 :=
      ((norm_pos_iff.2 (sub_ne_zero.2 he)).trans_le (norm_vec_le_vecNorm _)).ne'
    have hc : ContinuousAt (g ω) p := by
      refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.div ?_ ?_ hne)
      · exact (matrixDerivativeNorm_continuous.comp
          (((hDc ω).comp continuous_fst).sub ((hDc ω).comp continuous_snd))).continuousAt
      · exact (rootNear_continuous_vecNorm.comp (continuous_fst.sub continuous_snd)).continuousAt
    exact hc.eventually_const_lt ha
  obtain ⟨D₁, hD₁, h₁⟩ := rootNear_exists_countable_iSup U
  obtain ⟨D₂, hD₂, h₂⟩ := rootNear_exists_countable_iSup (U ×ˢ U)
  have heq : (fun ω : ℤ → ShellField d ↦ V.radius γ (fun x ↦ ∑ k ∈ I, ω k x)) = fun ω ↦
      ENNReal.ofReal ((3 : ℝ) ^ (-γ * (V.scale : ℝ))) *
        (ENNReal.ofReal ((3 : ℝ) ^ V.scale) *
            (⨆ x ∈ D₁, ENNReal.ofReal (matrixDerivativeNorm (D ω x))) +
          ENNReal.ofReal ((3 : ℝ) ^ (2 * V.scale)) * ⨆ p ∈ D₂, g ω p) := by
    funext ω
    rw [← h₁ (fun x ↦ ENNReal.ofReal (matrixDerivativeNorm (D ω x)))
      (ENNReal.continuous_ofReal.comp
        (matrixDerivativeNorm_continuous.comp (hDc ω))).lowerSemicontinuous,
      ← h₂ (g ω) (hlsc ω), biSup_prod, Window.radius, hD]
  rw [heq]
  refine measurable_const.mul ((measurable_const.mul ?_).add (measurable_const.mul ?_))
  · exact Measurable.biSup D₁ hD₁ fun x _ ↦
      (matrixDerivativeNorm_continuous.measurable.comp (hDm x)).ennreal_ofReal
  · refine Measurable.biSup D₂ hD₂ fun p _ ↦ Measurable.ennreal_ofReal (Measurable.div_const ?_ _)
    exact matrixDerivativeNorm_continuous.measurable.comp ((hDm p.1).sub (hDm p.2))

private theorem rootNear_radius_cutoffDiff (V : Window d) (γ ν : ℝ) (L m : ℤ)
    (ω : ℤ → ShellField d) [Decidable (Cutoff.LowerTailGood ω)] :
    V.radius γ (fun x ↦ coeffField ν L ω x - coeffField ν m ω x) =
      if Cutoff.LowerTailGood ω then
        V.radius γ (fun x ↦ ∑ k ∈ Finset.Ioc (min L m) (max L m), ω k x) else 0 := by
  rcases rootNear_cutoffDiff ν L m ω with ⟨hg, h | h⟩ | ⟨hg, h⟩
  · rw [ite_eq_left hg, h]
  · rw [ite_eq_left hg, h, rootNear_radius_neg]
  · rw [ite_eq_right hg, h, rootNear_radius_const]

/-- `r_V(k_L - k_m)`, `L, m ≥ c`, is `𝒰_V`-measurable. -/
theorem rootNear_measurable_radius (M : ABKModel d) (V : Window d) (γ ν : ℝ) {L m : ℤ}
    (hL : V.scale ≤ L) (hm : V.scale ≤ m) :
    Measurable[outsideSigma M V] fun ω ↦
      V.radius γ (fun x ↦ coeffField ν L ω x - coeffField ν m ω x) := by
  classical
  simp only [rootNear_radius_cutoffDiff V γ ν L m]
  have hgood : MeasurableSet[outsideSigma M V] {ω | Cutoff.LowerTailGood ω} :=
    (le_sup_left : sigmaGT M V.scale ≤ outsideSigma M V) _
      ((le_sup_right : _ ≤ sigmaGT M V.scale) _
        (MeasurableSpace.measurableSet_generateFrom
          (s := {s | M.P.toMeasure s = 0}) (t := {ω | Cutoff.LowerTailGood ω}ᶜ)
          (ae_iff.1 (Cutoff.ae_lowerTailGood M))).of_compl)
  refine Measurable.ite hgood (rootNear_measurable_radius_shellSum V γ _ fun k hk ↦ ?_)
    measurable_const
  have hk' : V.scale < k := (le_min hL hm).trans_lt (Finset.mem_Ioc.1 hk).1
  refine measurable_iff_comap_le.2 (le_trans (le_trans ?_ le_sup_left) le_sup_left)
  exact le_iSup_of_le k (le_iSup_of_le hk' le_rfl)

/-! ### Moments -/

/-- `N_{ρ_c+3}(V)` is covered by `n(d)` cubes of each scale `k ≥ c`. -/
private theorem rootNear_exists_cover (d : ℕ) [NeZero d] :
    ∃ n : ℕ, ∀ V : Window d, ∃ z : Fin n → Vec d, ∀ k, V.scale ≤ k →
      V.nbhd (rhoC d + 3) ⊆ ⋃ i, closure (cube (z i) k) := by
  set R : ℝ := (2 * (rhoC d + 3) + 1) * Real.sqrt d with hR
  obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
  set Z : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N with hZ
  refine ⟨Z.card, fun V ↦ ?_⟩
  set p : Vec d := matVecMul (V.rot : Mat d) V.centre with hp
  have h3 : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
  refine ⟨fun i ↦ p + (3 : ℝ) ^ V.scale • fun a ↦ (((Z.equivFin.symm i).1 a : ℤ) : ℝ),
    fun k hk x hx ↦ ?_⟩
  have hrho : 0 < rhoC d + 3 := by
    unfold rhoC rho2
    positivity
  have hpU : p ∈ V.nbhd (rhoC d + 3) := by
    refine ⟨p, ⟨V.centre, rootNear_mem_cube_iff.2 fun i ↦ by simpa using half_pos h3, rfl⟩, ?_⟩
    have h0 : vecNorm (p - p) = 0 := by simp [vecNorm]
    rw [h0]
    exact mul_pos (mul_pos hrho (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d)))) h3
  set w : Fin d → ℤ := fun a ↦ round ((x a - p a) / (3 : ℝ) ^ V.scale) with hw
  have hxp : ∀ a, |(x a - p a) / (3 : ℝ) ^ V.scale| ≤ R := fun a ↦ by
    rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    exact ((norm_le_pi_norm (x - p) a).trans (norm_vec_le_vecNorm _)).trans
      (rootNear_vecNorm_sub_le_of_mem_nbhd V hx hpU)
  have hround := fun a ↦ abs_sub_round ((x a - p a) / (3 : ℝ) ^ V.scale)
  have hwZ : w ∈ Z := by
    refine Fintype.mem_piFinset.2 fun a ↦ Finset.mem_Icc.2 ?_
    have h1 := abs_le.1 (hxp a)
    have h2 := abs_le.1 (hround a)
    have h4 : -(N : ℝ) ≤ (w a : ℝ) ∧ (w a : ℝ) ≤ N := by
      simp only [hw]
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hN]
    exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  refine Set.mem_iUnion.2 ⟨Z.equivFin ⟨w, hwZ⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  set q : Vec d := p + (3 : ℝ) ^ V.scale • fun a ↦ (w a : ℝ) with hq
  have hxq : ∀ a, |x a - q a| ≤ (3 : ℝ) ^ k / 2 := fun a ↦ by
    have he : x a - q a =
        (3 : ℝ) ^ V.scale * ((x a - p a) / (3 : ℝ) ^ V.scale - (w a : ℝ)) := by
      simp only [hq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos h3]
    refine (mul_le_mul_of_nonneg_left (hround a) h3.le).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hk) zero_le_two
  have hlim : Tendsto (fun t : ℝ ↦ q + t • (x - q)) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous fun t : ℝ ↦ q + t • (x - q) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h := hc.tendsto 1
    rw [one_smul, add_sub_cancel] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine rootNear_mem_cube_iff.2 fun a ↦ ?_
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k / 2 := div_pos (zpow_pos three_pos _) two_pos
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Pi.sub_apply,
    abs_mul, abs_of_pos ht.1]
  exact (mul_le_mul_of_nonneg_left (hxq a) ht.1.le).trans_lt (mul_lt_of_lt_one_left h3k ht.2)

private theorem rootNear_sum_discount_le {γ : ℝ} (hγ : γ ≤ 1 / 4) (c : ℤ) (I : Finset ℤ)
    (hI : ∀ k ∈ I, c < k) :
    ∑ k ∈ I, (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - c))) ≤ 1 := by
  set n : ℤ → ℕ := fun k ↦ (k - c - 1).toNat with hn
  have hinj : Set.InjOn n I := fun a ha b hb h ↦ by
    have h1 := hI a ha
    have h2 := hI b hb
    simp only [hn] at h
    lia
  have h34 : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three,
      show -(3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_three, Real.rpow_natCast]
    norm_num
  have hle : ∀ k ∈ I, (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - c))) ≤ 1 / 2 * (1 / 2) ^ n k := by
    intro k hk
    have h1 := hI k hk
    have hcast : ((n k + 1 : ℕ) : ℝ) = (k : ℝ) - c := by
      have : ((n k + 1 : ℕ) : ℤ) = k - c := by
        simp only [hn]
        lia
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (k : ℝ) - c := by
      rw [← hcast]
      exact Nat.cast_nonneg _
    rw [← pow_succ']
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) h34 _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three, hcast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ 1 - γ by linarith only [hγ]) h0
    linarith only [this]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_image (f := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) hinj]
  have h2 : ∑ m ∈ I.image n, (1 / 2 : ℝ) ^ m ≤ 2 :=
    (summable_geometric_two.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq tsum_geometric_two
  linarith only [h2]

/-- `‖r_V(k_L - k_m)‖_{L^q} ≤ C(d) √q` for `L, m ≥ c` and `q ≥ 1`; the radius is measurable for
the law. -/
theorem rootNear_eLpNorm_radius_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (V : Window d) (ν : ℝ) (L m : ℤ), V.scale ≤ L →
      V.scale ≤ m → ∀ q : ℝ, 1 ≤ q →
        AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦
            V.radius M.gamma (fun x ↦ coeffField ν L ω x - coeffField ν m ω x))
          M.P.toMeasure ∧
        eLpNorm (fun ω : ℤ → ShellField d ↦
            V.radius M.gamma (fun x ↦ coeffField ν L ω x - coeffField ν m ω x))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨Cs, hCs, hshell⟩ := eLpNorm_shellSize_le
  obtain ⟨n, hcover⟩ := rootNear_exists_cover d
  set A : ℝ := Cs * (1 + Real.sqrt (Real.log (1 + n))) with hA
  have hA0 : 0 < A := mul_pos (zero_lt_one.trans_le hCs)
    (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))
  refine ⟨2 * A, mul_pos two_pos hA0, fun M V ν L m hL hm q hq ↦ ?_⟩
  classical
  obtain ⟨z, hz⟩ := hcover V
  set I := Finset.Ioc (min L m) (max L m) with hIdef
  have hI : ∀ k ∈ I, V.scale < k := fun k hk ↦ (le_min hL hm).trans_lt (Finset.mem_Ioc.1 hk).1
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using hq
  set U := V.nbhd (rhoC d + 3)
  set a : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-((1 - M.gamma) * ((k : ℝ) - V.scale))) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ Real.rpow_nonneg zero_le_three _
  set X : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦ shellSize M.gamma k U (ω k) with hX
  have hXm : ∀ k, Measurable (X k) := fun k ↦
    (measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  set Y : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (a k) * X k ω with hY
  have hYm : ∀ k, Measurable (Y k) := fun k ↦ (hXm k).const_mul _
  have hae : AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦
      V.radius M.gamma (fun x ↦ coeffField ν L ω x - coeffField ν m ω x)) M.P.toMeasure := by
    refine ((rootNear_measurable_radius_shellSum V M.gamma I
      fun k _ ↦ measurable_pi_apply k).aemeasurable.congr ?_).aestronglyMeasurable
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    rw [rootNear_radius_cutoffDiff V M.gamma ν L m, ite_eq_left hω]
  refine ⟨hae, ?_⟩
  have hpoint : ∀ ω : ℤ → ShellField d,
      V.radius M.gamma (fun x ↦ coeffField ν L ω x - coeffField ν m ω x) ≤
        2 * (∑ k ∈ I, Y k) ω := by
    intro ω
    rw [rootNear_radius_cutoffDiff V M.gamma ν L m, Finset.sum_apply]
    split_ifs
    · exact rootNear_radius_shellSum_le V M.gamma hI ω
    · exact zero_le
  have hk : ∀ k ∈ I, eLpNorm (Y k) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (a k) * ENNReal.ofReal (A * Real.sqrt q) := by
    intro k hk
    have hXk : eLpNorm (X k) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (A * Real.sqrt q) := by
      refine (hshell d M k U n z (hz k (hI k hk).le) q hq).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hCs)
      have h1 := le_mul_of_one_le_right (Real.sqrt_nonneg (Real.log (1 + n)))
        (Real.one_le_sqrt.2 hq)
      linarith only [h1]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := ENNReal.ofReal (a k)) (g := X k) _
      (hYm k).aestronglyMeasurable (Eventually.of_forall fun ω ↦ le_rfl)).trans ?_
    exact mul_le_mul_right hXk _
  have h2 : eLpNorm (∑ k ∈ I, Y k) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (A * Real.sqrt q) := by
    refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum hk).trans ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ha0 k]
    refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
    exact rootNear_sum_discount_le M.shellPrefix.gamma_le_quarter V.scale I hI
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := 2) (g := ∑ k ∈ I, Y k) _ hae
    (Eventually.of_forall hpoint)).trans ?_
  refine (mul_le_mul_right h2 2).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact congrArg _ (by rw [hA]; ring)

end AnomalousScaling.Root
