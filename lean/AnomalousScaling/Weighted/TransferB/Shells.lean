module

public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Root.Near.Family
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The shells between a child and its parent

AZ `sections/08-weighted.tex:439,443,445`: the sum `𝔰 = ∑_k 3^{-γk} ‖j_k‖_{L^∞(G)}` over the
scales of a band, here with the shell size `M_k(G)` of `e.root.shell` as `k`-th term; its moments,
the bound it gives for the average of the band over `G`, and the measurability of `M_k(G)` and of
`ζ_k(w)` for σ-algebras which see the shell only on an open set.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-! ### Measurability from the values of a shell on an open set -/

private theorem transferB_measurable_comp {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →ₗ[ℝ] (ι → ℝ))
    (hL : Function.Injective L) {f : Ω → E} (hf : ∀ i, Measurable fun ω ↦ L (f ω) i)
    {Φ : E → ℝ} (hΦ : Continuous Φ) : Measurable fun ω ↦ Φ (f ω) := by
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  have h : (fun ω ↦ Φ (f ω)) = (fun v ↦ Φ (g v)) ∘ fun ω ↦ L (f ω) := funext fun ω ↦
    congrArg Φ (LinearMap.congr_fun hg (f ω)).symm
  rw [h]
  exact (hΦ.comp g.continuous_of_finiteDimensional).measurable.comp (Measurable.of_eval hf)

private theorem transferB_measurable_lineDeriv {Ω : Type*} [MeasurableSpace Ω] {U : Set (Vec d)}
    (hU : IsOpen U) {f D : Ω → Vec d → ℝ} {x v : Vec d} (hx : x ∈ U)
    (hD : ∀ ω, HasLineDerivAt ℝ (f ω) (D ω x) x v)
    (hf : ∀ y ∈ U, Measurable fun ω ↦ f ω y) : Measurable fun ω ↦ D ω x := by
  have hc : Filter.Tendsto (fun n : ℕ ↦ x + (1 / ((n : ℝ) + 1)) • v) Filter.atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v).const_add x
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hc.eventually (hU.mem_nhds hx))
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ (1 / (((n + N : ℕ) : ℝ) + 1))⁻¹ *
      (f ω (x + (1 / (((n + N : ℕ) : ℝ) + 1)) • v) - f ω x))
    (fun n ↦ Measurable.const_mul ((hf _ (hN _ (Nat.le_add_left _ _))).sub (hf x hx)) _)
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (((n + N : ℕ) : ℝ) + 1)) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (Filter.tendsto_add_atTop_nat N), Filter.Eventually.of_forall fun n ↦
        (one_div_pos.2 (Nat.cast_add_one_pos _)).ne'⟩
  exact (hD ω).tendsto_slope_zero.comp h0

/-- If the values of a shell field on an open set `U` are measurable, so are the norms of the
shell field and of its two derivatives at the points of `U`. -/
private theorem transferB_measurable_norms {Ω : Type*} [MeasurableSpace Ω] {U : Set (Vec d)}
    (hU : IsOpen U) {j : Ω → ShellField d}
    (hj : ∀ x ∈ U, ∀ a b, Measurable fun ω ↦ j ω x a b) {x : Vec d} (hx : x ∈ U) :
    Measurable (fun ω ↦ matrixOperatorNorm (j ω x)) ∧
      Measurable (fun ω ↦ matrixDerivativeNorm (ShellField.deriv (j ω) x)) ∧
      Measurable (fun ω ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (j ω) x)) := by
  let ev (a b : Fin d) : Mat d →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)
  have h1 : ∀ y ∈ U, ∀ (v : Vec d) a b,
      Measurable fun ω ↦ ShellField.deriv (j ω) y v a b := fun y hy v a b ↦ by
    refine transferB_measurable_lineDeriv hU (f := fun ω z ↦ j ω z a b)
      (D := fun ω z ↦ ShellField.deriv (j ω) z v a b) hy (v := v) (fun ω ↦ ?_)
      fun z hz ↦ hj z hz a b
    exact ((ev a b).hasFDerivAt.comp y (ShellField.hasFDerivAt (j ω) y)).hasLineDerivAt v
  have h2 : ∀ (v u : Vec d) a b,
      Measurable fun ω ↦ ShellField.secondDeriv (j ω) x u v a b := fun v u a b ↦ by
    refine transferB_measurable_lineDeriv hU (f := fun ω z ↦ ShellField.deriv (j ω) z v a b)
      (D := fun ω z ↦ ShellField.secondDeriv (j ω) z u v a b) hx (v := u) (fun ω ↦ ?_)
      fun z hz ↦ h1 z hz v a b
    exact (((ev a b).comp (ContinuousLinearMap.apply ℝ (Mat d) v)).hasFDerivAt.comp x
      ((j ω).deriv_hasFDerivAt x)).hasLineDerivAt u
  have h0 : Measurable fun ω ↦ j ω x :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hj x hx a b
  refine ⟨continuous_matrixOperatorNorm.measurable.comp h0, ?_, ?_⟩
  · let L : MatrixDerivative d →ₗ[ℝ] (Fin d × Fin d × Fin d → ℝ) :=
      { toFun := fun D q ↦ D (Pi.single q.1 1) q.2.1 q.2.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hL : Function.Injective L := fun D E h ↦ by
      refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin d)).ext fun i ↦ ?_)
      rw [Pi.basisFun_apply]
      ext a b
      exact congrFun h (i, a, b)
    exact transferB_measurable_comp L hL (fun q ↦ h1 x hx _ _ _) matrixDerivativeNorm_continuous
  · let L : (Vec d →L[ℝ] MatrixDerivative d) →ₗ[ℝ] (Fin d × Fin d × Fin d × Fin d → ℝ) :=
      { toFun := fun D q ↦ D (Pi.single q.1 1) (Pi.single q.2.1 1) q.2.2.1 q.2.2.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hL : Function.Injective L := fun D E h ↦ by
      refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin d)).ext fun i ↦ ?_)
      refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin d)).ext fun k ↦ ?_)
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      ext a b
      exact congrFun h (i, k, a, b)
    exact transferB_measurable_comp L hL (fun q ↦ h2 _ _ _ _) matrixSecondDerivativeNorm_continuous

private theorem transferB_measurable_biSup {Ω : Type*} [MeasurableSpace Ω] {S : Set (Vec d)}
    {f : Ω → Vec d → ℝ} (hc : ∀ ω, Continuous (f ω))
    (hm : ∀ x ∈ S, Measurable fun ω ↦ f ω x) :
    Measurable fun ω ↦ ⨆ x ∈ S, ENNReal.ofReal (f ω x) := by
  obtain ⟨t, htS, htc, htd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have h : (fun ω ↦ ⨆ x ∈ S, ENNReal.ofReal (f ω x)) =
      fun ω ↦ ⨆ x ∈ t, ENNReal.ofReal (f ω x) := funext fun ω ↦ by
    refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (biSup_mono htS)
    exact le_on_closure (f := fun x ↦ ENNReal.ofReal (f ω x))
      (g := fun _ ↦ ⨆ x ∈ t, ENNReal.ofReal (f ω x))
      (fun y hy ↦ le_iSup₂ (f := fun y (_ : y ∈ t) ↦ ENNReal.ofReal (f ω y)) y hy)
      (ENNReal.continuous_ofReal.comp (hc ω)).continuousOn continuousOn_const (htd hx)
  rw [h]
  exact .biSup t htc fun x hx ↦ ENNReal.measurable_ofReal.comp (hm x (htS hx))

/-- `M_k(S)`, `S` inside the open set `U`, is measurable for every `σ`-algebra which makes the
values of the shell on `U` measurable. -/
theorem measurable_shellSize_of_eval {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (k : ℤ)
    {S U : Set (Vec d)} (hU : IsOpen U) (hS : S ⊆ U) {j : Ω → ShellField d}
    (hj : ∀ x ∈ U, ∀ a b, Measurable fun ω ↦ j ω x a b) :
    Measurable fun ω ↦ shellSize γ k S (j ω) := by
  refine (transferB_measurable_biSup (fun ω ↦ AnomalousScaling.Root.rootContinuous_shellWeight k (j ω))
    fun x hx ↦ ?_).const_mul _
  obtain ⟨h0, h1, h2⟩ := transferB_measurable_norms hU hj (hS hx)
  exact (h0.add (h1.const_mul _)).add (h2.const_mul _)

/-- `ζ_k(w)` is measurable for every `σ`-algebra which makes the values of the shell on
`Ω_w` measurable. -/
theorem measurable_windowShellSize_of_eval {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) (k : ℤ)
    (w : Window d) (hU : IsOpen (w.nbhd (rhoC d + 3))) {j : Ω → ShellField d}
    (hj : ∀ x ∈ w.nbhd (rhoC d + 3), ∀ a b, Measurable fun ω ↦ j ω x a b) :
    Measurable fun ω ↦ windowShellSize γ k w (j ω) := by
  have key : ∀ f : Ω → Vec d → ℝ, (∀ ω, Continuous (f ω)) → (∀ ω x, 0 ≤ f ω x) →
      (∀ x ∈ w.nbhd (rhoC d + 3), Measurable fun ω ↦ f ω x) →
      Measurable fun ω ↦ sSup (f ω '' w.nbhd (rhoC d + 3)) := fun f hc h0 hm ↦ by
    have e : (fun ω ↦ sSup (f ω '' w.nbhd (rhoC d + 3))) =
        fun ω ↦ (⨆ x ∈ w.nbhd (rhoC d + 3), ENNReal.ofReal (f ω x)).toReal := funext fun ω ↦ by
      have hb := bddAbove_image_nbhd (hc ω) w (rhoC d + 3)
      have hs0 : 0 ≤ sSup (f ω '' w.nbhd (rhoC d + 3)) :=
        Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ h0 ω x
      have htop : ⨆ x ∈ w.nbhd (rhoC d + 3), ENNReal.ofReal (f ω x) ≤
          ENNReal.ofReal (sSup (f ω '' w.nbhd (rhoC d + 3))) := iSup₂_le fun x hx ↦
        ENNReal.ofReal_le_ofReal (le_csSup hb (Set.mem_image_of_mem _ hx))
      refine le_antisymm (Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_) ENNReal.toReal_nonneg)
        (ENNReal.toReal_le_of_le_ofReal hs0 htop)
      exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop)).1
        (le_iSup₂ (f := fun x (_ : x ∈ w.nbhd (rhoC d + 3)) ↦ ENNReal.ofReal (f ω x)) x hx)
    rw [e]
    exact (transferB_measurable_biSup hc hm).ennreal_toReal
  refine measurable_const.mul (((key _ (fun ω ↦ ?_) (fun _ _ ↦ matrixDerivativeNorm_nonneg _)
    fun x hx ↦ (transferB_measurable_norms hU hj hx).2.1).const_mul _).add
    ((key _ (fun ω ↦ ?_) (fun _ _ ↦ matrixSecondDerivativeNorm_nonneg _)
      fun x hx ↦ (transferB_measurable_norms hU hj hx).2.2).const_mul _))
  · exact matrixDerivativeNorm_continuous.comp (j ω).deriv.continuous
  · exact matrixSecondDerivativeNorm_continuous.comp (j ω).secondDeriv.continuous

/-! ### The sum `𝔰` -/

/-- `𝔰 = ∑_{k=c+1}^{l} M_k(G)`, which dominates `∑_k 3^{-γk} ‖j_k‖_{L^∞(G)}`. -/
@[expose] noncomputable def transferShellSum (γ : ℝ) (c l : ℤ) (G : Set (Vec d))
    (ω : ℤ → ShellField d) : ℝ :=
  ∑ k ∈ Finset.Ioc c l, (shellSize γ k G (ω k)).toReal

theorem transferShellSum_nonneg (γ : ℝ) (c l : ℤ) (G : Set (Vec d)) (ω : ℤ → ShellField d) :
    0 ≤ transferShellSum γ c l G ω :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- The size of a shell on a bounded set is finite. -/
theorem transferShellSize_ne_top (γ : ℝ) (k : ℤ) {G : Set (Vec d)}
    (hG : Bornology.IsBounded G) (j : ShellField d) : shellSize γ k G j ≠ ∞ := by
  obtain ⟨C, hC⟩ := hG.isCompact_closure.bddAbove_image
    (AnomalousScaling.Root.rootContinuous_shellWeight k j).continuousOn
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun x hx ↦ ?_))
  exact ENNReal.ofReal_le_ofReal (hC (Set.mem_image_of_mem _ (subset_closure hx)))

/-- `|(k_l - k_c)_G| ≤ ∑_{k=c+1}^l 3^{γk} M_k(G)`, in the entrywise norm. -/
theorem norm_volumeAverageMat_shellBand_le (γ : ℝ) {c l : ℤ} (hcl : c ≤ l) {G : Set (Vec d)}
    (hG : Bornology.IsBounded G) (hvol : 0 < (volume G).toReal)
    (ω : ℤ → ShellField d) {B : ℝ} (hB : ∀ k ∈ Finset.Ioc c l, (3 : ℝ) ^ (γ * (k : ℝ)) ≤ B) :
    ‖volumeAverageMat G (shellBand ω c l)‖ ≤ B * transferShellSum γ c l G ω := by
  have hB0 : 0 ≤ B * transferShellSum γ c l G ω := by
    rcases hcl.eq_or_lt with h | h
    · simp [transferShellSum, h]
    · exact mul_nonneg ((Real.rpow_nonneg zero_le_three _).trans
        (hB l (Finset.mem_Ioc.2 ⟨h, le_rfl⟩))) (transferShellSum_nonneg ..)
  have hpt : ∀ x ∈ G, ‖shellBand ω c l x‖ ≤ B * transferShellSum γ c l G ω := by
    intro x hx
    rcases shellBand_eq_sum ω hcl with ⟨-, h⟩ | h
    swap
    · rw [h x, norm_zero]
      exact hB0
    rw [h x, transferShellSum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (γ * (k : ℝ)) := Real.rpow_pos_of_pos three_pos _
    have hw : shellWeight k (ω k) x ≤
        (3 : ℝ) ^ (γ * (k : ℝ)) * (shellSize γ k G (ω k)).toReal := by
      have hle : ENNReal.ofReal ((3 : ℝ) ^ (-(γ * (k : ℝ)))) *
          ENNReal.ofReal (shellWeight k (ω k) x) ≤ shellSize γ k G (ω k) :=
        mul_le_mul_right (le_iSup₂ (f := fun y (_ : y ∈ G) ↦
          ENNReal.ofReal (shellWeight k (ω k) y)) x hx) _
      have hw0 : 0 ≤ shellWeight k (ω k) x :=
        add_nonneg (add_nonneg (matrixOperatorNorm_nonneg _) (mul_nonneg
          (zpow_nonneg zero_le_three _) (matrixDerivativeNorm_nonneg _)))
          (mul_nonneg (zpow_nonneg zero_le_three _) (matrixSecondDerivativeNorm_nonneg _))
      have h := ENNReal.toReal_mono (transferShellSize_ne_top γ k hG (ω k)) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _),
        ENNReal.toReal_ofReal hw0, Real.rpow_neg zero_le_three, inv_mul_le_iff₀ h3] at h
      exact h
    have hop : ‖ω k x‖ ≤ shellWeight k (ω k) x := by
      refine (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans ?_
      refine le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg
        (zpow_nonneg zero_le_three _) (matrixDerivativeNorm_nonneg _)))
        (mul_nonneg (zpow_nonneg zero_le_three _) (matrixSecondDerivativeNorm_nonneg _))
    exact hop.trans (hw.trans (mul_le_mul_of_nonneg_right (hB k hk) ENNReal.toReal_nonneg))
  refine (Matrix.norm_le_iff hB0).2 fun a b ↦ ?_
  change ‖(volume G).toReal⁻¹ * ∫ x in G, shellBand ω c l x a b‖ ≤ _
  have hint := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := G)
    (f := fun x ↦ shellBand ω c l x a b) hG.measure_lt_top fun x hx ↦
      (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hpt x hx)
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hvol.le), inv_mul_le_iff₀ hvol, mul_comm]
  exact hint

/-- A rotated cube of scale `j ≤ k + c_G` is covered by `n(d)` cubes of scale `k`. -/
private theorem transferB_cover (d : ℕ) :
    ∃ n : ℕ, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (y : Vec d) (j k : ℤ), j ≤ k + cG d →
      ∃ z : Fin n → Vec d, rotCube R y j ⊆ ⋃ i, closure (cube (z i) k) := by
  set r : ℝ := Real.sqrt d * (3 : ℝ) ^ cG d with hr
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : Vec d) r).totallyBounded (1 / 2) (by norm_num)
  classical
  let : Fintype s := hs.fintype
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun R hR y j k hjk ↦ ?_⟩
  set q : ℝ := (3 : ℝ) ^ k with hq
  have hq0 : 0 < q := zpow_pos three_pos _
  refine ⟨fun i ↦ matVecMul R y + q • (e i : Vec d), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h3j : (3 : ℝ) ^ j ≤ q * (3 : ℝ) ^ cG d := by
    rw [hq, ← zpow_natCast (3 : ℝ) (cG d), ← zpow_add₀ three_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) hjk
  have hdist : ‖matVecMul R u - matVecMul R y‖ ≤ q * r := by
    rw [show matVecMul R u - matVecMul R y = matVecMul R (u - y) from
      (Matrix.mulVec_sub _ _ _).symm]
    refine (norm_vec_le_vecNorm _).trans ?_
    rw [vecNorm_matVecMul_orthogonal hR]
    have hc : ∀ i, |(u - y) i| ≤ q * (3 : ℝ) ^ cG d := fun i ↦ by
      rw [Pi.sub_apply]
      exact ((rootNear_mem_cube_iff.1 hu i).le.trans
        (half_le_self (zpow_nonneg zero_le_three _))).trans h3j
    refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg hq0.le (by positivity))).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, hr, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc vecNormSq (u - y) = ∑ i, |(u - y) i| ^ 2 := by
          change ∑ i, (u - y) i * (u - y) i = _
          exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, pow_two]
      _ ≤ ∑ _i : Fin d, (q * (3 : ℝ) ^ cG d) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      _ = q ^ 2 * (d * ((3 : ℝ) ^ cG d) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hscaled : q⁻¹ • (matVecMul R u - matVecMul R y) ∈ Metric.closedBall (0 : Vec d) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hq0.le), inv_mul_le_iff₀ hq0]
    exact hdist
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 (hcov hscaled)
  obtain ⟨hzs, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hzs⟩
  refine Set.mem_iUnion.2 ⟨i, subset_closure ?_⟩
  rw [mem_cube_iff_norm_sub_lt]
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have he : matVecMul R u - (matVecMul R y + q • (e i : Vec d)) =
      q • (q⁻¹ • (matVecMul R u - matVecMul R y) - z) := by
    rw [hi, smul_sub, smul_inv_smul₀ hq0.ne', sub_add_eq_sub_sub]
  rw [he, norm_smul, Real.norm_of_nonneg hq0.le]
  simpa only [hq, div_eq_mul_inv, one_div, one_mul] using mul_lt_mul_of_pos_left hb hq0

/-- `‖𝔰‖_{L^q} ≤ C (l - c) √q` for a rotated cube `G` of scale `j ≤ c + 1 + c_G`. -/
theorem eLpNorm_transferShellSum_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d), ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ (y : Vec d) (j c l : ℤ), j ≤ c + 1 + cG d → c ≤ l → ∀ q : ℝ, 1 ≤ q →
        AEStronglyMeasurable (transferShellSum M.gamma c l (rotCube R y j)) M.P.toMeasure ∧
        eLpNorm (transferShellSum M.gamma c l (rotCube R y j)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * ((l : ℝ) - c) * Real.sqrt q) := by
  obtain ⟨n, hn⟩ := transferB_cover d
  obtain ⟨C, hC, h⟩ := eLpNorm_shellSize_le
  set L := Real.sqrt (Real.log (1 + n)) with hL
  refine ⟨C * (1 + L), mul_pos (zero_lt_one.trans_le hC)
    (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)),
    fun M R hR y j c l hj hcl q hq ↦ ?_⟩
  set f : ℤ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    (shellSize M.gamma k (rotCube R y j) (ω k)).toReal with hf
  have hm : ∀ k, Measurable fun ω : ℤ → ShellField d ↦
      shellSize M.gamma k (rotCube R y j) (ω k) := fun k ↦
    (measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  have hfm : ∀ k, AEStronglyMeasurable (f k) M.P.toMeasure := fun k ↦
    (hm k).ennreal_toReal.aestronglyMeasurable
  have hsum : transferShellSum M.gamma c l (rotCube R y j) = ∑ k ∈ Finset.Ioc c l, f k :=
    funext fun ω ↦ by rw [Finset.sum_apply]; rfl
  rw [hsum]
  refine ⟨Finset.aestronglyMeasurable_sum _ fun k _ ↦ hfm k, ?_⟩
  have hq1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hsq : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 hq
  have hk : ∀ k ∈ Finset.Ioc c l, eLpNorm (f k) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C * (1 + L) * Real.sqrt q) := by
    intro k hk
    have hck := (Finset.mem_Ioc.1 hk).1
    obtain ⟨z, hz⟩ := hn R hR y j k (by lia)
    refine le_trans (eLpNorm_mono_enorm_ae (hfm k) (Filter.Eventually.of_forall fun ω ↦ ?_))
      ((h d M k _ n z hz q hq).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
      exact ENNReal.ofReal_toReal_le
    · rw [← hL, mul_assoc, add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) hsq)) (zero_le_one.trans hC)
  refine (eLpNorm_sum_le hq1).trans ((Finset.sum_le_sum hk).trans_eq ?_)
  have hcard : (((l - c).toNat : ℕ) : ℝ) = (l : ℝ) - c := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hcl)
  rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcard]
  congr 1
  ring

end AnomalousScaling.Weighted
