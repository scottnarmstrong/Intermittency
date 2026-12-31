module

public import MatrixChaos.Separable.Restart.Chaos
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.SatisfiesK2_eq_zero_of_one_le_norm
public import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Independence of separable chaos bands

Disjoint time intervals and spatial separation at a common starting scale both give
zero increment cross covariances. Joint Gaussianity gives mutual independence,
which survives augmentation by null sets and passage to the Euler limits.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Separable

universe u

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem band_cov (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (a b c e : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    cov[fun ω => X b ω x i j - X a ω x i j, fun ω => X e ω y k l - X c ω y k l; P] =
      isoTensor d σS2 σΩ2 i j k l *
        (kernelK k₀ (min b e) x y - kernelK k₀ (min b c) x y -
          kernelK k₀ (min a e) x y + kernelK k₀ (min a c) x y) := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  have hm (u : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) (p q : Fin d) :
      MemLp (fun ω => X u ω z p q) 2 P := (((g.hasGaussianLaw_eval (u, z)).eval p).eval q).memLp_two
  have hc (u v : ℝ≥0) (z w : EuclideanSpace ℝ (Fin d)) (p q r s : Fin d) :
      cov[fun ω => X u ω z p q, fun ω => X v ω w r s; P] =
        isoTensor d σS2 σΩ2 p q r s * kernelK k₀ (min u v) z w := by
    rw [covariance_eq_sub (hm u z p q) (hm v w r s), hX.centred, zero_mul, sub_zero]
    exact hX.cov u v z w p q r s
  rw [covariance_fun_sub_fun_sub (hm b x i j) (hm a x i j) (hm e y k l) (hm c y k l)]
  simp only [hc, mul_add, mul_sub]

private theorem band_cov_zero_of_range (hk : Continuous k₀)
    {r u : ℝ≥0} (hru : r ≤ u) {x y : EuclideanSpace ℝ (Fin d)}
    (h : ∀ a : ℝ, (r : ℝ) ≤ a → k₀ (Real.exp a • (x - y)) = 0) :
    kernelK k₀ u x y = kernelK k₀ r x y := by
  let f (a : ℝ) := k₀ (Real.exp a • (x - y))
  have hf : Continuous f := hk.comp (Real.continuous_exp.smul continuous_const)
  have hz : (∫ a in (r : ℝ)..(u : ℝ), f a) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro a ha
    exact h a ((Set.uIcc_of_le (show (r : ℝ) ≤ u from hru)) ▸ ha).1
  change (∫ a in (0 : ℝ)..(u : ℝ), f a) = ∫ a in (0 : ℝ)..(r : ℝ), f a
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 r) (hf.intervalIntegrable r u), hz, add_zero]

omit [IsProbabilityMeasure P] in
private theorem iIndep_bandNoise_of_cov {ι : Type*} {I : ι → Type*}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (s : ι → ℝ≥0) (T : ι → Set ℝ≥0)
    (x : ∀ a, I a → EuclideanSpace ℝ (Fin d))
    (hcov : ∀ a b, a ≠ b → ∀ (u : T a) (v : T b)
      (i : I a) (j : I b) (p q k l : Fin d),
      cov[fun ω => X u ω (x a i) p q - X (s a) ω (x a i) p q,
        fun ω => X v ω (x b j) k l - X (s b) ω (x b j) k l; P] = 0) :
    let G (a : ι) := ⨆ u : T a, MeasurableSpace.comap
      (fun ω i => X u ω (x a i) - X (s a) ω (x a i)) inferInstance
    iIndep (fun a => G a ⊔ MeasurableSpace.generateFrom {S | MeasurableSet S ∧ P S = 0}) P := by
  intro G
  let J (a : ι) := T a × I a × Fin d × Fin d
  let f (a : ι) (p : J a) (ω : Ω) :=
    X p.1 ω (x a p.2.1) p.2.2.1 p.2.2.2 - X (s a) ω (x a p.2.1) p.2.2.1 p.2.2.2
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  have gf : IsGaussianProcess (fun p : (a : ι) × J a => f p.1 p.2) P := by
    classical
    refine g.of_isGaussianProcess fun p => ?_
    let u : ℝ≥0 × EuclideanSpace ℝ (Fin d) := (p.2.1, x p.1 p.2.2.1)
    let v : ℝ≥0 × EuclideanSpace ℝ (Fin d) := (s p.1, x p.1 p.2.2.1)
    let F : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {u, v}
    let L : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) p.2.2.2.2).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) p.2.2.2.1)
    exact ⟨F, L.comp (ContinuousLinearMap.proj ⟨u, by simp [F]⟩ -
      ContinuousLinearMap.proj ⟨v, by simp [F]⟩), fun _ => rfl⟩
  have h := gf.iIndepFun_of_covariance_eq_zero (fun a p => gf.aemeasurable ⟨a, p⟩)
    (fun a b hab p q => hcov a b hab p.1 q.1 p.2.1 q.2.1 p.2.2.1 p.2.2.2 q.2.2.1 q.2.2.2)
  have hind : iIndep (fun a => G a) P := by
    have hg := h.comp (fun a (g : J a → ℝ) (u : T a) (i : I a) =>
      Matrix.of fun p q => g (u, i, p, q)) (fun _ => Measurable.of_eval fun _ =>
        Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
          measurable_pi_apply _)
    rw [iIndepFun_iff_iIndep] at hg
    change iIndep (fun a => MeasurableSpace.comap
      (fun ω (u : T a) (i : I a) => X u ω (x a i) - X (s a) ω (x a i))
      inferInstance) P at hg
    simpa only [G, MeasurableSpace.comap_process_pi] using hg
  rw [iIndep_iff]
  intro A B hB
  classical
  have hrep (a : ι) : ∃ C, MeasurableSet[G a] C ∧
      (a ∈ A → B a =ᵐ[P] C) := by
    by_cases ha : a ∈ A
    · obtain ⟨C, hC, hEq⟩ := exists_measurableSet_ae_eq_of_sup_nullSets (hB a ha)
      exact ⟨C, hC, fun _ => hEq⟩
    · exact ⟨∅, (@MeasurableSet.empty Ω (G a)), fun h => (ha h).elim⟩
  choose C hC he using hrep
  have hh : P (⋂ a ∈ A, B a) = P (⋂ a ∈ A, C a) := by
    simpa only [Finset.mem_coe] using measure_congr (ae_eq_set_biInter A.countable_toSet he)
  rw [hh, hind.meas_biInter (fun a _ => hC a)]
  exact Finset.prod_congr rfl fun a ha => (measure_congr (he a ha)).symm

private theorem band_cov_before (hX : IsSepNoise P X σS2 σΩ2 k₀)
    {a b c e : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    cov[fun ω => X b ω x i j - X a ω x i j, fun ω => X e ω y k l - X c ω y k l; P] = 0 := by
  rw [band_cov hX]
  simp only [min_eq_left (hbc.trans hce), min_eq_left hbc,
    min_eq_left (hab.trans (hbc.trans hce)), min_eq_left (hab.trans hbc),
    sub_self, zero_sub, neg_add_cancel, mul_zero]

/-- Chaos fields from time bands ordered pairwise with no overlap except endpoints are mutually independent. -/
theorem iIndep_bands {ι : Type*} {I : ι → Type*}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) (s t : ι → ℝ≥0) (hst : ∀ a, s a ≤ t a) (x : ∀ a, I a → EuclideanSpace ℝ (Fin d))
    (hdisj : Pairwise fun a b => t a ≤ s b ∨ t b ≤ s a) :
    iIndepFun (fun a ω i => sepChaos (isSepNoise_restart hX (s a) hk₀.1) β (t a - s a)
      (Real.exp (s a : ℝ) • x a i) ω) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (iIndep_bandNoise_of_cov hX s (fun a => Set.Icc (s a) (t a)) x ?_)
    (fun a => (measurable_sepChaos_band hX hk₀ hk₀1 β (hst a) (x a)).comap_le)
  intro a b hab u v i j p q k l
  rcases hdisj hab with h | h
  · exact band_cov_before hX u.2.1 (u.2.2.trans h) v.2.1 _ _ _ _ _ _
  · rw [covariance_comm]
    exact band_cov_before hX v.2.1 (v.2.2.trans h) u.2.1 _ _ _ _ _ _

private theorem band_cov_spatial (hX : IsSepNoise P X σS2 σΩ2 k₀) (hd : 2 ≤ d) {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    {s u v : ℝ≥0} (hu : s ≤ u) (hv : s ≤ v)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : Real.exp (-(s : ℝ)) ≤ ‖x - y‖) (i j k l : Fin d) :
    cov[fun ω => X u ω x i j - X s ω x i j, fun ω => X v ω y k l - X s ω y k l; P] = 0 := by
  have hz (w : ℝ) (hw : (s : ℝ) ≤ w) :
      k₀ (Real.exp w • (x - y)) = 0 := by
    refine SatisfiesK2.eq_zero_of_one_le_norm hd hk₀ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
    calc
      1 = Real.exp (s : ℝ) * Real.exp (-(s : ℝ)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp w * ‖x - y‖ :=
        mul_le_mul (Real.exp_le_exp.mpr hw) hxy (Real.exp_pos _).le (Real.exp_pos _).le
  rw [band_cov hX, min_eq_right hu, min_eq_left hv, min_self,
    band_cov_zero_of_range (SatisfiesK2.satisfiesK1 hd hk₀).1 (le_min hu hv) hz]
  simp only [sub_self, zero_sub, neg_add_cancel, mul_zero]


omit [IsProbabilityMeasure P] in
private theorem augmentedPast_le_initialBand {J : Type*} (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (s : ℝ≥0) (z : J → EuclideanSpace ℝ (Fin d)) (hz : Function.Surjective z) :
    augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s ≤
      sepBandNoise X 0 s z ⊔
      MeasurableSpace.generateFrom {S | MeasurableSet S ∧ P S = 0} := by
  let G := sepBandNoise X 0 s z
  let N := MeasurableSpace.generateFrom {S | @MeasurableSet Ω mΩ S ∧ P S = 0}
  let _ : MeasurableSpace Ω := mΩ
  let _ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hG : G ≤ mΩ := by
    refine iSup_le fun u => ?_
    have hm : @Measurable Ω (J → Matrix (Fin d) (Fin d) ℝ) mΩ _
        (fun ω j => X u ω (z j) - X 0 ω (z j)) :=
      Measurable.of_eval fun j => (hX.measurable u (z j)).sub (hX.measurable 0 (z j))
    exact hm.comap_le
  change (_ ⊔ N) ≤ G ⊔ N
  refine sup_le (iSup₂_le fun u hu => ?_) le_sup_right
  have hZ : Measurable[G] (fun ω j => X u ω (z j) - X 0 ω (z j)) :=
    Measurable.of_comap_le (le_iSup (fun v : Set.Icc (0 : ℝ≥0) s =>
      MeasurableSpace.comap (fun ω j => X v ω (z j) - X 0 ω (z j)) inferInstance) ⟨u, zero_le, hu⟩)
  have hU : Measurable[G ⊔ N] (X u) := by
    rw [@measurable_pi_iff]
    intro x
    obtain ⟨j, rfl⟩ := hz x
    refine measurable_sup_nullSets_of_ae_eq hG (hX.measurable u (z j))
      ((measurable_pi_apply j).comp hZ) ?_
    filter_upwards [hX.zero_apply (z j)] with ω hω
    change X u ω (z j) = X u ω (z j) - X 0 ω (z j)
    rw [hω, sub_zero]
  exact hU.comap_le

/-- Under (K2), entire restarted chaos processes on spatial sets separated by at least
`exp (-s)` are jointly independent together with the null-augmented past at `s`.
Each process uses the product measurable space over end times and spatial points,
and its σ-algebra is augmented by ambient measurable null sets. -/
theorem iIndep_sepChaos_spatial_processes_past {ι : Type*} {I : ι → Type u}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hd : 2 ≤ d) {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) (s : ℝ≥0) (x : ∀ a, I a → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ a b, a ≠ b → ∀ i j, Real.exp (-(s : ℝ)) ≤ ‖x a i - x b j‖) :
    iIndep (fun a : Option ι => a.elim
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s : MeasurableSpace Ω)
      (fun a => MeasurableSpace.comap (fun ω (v : Set.Ici s) i =>
        sepChaos (isSepNoise_restart hX s (SatisfiesK2.satisfiesK1 hd hk₀).1)
          β ((v : ℝ≥0) - s) (Real.exp (s : ℝ) • x a i) ω) inferInstance ⊔
        MeasurableSpace.generateFrom {S | MeasurableSet S ∧ P S = 0})) P := by
  let I' : Option ι → Type _ := fun a => a.elim (ULift.{u} (EuclideanSpace ℝ (Fin d))) I
  let s' : Option ι → ℝ≥0 := fun a => a.elim 0 (fun _ => s)
  let T : Option ι → Set ℝ≥0 := fun a => a.elim (Set.Icc 0 s) (fun _ => Set.Ici s)
  let x' (a : Option ι) : I' a → EuclideanSpace ℝ (Fin d) :=
    match a with
    | none => ULift.down
    | some a => x a
  refine iIndep_of_iIndep_of_le (iIndep_bandNoise_of_cov hX s' T x' ?_) ?_
  · intro a b hab u v i j p q k l
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b => exact band_cov_before hX u.2.1 u.2.2 v.2 _ _ _ _ _ _
    | some a =>
      cases b with
      | none =>
        rw [covariance_comm]
        exact band_cov_before hX v.2.1 v.2.2 u.2 _ _ _ _ _ _
      | some b =>
        exact band_cov_spatial hX hd hk₀ u.2 v.2
          (hsep a b (fun h => hab (congrArg some h)) i j) p q k l
  · intro a
    cases a with
    | none => exact augmentedPast_le_initialBand hX s ULift.down (fun x => ⟨ULift.up x, rfl⟩)
    | some a =>
      change _ ≤ (⨆ v : Set.Ici s, MeasurableSpace.comap
        (fun ω i => X v ω (x a i) - X s ω (x a i)) inferInstance) ⊔ _
      refine sup_le ?_ le_sup_right
      rw [MeasurableSpace.comap_process_pi]
      refine iSup_le fun v => ?_
      have hm := measurable_sepChaos_band hX (SatisfiesK2.satisfiesK1 hd hk₀) hk₀1 β
        v.2 (x a)
      refine hm.comap_le.trans (sup_le_sup_right ?_ _)
      unfold sepBandNoise
      refine iSup_le fun w => ?_
      exact le_iSup_of_le (⟨w, w.2.1⟩ : Set.Ici s) le_rfl

/-- Under (K2), spatially separated band fields are jointly independent together
with the null-augmented past at their common starting scale. -/
theorem iIndep_sepChaos_spatial_bands_past {ι : Type*} {I : ι → Type u}
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hd : 2 ≤ d) {κ₀ : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) (s : ℝ≥0) (t : ι → ℝ≥0) (hst : ∀ a, s ≤ t a)
    (x : ∀ a, I a → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ a b, a ≠ b → ∀ i j, Real.exp (-(s : ℝ)) ≤ ‖x a i - x b j‖) :
    iIndep (fun a : Option ι => a.elim
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s : MeasurableSpace Ω)
      (fun a => MeasurableSpace.comap (fun ω i =>
        sepChaos (isSepNoise_restart hX s (SatisfiesK2.satisfiesK1 hd hk₀).1)
          β (t a - s) (Real.exp (s : ℝ) • x a i) ω) inferInstance)) P := by
  refine iIndep_of_iIndep_of_le (iIndep_sepChaos_spatial_processes_past hX hd hk₀ hk₀1 β s x hsep)
    fun a => ?_
  cases a with
  | none => exact le_rfl
  | some a =>
    let F (ω : Ω) (v : Set.Ici s) (i : I a) :=
      sepChaos (isSepNoise_restart hX s (SatisfiesK2.satisfiesK1 hd hk₀).1)
        β ((v : ℝ≥0) - s) (Real.exp (s : ℝ) • x a i) ω
    have he : MeasurableSpace.comap (fun ω => F ω ⟨t a, hst a⟩) inferInstance ≤
        MeasurableSpace.comap F inferInstance := by
      conv_rhs => rw [MeasurableSpace.comap_process_pi]
      exact le_iSup (fun v => MeasurableSpace.comap (fun ω => F ω v) inferInstance) ⟨t a, hst a⟩
    exact he.trans le_sup_left

end MatrixChaos.Separable
