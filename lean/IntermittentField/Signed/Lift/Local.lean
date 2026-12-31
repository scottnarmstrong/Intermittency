module

public import IntermittentField.Signed.Lift.Basic
public import IntermittentField.Signed.Lift.Mult
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
import IntermittentField.Signed.Dual.Calculus
import MatrixChaos.Common.Sobolev.Basic.Dual

/-!
# Local `H^{1-s}` regularity from a dual-norm bound on the gradient

`sections/07-inviscid.tex:246-247` and `:298`: if `u` is bounded on an open `V` and its gradient on
`V` is (the restriction of) a functional `L` with `‖L‖_{H^{-s}} < ∞`, then `∇(ζ u) = ζ L + u ∇ζ` has
finite `H^{-s}` norm for `ζ ∈ C_c^∞(V)`, so `ζ u ∈ H^{1-s}`
by `sglift_hasSobolevNormLE`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform MatrixChaos SpontaneousStochasticity Filter Topology
open scoped ENNReal Distributions

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

variable {d : ℕ}

/-- A test function on `Vec d` (compactly supported in `U`) as a test function on `ℝ^d`. -/
@[expose] noncomputable def sglift_lift (U : TopologicalSpace.Opens (Homogenization.Vec d))
    (ζ : 𝓓(U, ℝ)) : TF d :=
  ⟨fun x => ζ (WithLp.ofLp x),
    ζ.contDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff,
    ζ.hasCompactSupport.comp_homeomorph
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph,
    by simp⟩

/-- The support of the lifted test function lies in the preimage of `U`. -/
theorem sglift_lift_tsupport (U : TopologicalSpace.Opens (Homogenization.Vec d)) (ζ : 𝓓(U, ℝ)) :
    tsupport (sglift_lift U ζ) ⊆ (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (U : Set _) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous
  refine (closure_minimal ?_ ((isClosed_tsupport ζ).preimage hc)).trans ?_
  · exact fun x hx => subset_tsupport _ hx
  · exact fun x hx => ζ.tsupport_subset hx

/-- Linearity of `Φ ↦ L (χ Φ)`. -/
theorem sglift_isLinearMap_testSmul {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L) (χ : TF d) :
    IsLinearMap ℝ fun Φ => L (testSmul χ Φ) := by
  refine ⟨fun Φ Ψ => ?_, fun c Φ => ?_⟩
  · rw [← hL.map_add]; congr 1; funext i j; simp [testSmul]
  · rw [← hL.map_smul]; congr 1; funext i j; simp [testSmul]

/-- Linearity of the entry pairing `Φ ↦ ⟨Φ, sglift_entries j h⟩`. -/
theorem sglift_isLinearMap_entries (j : Fin d → Fin d) {h : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ a, MemLp (h a) 2) :
    IsLinearMap ℝ fun Φ : Fin d → Fin d → TF d => funPairing (testMatrix Φ) (sglift_entries j h) := by
  have hi : ∀ (a : Fin d) (φ : TF d), Integrable fun x => φ x * h a x := fun a φ =>
    ((hh a).integrable_mul (φ.continuous.memLp_of_hasCompactSupport (p := 2)
      φ.hasCompactSupport)).congr (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, mul_comm])
  refine ⟨fun Φ Ψ => ?_, fun c Φ => ?_⟩
  · simp only [sglift_funPairing_entries j hh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (hi a _) (hi a _)]
    simp [add_mul]
  · simp only [sglift_funPairing_entries j hh]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_smul]
    simp [mul_assoc]

private theorem sglift_aesm_mul {V : TopologicalSpace.Opens (Homogenization.Vec d)}
    {u : Homogenization.Vec d → ℝ} (hum : AEStronglyMeasurable u (volume.restrict (V : Set _)))
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Continuous k)
    (hsupp : Function.support k ⊆ (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp x) * k x) volume := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous
  have hV : MeasurableSet ((fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)) :=
    (V.isOpen.preimage hc).measurableSet
  have hum' : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp x))
      (volume.restrict ((fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _))) :=
    hum.comp_measurePreserving ((PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (Homogenization.Vec d)).symm.measurableEmbedding _)
  have e : (fun x : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp x) * k x) =
      ((fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)).indicator
        (fun x => u (WithLp.ofLp x) * k x) := by
    funext x
    by_cases hx : x ∈ (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, show k x = 0 from by_contra fun h => hx (hsupp h), mul_zero]
  rw [e, aestronglyMeasurable_indicator_iff hV]
  exact hum'.mul hk.aestronglyMeasurable.restrict

private theorem sglift_memLp_mul {V : TopologicalSpace.Opens (Homogenization.Vec d)}
    {u : Homogenization.Vec d → ℝ} (hum : AEStronglyMeasurable u (volume.restrict (V : Set _)))
    {M : ℝ} (hM : ∀ y ∈ V, |u y| ≤ M) {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k)
    (hsupp : Function.support k ⊆ (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => u (WithLp.ofLp x) * k x) 2 := by
  refine MemLp.of_le_mul (c := M) (hk.memLp_of_hasCompactSupport (p := 2) hkc)
    (sglift_aesm_mul hum hk hsupp) (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM _ hx) (norm_nonneg _)
  · rw [show k x = 0 from by_contra fun h => hx (hsupp h), mul_zero, norm_zero, mul_zero]

/-- **Local `H^{1-s}` regularity** (`sections/07-inviscid.tex:246-247`, `:298`). Let `L` be a linear
functional on matrix test functions with `‖L‖_{H^{-s}} < ∞` (`s > 0`) whose `(i, j i)` entry is
`∂_i u` on tests supported in the open set `V`, where `u` is bounded and measurable on `V`. Then
`u ∈ H^{1-s}_{loc}(V)`. -/
theorem sglift_memLocalSobolev {s : ℝ} (hs : 0 < s) {j : Fin d → Fin d}
    {L : (Fin d → Fin d → TF d) → ℝ} (hL : IsLinearMap ℝ L) (hLtop : sobolevNegNorm s L ≠ ⊤)
    (V : TopologicalSpace.Opens (Homogenization.Vec d)) {u : Homogenization.Vec d → ℝ}
    (hu : ∃ M : ℝ, ∀ y ∈ V, |u y| ≤ M) (hum : AEStronglyMeasurable u (volume.restrict (V : Set _)))
    (hLu : ∀ (i : Fin d) (φ : TF d),
      tsupport φ ⊆ (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _) →
        L (Pi.single i (Pi.single (j i) φ)) =
          -∫ x : EuclideanSpace ℝ (Fin d), u (WithLp.ofLp x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) :
    MemLocalSobolev (1 - s) V u := by
  intro ζ
  obtain ⟨M, hM⟩ := hu
  set ζE : TF d := sglift_lift V ζ with hζE
  set V' : Set (EuclideanSpace ℝ (Fin d)) := (fun x : EuclideanSpace ℝ (Fin d) => WithLp.ofLp x) ⁻¹' (V : Set _)
    with hV'
  have hsupp : tsupport ζE ⊆ V' := sglift_lift_tsupport V ζ
  have hζc : Continuous ζE := ζE.continuous
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u (WithLp.ofLp x) * ζE x
  let h : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a x =>
    u (WithLp.ofLp x) * fderiv ℝ ζE x (EuclideanSpace.single a 1)
  have hdc : ∀ a, Continuous fun x => fderiv ℝ (ζE : EuclideanSpace ℝ (Fin d) → ℝ) x (EuclideanSpace.single a 1) :=
    fun a => (ζE.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcs : ∀ a, HasCompactSupport fun x => fderiv ℝ (ζE : EuclideanSpace ℝ (Fin d) → ℝ) x
      (EuclideanSpace.single a 1) := fun a => ζE.hasCompactSupport.fderiv_apply ℝ _
  have hf2 : MemLp f 2 := sglift_memLp_mul hum hM hζc ζE.hasCompactSupport
    ((subset_tsupport _).trans hsupp)
  have hfc : HasCompactSupport f := ζE.hasCompactSupport.mul_left
  have hh : ∀ a, MemLp (h a) 2 := fun a => sglift_memLp_mul hum hM (hdc a) (hdcs a)
    (fun x hx => hsupp (support_fderiv_subset ℝ (fun hz => hx (by simp [hz])) ))
  let L' : (Fin d → Fin d → TF d) → ℝ := fun Φ =>
    L (testSmul ζE Φ) + funPairing (testMatrix Φ) (sglift_entries j h)
  have hL' : IsLinearMap ℝ L' := by
    have hA := sglift_isLinearMap_testSmul hL ζE
    have hB := sglift_isLinearMap_entries j hh
    refine ⟨fun Φ Ψ => ?_, fun c Φ => ?_⟩
    · have e1 := hA.map_add Φ Ψ
      have e2 := hB.map_add Φ Ψ
      show L (testSmul ζE (Φ + Ψ)) + _ = (L (testSmul ζE Φ) + _) + (L (testSmul ζE Ψ) + _)
      rw [e1, e2]; ring
    · have e1 := hA.map_smul c Φ
      have e2 := hB.map_smul c Φ
      show L (testSmul ζE (c • Φ)) + _ = c • (L (testSmul ζE Φ) + _)
      rw [e1, e2, smul_add]
  have hint1 : ∀ (a : Fin d) (φ : TF d), Integrable fun x => φ x * h a x := fun a φ =>
    ((hh a).integrable_mul (φ.continuous.memLp_of_hasCompactSupport (p := 2)
      φ.hasCompactSupport)).congr (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, mul_comm])
  have hentry : ∀ (i : Fin d) (φ : TF d), L' (Pi.single i (Pi.single (j i) φ)) =
      -∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro i φ
    let ψ : TF d := TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) ζE.contDiff φ
    have hψx : ∀ x, ψ x = φ x * ζE x := fun x => rfl
    have hψ : testSmul ζE (Pi.single i (Pi.single (j i) φ)) = Pi.single i (Pi.single (j i) ψ) := by
      funext a b
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = j a
        · subst hb; simp [testSmul]; rfl
        · simp [testSmul, hb]
      · simp [testSmul, ha]
    have hψs : tsupport ψ ⊆ V' := by
      refine (closure_mono ?_).trans hsupp
      intro x hx
      have : ζE x ≠ 0 := fun h0 => hx (by simp [hψx, h0])
      exact this
    have h1 := hLu i ψ hψs
    have hpair : funPairing (testMatrix (Pi.single i (Pi.single (j i) φ))) (sglift_entries j h) =
        ∫ x, φ x * h i x := by
      rw [sglift_funPairing_entries j hh, Finset.sum_eq_single i]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    show L (testSmul ζE (Pi.single i (Pi.single (j i) φ))) +
      funPairing (testMatrix (Pi.single i (Pi.single (j i) φ))) (sglift_entries j h) = _
    rw [hψ, h1, hpair]
    have hψf : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) = fun x => φ x * ζE x := funext hψx
    have hd : ∀ x, u (WithLp.ofLp x) * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
        φ x * h i x + f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := fun x => by
      rw [hψf, fderiv_fun_mul ((φ.contDiff.differentiable (by simp)) x)
        ((ζE.contDiff.differentiable (by simp)) x)]
      simp only [h, f, add_apply, smul_apply, smul_eq_mul]
      ring
    have hint2 : Integrable fun x => f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      have hc : Continuous fun x => fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i 1) := (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      exact hf2.integrable_mul (hc.memLp_of_hasCompactSupport (p := 2)
        (φ.hasCompactSupport.fderiv_apply ℝ _))
    simp_rw [hd]
    rw [integral_add (hint1 i φ) hint2]
    ring
  have hent : ∀ a b, MemLp (fun x => sglift_entries j h x a b) 2 := fun a b => by
    by_cases hb : b = j a
    · simpa [sglift_entries, hb] using hh a
    · simp [sglift_entries, hb]
  have hfin : sobolevNegNorm s L' ≠ ⊤ := by
    obtain ⟨C, -, hC⟩ := sglift_testSmul_le hs.le ζE
    have h1 : sobolevNegNorm s L' ≤ sobolevNegNorm s (fun Φ => L (testSmul ζE Φ)) +
        sobolevNegNorm s (fun Φ => funPairing (testMatrix Φ) (sglift_entries j h)) :=
      sobolevNegNorm_add_le s _ _
    have h2 := hC L hL
    have h3 := sgdual_le_L2 hs.le hent
    refine ne_top_of_le_ne_top ?_ h1
    refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ?_ h2, ne_top_of_le_ne_top ?_ h3⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop
    · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.2 fun a _ =>
        ENNReal.sum_ne_top.2 fun b _ => ?_)
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num)
        (hent a b).eLpNorm_lt_top
      simpa [ENNReal.rpow_two] using this.ne
  have hB := ENNReal.ofReal_toReal hfin
  have key := sglift_hasSobolevNormLE hs hf2 hfc hL' hentry ENNReal.toReal_nonneg hB.ge
  have e : (fun x : Homogenization.Vec d => ζ x * u x) = fun y => f (WithLp.toLp 2 y) := by
    funext y; simp only [f, mul_comm]; rfl
  rw [e]
  exact ⟨_, key⟩

end IntermittentField
