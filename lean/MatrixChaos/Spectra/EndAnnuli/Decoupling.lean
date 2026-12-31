module

public import MatrixChaos.Spectra.EndTilt.Weight
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Lengths.GramSde.Eq.Orth
import MatrixChaos.Lengths.GramSde.StildeCont.Future
import MatrixChaos.Separable.Restart.Independence
import MatrixChaos.Spectra.QR.Algebra
import Mathlib.Probability.Independence.Integration

/-! # The bias at the root does not see the noise away from it (`12-spectra.tex:179`)

Let `S` be a set at distance at least `e^{-l}` from `x`. A function of the past at `l` and of the
flow at the time `T ≥ l` on `S` has the same expectation under the weights `w_T(x)` and `w_l(x)`:
at each band the factor of the weight at `x` is independent of the past and of the later noise
on `S`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The past at `l` together with the flow at the time `T` on `S`. -/
noncomputable abbrev awayField (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (l T : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : MeasurableSpace Ω :=
  bandPast hX l ⊔
    ⨆ y : S, MeasurableSpace.comap (fun ω => detOneFlow σS2 σΩ2 β E' T ω y) inferInstance

/-- The flow at the time `t` is a function of the past at `n ≤ t` and of the restarted noise. -/
private theorem measurable_detOneFlow_of_band (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') {n t : ℕ} (hnt : n ≤ t) (y : EuclideanSpace ℝ (Fin d))
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    ∀ (_ : (bandPast hX n : MeasurableSpace Ω) ≤ m)
      (_ : Measurable[m] (sepChaos (Separable.isSepNoise_restart hX n hk₀.1) β ((t : ℝ≥0) - n)
        (Real.exp ((n : ℝ≥0) : ℝ) • y) : Ω → Matrix (Fin d) (Fin d) ℝ)),
    Measurable[m] fun ω => detOneFlow σS2 σΩ2 β E' t ω y := by
  let _ : MeasurableSpace Ω := mΩ
  intro hpast hB
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hA : Measurable[m] fun ω => E' n ω y :=
    (Separable.stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE'.1.2.2 n y).measurable.mono
      hpast le_rfl
  have hE : Measurable fun ω => E' t ω y :=
    (hE'.1.2.2.1 t).comp (measurable_id.prodMk measurable_const)
  have he : (fun ω => E' t ω y) =ᵐ[P] fun ω =>
      sepChaos (Separable.isSepNoise_restart hX n hk₀.1) β ((t : ℝ≥0) - n)
        (Real.exp ((n : ℝ≥0) : ℝ) • y) ω * E' n ω y := by
    have h := Separable.sepChaos_restart_ae hX hk₀ hk₀1 β n ((t : ℝ≥0) - n) y
    rw [add_tsub_cancel_of_le (Nat.cast_le.2 hnt)] at h
    filter_upwards [hE'.1.2.2.2 t y, hE'.1.2.2.2 n y, h] with ω h₁ h₂ h₃
    exact h₁.trans (h₃.trans (by rw [h₂]))
  have hnull : MeasurableSpace.generateFrom {a | MeasurableSet[mΩ] a ∧ P a = 0} ≤ m :=
    le_sup_right.trans hpast
  have hE₂ : Measurable[m] fun ω => E' t ω y :=
    (measurable_sup_nullSets_of_ae_eq hm hE (gram_measurable_mul hB hA) he).mono
      (sup_le le_rfl hnull) le_rfl
  exact hE₂.const_smul (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2))

/-- **Decoupling at the root** (`12-spectra.tex:179`). -/
theorem lintegral_rootWeight_mul_away (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) {x : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} {l T : ℕ} (hlT : l ≤ T)
    (hsep : ∀ y ∈ S, Real.exp (-(l : ℝ)) ≤ ‖x - y‖) {G : Ω → ℝ≥0∞}
    (hG : Measurable[awayField hX β E' l T S] G) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) * G ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) * G ω ∂P := by
  have hk1 := hk₀.satisfiesK1 hd
  have hk0 := hk₀.apply_zero hd
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  suffices H : ∀ n, l ≤ n → n ≤ T →
      ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x) * G ω ∂P =
        ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) * G ω ∂P from H T hlT le_rfl
  intro n hln
  induction n, hln using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n hln ih =>
    intro hnT
    rw [← ih (n.le_succ.trans hnT)]
    let v := energyExponent d σS2 β
    let D (ω : Ω) := bandLengths hE' hΞ (n + 1) ω x - bandLengths hE' hΞ n ω x
    let I (a : Bool) : Type := {y : EuclideanSpace ℝ (Fin d) // y ∈ cond a S {x}}
    let 𝓑 (a : Bool) : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω (u : Set.Ici (n : ℝ≥0)) (i : I a) =>
        sepChaos (Separable.isSepNoise_restart hX n hk1.1) β ((u : ℝ≥0) - n)
          (Real.exp ((n : ℝ≥0) : ℝ) • i.1) ω) inferInstance ⊔
        MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}
    have hsep' (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ S) :
        Real.exp (-((n : ℝ≥0) : ℝ)) ≤ ‖x - y‖ :=
      (Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hln))).trans (hsep y hy)
    have hind := Separable.iIndep_sepChaos_spatial_processes_past (I := I) hX hd hk₀ hk0 β n
      (fun a (i : I a) => i.1) (by
        rintro (_ | _) (_ | _) hab ⟨y, hy⟩ ⟨z, hz⟩
        · exact absurd rfl hab
        · obtain rfl : y = x := hy
          exact hsep' z hz
        · obtain rfl : z = x := hz
          rw [norm_sub_rev]
          exact hsep' y hy
        · exact absurd rfl hab)
    let 𝓜 (a : Option Bool) : MeasurableSpace Ω := a.elim (bandPast hX n : MeasurableSpace Ω) 𝓑
    have h𝓑 (a : Bool) : 𝓑 a ≤ mΩ := by
      refine sup_le (Measurable.comap_le ?_) (MeasurableSpace.generateFrom_le fun s hs => hs.1)
      exact Measurable.of_eval fun u => Measurable.of_eval fun i =>
        (sepChaos (Separable.isSepNoise_restart hX n hk1.1) β ((u : ℝ≥0) - n)
          (Real.exp ((n : ℝ≥0) : ℝ) • i.1)).measurable
    have h𝓜 (a : Option Bool) : 𝓜 a ≤ mΩ := by
      cases a with
      | none => exact (bandPast hX).le n
      | some a => exact h𝓑 a
    have hpair : Indep (bandPast hX n ⊔ 𝓑 false) (𝓑 true) P := by
      have h := indep_iSup_of_disjoint h𝓜 (show iIndep 𝓜 P from hind)
        (S := {none, some false}) (T := {some true}) (by simp)
      rwa [iSup_pair, iSup_singleton] at h
    have hflow (a : Bool) (i : I a) {t : ℕ} (ht : n ≤ t) :
        Measurable[bandPast hX n ⊔ 𝓑 a] fun ω => detOneFlow σS2 σΩ2 β E' t ω i.1 := by
      refine measurable_detOneFlow_of_band hk1 hk0 hE' ht i.1
        (sup_le ((bandPast hX).le n) (h𝓑 a)) le_sup_left ?_
      have h : Measurable[𝓑 a] fun ω (u : Set.Ici (n : ℝ≥0)) (i : I a) =>
          sepChaos (Separable.isSepNoise_restart hX n hk1.1) β ((u : ℝ≥0) - n)
            (Real.exp ((n : ℝ≥0) : ℝ) • i.1) ω := Measurable.of_comap_le le_sup_left
      exact (((measurable_pi_apply i).comp (measurable_pi_apply
        (⟨t, Set.mem_Ici.2 (Nat.cast_le.2 ht)⟩ : Set.Ici (n : ℝ≥0)))).comp h).mono
          le_sup_right le_rfl
    have hDm : Measurable[bandPast hX n ⊔ 𝓑 false] D := by
      have h (t : ℕ) (ht : n ≤ t) : Measurable[bandPast hX n ⊔ 𝓑 false] fun ω =>
          bandLengths hE' hΞ t ω x := by
        have h := hflow false ⟨x, rfl⟩ ht
        let _ : MeasurableSpace Ω := bandPast hX n ⊔ 𝓑 false
        exact measurable_qrLog (gram_measurable_mul h measurable_const) _
      exact (h (n + 1) n.le_succ).sub (h n le_rfl)
    have hDind : Indep (MeasurableSpace.comap D inferInstance) (bandPast hX n ⊔ 𝓑 true) P :=
      (gram_indep_sup_of_indep le_sup_left hDm.comap_le (sup_le ((bandPast hX).le n) (h𝓑 false))
        (h𝓑 true) (indep_bandLengths_increment hd hS hΩ hk₀ hβ hv hE' hΞ x n).symm hpair.symm).symm
    have hG' : Measurable[bandPast hX n ⊔ 𝓑 true] G := by
      refine hG.mono (sup_le (((bandPast hX).mono hln).trans le_sup_left) (iSup_le fun y => ?_))
        le_rfl
      exact (hflow true y (n.le_succ.trans hnT)).comap_le
    let f (z : Fin d → ℝ) := ENNReal.ofReal (Real.exp (θ n ⬝ᵥ (z - qrDrift d hd v) -
      spectraK d hd v / 2 * (θ n ⬝ᵥ θ n)))
    have hf : Measurable f := by
      have h : Continuous fun z : Fin d → ℝ => Real.exp (θ n ⬝ᵥ (z - qrDrift d hd v) -
        spectraK d hd v / 2 * (θ n ⬝ᵥ θ n)) := by fun_prop
      exact h.measurable.ennreal_ofReal
    have hw : Measurable[bandPast hX n ⊔ 𝓑 true] fun ω =>
        ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x) :=
      (measurable_variableTilt (hd := hd) (v := v) (θ := θ)
        (measurable_bandLengths hk0 hE' hΞ x) n).ennreal_ofReal.mono le_sup_left le_rfl
    have hfac {g : Ω → ℝ≥0∞} (hg : Measurable[bandPast hX n ⊔ 𝓑 true] g) :
        ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ (n + 1) ω x) * g ω ∂P =
          (∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x) * g ω ∂P) * ∫⁻ ω, f (D ω) ∂P := by
      refine Eq.trans (lintegral_congr fun ω => ?_)
        (lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          (sup_le ((bandPast hX).le n) (h𝓑 true)) (hDm.comap_le.trans
            (sup_le ((bandPast hX).le n) (h𝓑 false))) hDind.symm (hw.mul hg)
              (hf.comp (Measurable.of_comap_le le_rfl)))
      rw [rootWeight, variableTilt_succ, ENNReal.ofReal_mul (variableTilt_pos hd v θ _ n).le,
        mul_right_comm]
    have h1 : ∫⁻ ω, f (D ω) ∂P = 1 := by
      have h := hfac (g := fun _ => 1) measurable_const
      simpa only [mul_one, lintegral_rootWeight hd hS hΩ hk₀ hβ hv hE' hΞ hθ, one_mul] using h.symm
    rw [hfac hG', h1, mul_one]

end MatrixChaos.Spectra
