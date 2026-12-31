module

public import MatrixChaos.Ext.Statements.SignAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The second-order coefficient of a composition

Lemma 3.5 (`l.comp.second`), with its three conclusions: the limit of `ε⁻² δU` in `L^p(P; C^0(K))`, the limit
of its marked expectations, uniformly on compact sets, and the limit of its distributional gradient, tested
against a compactly supported field.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

namespace MatrixChaos

variable {d : ℕ}

/-- The pairing `⟨φ, ∇h⟩ = -∫_D (div φ) h` of the distributional gradient of `h` on `D` with the vector
field `φ`. -/
@[expose] noncomputable def distGradPairing (D : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -∫ z in D, (∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i) * h z

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem memLp_two_of_lpSize {f : Ω → E} (hf : StronglyMeasurable f)
    (h : lpSize P 2 (fun ω => ‖f ω‖ₑ) ≠ ∞) : MemLp f 2 P := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simpa [lpSize] using lt_top_iff_ne_top.2 h

/-- The marked expectation of a random vector is bounded by the `L²` norms. -/
private theorem enorm_integral_mark_le {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (e : E) {f : Ω → E}
    {N : Ω → ℝ≥0∞} (hN : Measurable N) (hf : ∀ ω, ‖f ω‖ₑ ≤ N ω) :
    ‖∫ ω, Z ω * ⟪e, f ω⟫ ∂P‖ₑ ≤ ‖e‖ₑ * lpSize P 2 (fun ω => ‖Z ω‖ₑ) * lpSize P 2 N := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ ω, ‖Z ω * ⟪e, f ω⟫‖ₑ ∂P ≤ ∫⁻ ω, ‖e‖ₑ * (‖Z ω‖ₑ * N ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [enorm_mul, mul_left_comm]
        exact mul_le_mul_right ((enorm_inner_le_enorm e (f ω)).trans (mul_le_mul_right (hf ω) _)) _
    _ = ‖e‖ₑ * ∫⁻ ω, ‖Z ω‖ₑ * N ω ∂P := lintegral_const_mul' _ _ enorm_ne_top
    _ ≤ ‖e‖ₑ * (lpSize P 2 (fun ω => ‖Z ω‖ₑ) * lpSize P 2 N) :=
        mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          hZ.aestronglyMeasurable.enorm hN.aemeasurable) _
    _ = _ := (mul_assoc _ _ _).symm

private theorem continuous_div {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    Continuous fun z => ∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i := by
  have h : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  refine continuous_finsetSum _ fun i _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (h.clm_apply continuous_const)

private theorem distGradPairing_eq {D : Set E} (hD : IsOpen D) {φ : E → E} (hφD : tsupport φ ⊆ D) (h : E → ℝ) :
    distGradPairing D φ h
      = -∫ z in tsupport φ, (∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i) * h z := by
  rw [distGradPairing, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hφD]
  intro z hz
  have : fderiv ℝ φ z = 0 := by
    by_contra hne
    exact hz.2 (support_fderiv_subset ℝ hne)
  simp [this]

/-- The pairing with the gradient of `⟪e, ·⟫` is controlled by the uniform norm on the support. -/
private theorem enorm_pairing_sub_le {D : Set E} (hD : IsOpen D) {φ : E → E} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) (e : E) {f g : E → E}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D) (s t : ℝ) :
    ‖s * distGradPairing D φ (fun z => ⟪e, f z⟫) - t * distGradPairing D φ (fun z => ⟪e, g z⟫)‖ₑ
      ≤ ((∫⁻ z in tsupport φ, ‖∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i‖ₑ) * ‖e‖ₑ)
        * supNormOn (tsupport φ) fun z => s • f z - t • g z := by
  have hdiv := continuous_div hφ
  have hint {f : E → E} (hf : ContinuousOn f D) : IntegrableOn
      (fun z => (∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i) * ⟪e, f z⟫) (tsupport φ) :=
    (hdiv.continuousOn.mul (continuousOn_const.inner (hf.mono hφD))).integrableOn_compact hφc
  have hid : s * distGradPairing D φ (fun z => ⟪e, f z⟫) - t * distGradPairing D φ (fun z => ⟪e, g z⟫)
      = -∫ z in tsupport φ, (∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i)
        * ⟪e, s • f z - t • g z⟫ := by
    rw [distGradPairing_eq hD hφD, distGradPairing_eq hD hφD, mul_neg, mul_neg, ← integral_const_mul,
      ← integral_const_mul, neg_sub_neg, ← neg_sub, ← integral_sub ((hint hf).const_mul s)
      ((hint hg).const_mul t)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [inner_sub_right, real_inner_smul_right]
    ring
  rw [hid, enorm_neg, mul_assoc, ← lintegral_mul_const _ hdiv.measurable.enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (setLIntegral_mono' (isClosed_tsupport φ).measurableSet fun z hz => ?_)
  rw [enorm_mul]
  exact mul_le_mul_right ((enorm_inner_le_enorm _ _).trans
    (mul_le_mul_right (enorm_le_supNormOn (f := fun z => s • f z - t • g z) hz) _)) _

private theorem fderiv_inner_const {ψ : E → E} {z : E} (h : DifferentiableAt ℝ ψ z) (e v : E) :
    fderiv ℝ (fun y => ⟪e, ψ y⟫) z v = ⟪e, fderiv ℝ ψ z v⟫ := by
  rw [fderiv_inner_apply ℝ (differentiableAt_const e) h]
  simp

/-- The mixed variation is a random field, and its values are bounded. -/
private theorem field_mixedVariation {n : ℕ} {i₀ i₁ : Fin n} {D : Set E} (hDb : Bornology.IsBounded D)
    {Φ : Fin n → Bool → Ω → E → E}
    (hΦ : ∀ k s, (s = true ∨ k = i₀ ∨ k = i₁) → IsRandomSelfMap D (Φ k s)) :
    IsRandomField D (fun ω => mixedVariation (fun k s => Φ k s ω) i₀ i₁) ∧
      ∃ C : ℝ, ∀ ω, ∀ x ∈ D, ‖mixedVariation (fun k s => Φ k s ω) i₀ i₁ x‖ ≤ C := by
  obtain ⟨R, hR⟩ := hDb.exists_norm_le
  have h (s₀ s₁ : Bool) : IsRandomSelfMap D fun ω => markedComp (fun k s => Φ k s ω) i₀ i₁ s₀ s₁ :=
    isRandomSelfMap_listComp (fun k => hΦ k _ (markedSign_eq_true_or i₀ i₁ s₀ s₁ k)) _
  refine ⟨?_, ‖(1 / 4 : ℝ)‖ * ∑ s₀ : Bool, ∑ s₁ : Bool, ‖signValue s₀ * signValue s₁‖ * R,
    fun ω x hx => ?_⟩
  · refine IsRandomField.const_smul (F := fun ω x => ∑ s₀ : Bool, ∑ s₁ : Bool,
      (signValue s₀ * signValue s₁) • markedComp (fun k s => Φ k s ω) i₀ i₁ s₀ s₁ x) ?_ _
    simp only [Fintype.sum_bool]
    exact (((h _ _).field.const_smul _).add ((h _ _).field.const_smul _)).add
      (((h _ _).field.const_smul _).add ((h _ _).field.const_smul _))
  · rw [mixedVariation, norm_smul]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s₀ _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s₁ _ => ?_))
    rw [norm_smul]
    gcongr
    exact hR _ ((h s₀ s₁).mapsTo ω hx)

/-- **The second-order coefficient of a composition** (Lemma 3.5, `l.comp.second`).

Let `D ⊆ ℝ^d` be bounded and open, `i₀ ≠ i₁` two of the indices `0, …, n-1`, and let `a < b` be these two
indices in increasing order; so both cases of the lemma are covered. For `ε ∈ (0,1]` the maps `Φ k ε s` are
random continuous maps of `D` into itself; the sign `s = false` (that is `-`) is only used for the two marked
indices. The fields `ψ k` are random fields of class `C^1` on `D` whose norms in `C^1(K)` have all moments.
For every compact `K ⊆ D`, every `p ≥ 1`, every `k` and every sign, one of the hypotheses (H1)
(`FirstOrderExpansion`) and (H2) (`SecondOrderExpansion`) holds as `ε ↓ 0`. With
`δU = ¼ ∑ s₀ s₁ U^{s₀,s₁}` (`mixedVariation`), as `ε ↓ 0`:

* (i) `ε⁻² δU → c₀² (ψ_b · ∇) ψ_a` in `L^p(P; C^0(K))`, for every compact `K ⊆ D` and `p ≥ 1`;
* (ii) `ε⁻² E[Z e·δU(z)] → c₀² E[Z ψ_b(z)·∇(ψ_a·e)(z)]` uniformly for `z ∈ K`, for every `e` and every `Z`
  with moments of all orders; the two expectations converge absolutely;
* (iii) `ε⁻² ⟨φ, ∇(e·δU)⟩ → c₀² ⟨φ, ∇(ψ_b·∇(ψ_a·e))⟩` in `L^p(P)`, for every `e` and every compactly
  supported `φ` in `D`, of class `C^1` at least; the gradients are taken in the sense of distributions.

The statement is stronger than the printed one: the independence of the factors is not assumed, the numbers
`c(ε)` and the field `d` in (H2) may depend on the sign, on `K` and on `p`, and `φ` is only `C^1`. -/
theorem second_order_coefficient_composition [IsProbabilityMeasure P] {n : ℕ} {D : Set E}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (c₀ : ℝ) {i₀ i₁ a b : Fin n} (hab : a < b)
    (hi : a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) (Φ : Fin n → ℝ → Bool → Ω → E → E)
    (hΦ : ∀ k s, (s = true ∨ k = i₀ ∨ k = i₁) → ∀ ε ∈ Ioc (0 : ℝ) 1, IsRandomSelfMap D (Φ k ε s))
    (ψ : Fin n → Ω → E → E) (hψ : ∀ k, IsC1RandomField P D (ψ k))
    (hexp : ∀ k s, (s = true ∨ k = i₀ ∨ k = i₁) → ∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p →
      FirstOrderExpansion P K p (signValue s) c₀ (ψ k) (fun ε => Φ k ε s) ∨
        SecondOrderExpansion P D K p (signValue s) c₀ (ψ k) (fun ε => Φ k ε s)) :
    (∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p → Tendsto (fun ε : ℝ => lpSize P p fun ω =>
      supNormOn K fun x => (ε ^ 2)⁻¹ • mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ x
        - c₀ ^ 2 • fderiv ℝ (ψ a ω) x (ψ b ω x)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ (e : E) (Z : Ω → ℝ), (∀ q : ℝ≥0∞, q ≠ ∞ → MemLp Z q P) → ∀ K ⊆ D, IsCompact K →
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ∈ K,
        Integrable (fun ω => Z ω * ⟪e, mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ z⟫) P) ∧
      (∀ z ∈ K, Integrable (fun ω => Z ω * fderiv ℝ (fun y => ⟪e, ψ a ω y⟫) z (ψ b ω z)) P) ∧
      TendstoUniformlyOn (fun (ε : ℝ) z =>
          (ε ^ 2)⁻¹ * ∫ ω, Z ω * ⟪e, mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ z⟫ ∂P)
        (fun z => c₀ ^ 2 * ∫ ω, Z ω * fderiv ℝ (fun y => ⟪e, ψ a ω y⟫) z (ψ b ω z) ∂P) (𝓝[>] 0) K) ∧
    (∀ (φ : E → E) (e : E), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D → ∀ p : ℝ, 1 ≤ p →
      Tendsto (fun ε : ℝ => lpSize P p fun ω =>
        ‖(ε ^ 2)⁻¹ * distGradPairing D φ
            (fun z => ⟪e, mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ z⟫)
          - c₀ ^ 2 * distGradPairing D φ
            (fun z => fderiv ℝ (fun y => ⟪e, ψ a ω y⟫) z (ψ b ω z))‖ₑ) (𝓝[>] 0) (𝓝 0)) := by
  have main (K : Set E) (hKD : K ⊆ D) (hK : IsCompact K) (p : ℝ) (hp : 1 ≤ p) :=
    smallField_mixedVariation hD hDb hab hi hΦ hψ hexp hKD hK hp
  have hU (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :=
    field_mixedVariation (i₀ := i₀) (i₁ := i₁) hDb fun k s hs => hΦ k s hs ε hε
  have hL := (hψ a).field_fderiv_apply hD (hψ b).field
  have hLm := (hψ a).moments_fderiv_apply hD (hψ b).field (hψ b).moments
  have hin (e : E) (ω : Ω) (z : E) (hz : z ∈ D) :
      fderiv ℝ (fun y => ⟪e, ψ a ω y⟫) z (ψ b ω z) = ⟪e, fderiv ℝ (ψ a ω) z (ψ b ω z)⟫ :=
    fderiv_inner_const ((hψ a).differentiableAt hD ω hz) e _
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  refine ⟨fun K hKD hK p hp => (main K hKD hK p hp).small, fun e Z hZ K hKD hK => ?_,
    fun φ e hφ hφc hφD p hp => ?_⟩
  · have hZ2 := hZ 2 ENNReal.ofNat_ne_top
    have i1 (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (z : E) (hz : z ∈ K) :
        Integrable (fun ω => Z ω * ⟪e, mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ z⟫) P := by
      obtain ⟨hf, C, hC⟩ := hU ε hε
      have h : MemLp (fun ω => mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ z) 2 P :=
        .of_bound (hf.stronglyMeasurable z (hKD hz)).aestronglyMeasurable C
          (ae_of_all _ fun ω => hC ω z (hKD hz))
      exact hZ2.integrable_mul (h.const_inner e)
    have i2 (z : E) (hz : z ∈ K) :
        Integrable (fun ω => Z ω * ⟪e, fderiv ℝ (ψ a ω) z (ψ b ω z)⟫) P := by
      refine hZ2.integrable_mul (MemLp.const_inner e (memLp_two_of_lpSize
        (hL.stronglyMeasurable z (hKD hz)) (ne_top_of_le_ne_top (hLm K hKD hK 2 one_le_two)
          (lpSize_mono zero_le_two fun ω =>
            enorm_le_supNormOn (f := fun x => fderiv ℝ (ψ a ω) x (ψ b ω x)) hz))))
    refine ⟨i1, fun z hz => by simpa only [hin e _ z (hKD hz)] using i2 z hz, ?_⟩
    have hZs : lpSize P 2 (fun ω => ‖Z ω‖ₑ) ≠ ∞ := by
      have h := hZ2.eLpNorm_ne_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hZ2.aestronglyMeasurable] at h
      simpa [lpSize] using h
    have hsm := main K hKD hK 2 one_le_two
    have hb := ENNReal.Tendsto.const_mul hsm.small
      (Or.inr (ENNReal.mul_ne_top (enorm_ne_top (x := e)) hZs))
    rw [mul_zero] at hb
    rw [EMetric.tendstoUniformlyOn_iff]
    intro u hu
    filter_upwards [hb.eventually_lt_const hu, hsm.field, hpos] with ε h1 h2 hε z hz
    refine lt_of_le_of_lt ?_ h1
    rw [edist_comm, edist_eq_enorm_sub]
    refine le_trans (le_of_eq ?_) (enorm_integral_mark_le hZ2 e h2.measurable_supNormOn
      (f := fun ω => (ε ^ 2)⁻¹ • mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ z
        - c₀ ^ 2 • fderiv ℝ (ψ a ω) z (ψ b ω z))
      fun ω => enorm_le_supNormOn (f := fun x => (ε ^ 2)⁻¹ • mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ x
        - c₀ ^ 2 • fderiv ℝ (ψ a ω) x (ψ b ω x)) hz)
    simp only [hin e _ z (hKD hz)]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((i1 ε hε z hz).const_mul _) ((i2 z hz).const_mul _)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [inner_sub_right, real_inner_smul_right]
    ring
  · have hsm := main (tsupport φ) hφD hφc p hp
    have hC : (∫⁻ z in tsupport φ, ‖∑ i, fderiv ℝ φ z (EuclideanSpace.single i 1) i‖ₑ) * ‖e‖ₑ ≠ ∞ :=
      ENNReal.mul_ne_top
        ((continuous_div hφ).continuousOn.integrableOn_compact hφc).2.ne enorm_ne_top
    refine (hsm.small.const_mul (c := fun _ => _) (by linarith) hC (Eventually.of_forall fun _ => le_rfl)
      (hsm.field.mono fun _ h => h.measurable_supNormOn)).mono (by linarith) ?_
    filter_upwards [hpos] with ε hε ω
    have e1 : distGradPairing D φ (fun z => fderiv ℝ (fun y => ⟪e, ψ a ω y⟫) z (ψ b ω z))
        = distGradPairing D φ (fun z => ⟪e, fderiv ℝ (ψ a ω) z (ψ b ω z)⟫) := by
      simp only [distGradPairing]
      congr 1
      refine setIntegral_congr_fun hD.measurableSet fun z hz => ?_
      simp only [hin e ω z hz]
    rw [e1]
    exact enorm_pairing_sub_le hD hφ hφc hφD e ((hU ε hε).1.continuousOn ω) (hL.continuousOn ω) _ _

end MatrixChaos
