module

public import IntermittentField.Propagation.Law.Meas
public import IntermittentField.Propagation.Semigroup.Basic
public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Propagation.Law.Model
import IntermittentField.Propagation.Law.Bcf
import IntermittentField.Propagation.Law.Time
import IntermittentField.Propagation.Law.Semi
import IntermittentField.Propagation.Law.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Two copies: the weak limit of the laws of the pairs of tuples

`∫ f dμ_{m_N} → ∫_A ∫_ω f (A F_t(ω))` for `f ∈ C_c^∞` (`04:164`–`04:185`, `N = 2`). -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped NNReal ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction ContDiff

namespace IntermittentField

variable {d r : ℕ}

theorem pglaw_two_weak (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hκ : 2 / 3 < κ) (hr : r ≠ 0) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    {M : ℕ → ABKModel d} {R : ℝ} {j₁ : ℕ} {nflat m m₀ : ℕ → ℤ} {D : ℕ → Design d r}
    (hna : ∀ N j, nflat N ≤ (D N).slot j)
    (hR : ∀ N, molecularRatio (M N).nu (γ N) cstar (nflat N + 2) ≤ R)
    (hm₀ : ∀ N, m₀ N = if (D N).ambient + 2 + ((j₁ : ℤ) - 1) * blockLength κ (γ N) ≤ m N then
        m N - blockLength κ (γ N) * ((m N - ((D N).ambient + 2 + ((j₁ : ℤ) - 1) *
          blockLength κ (γ N))) / blockLength κ (γ N)) else m N)
    (hm : ∀ N, (D N).ambient + 2 ≤ m N) (hma : ∀ N, (D N).ambient + 2 ≤ m₀ N)
    {e : ℝ} (he : 0 ≤ e)
    (hone : ∀ᶠ N in atTop, ∀ s : ℤ, s ≤ m N → (D N).ambient + 2 + j₁ * blockLength κ (γ N) ≤ s →
      ∀ g : (Fin 2 → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ⊤ →
        |∫ x, g x ∂pglawTwo (M N) (D N) s - ∫ x, g x ∂pglawTwo (M N) (D N) (s - blockLength κ (γ N)) -
          (Real.log (profile (M N).nu (γ N) cstar (s : ℝ)) -
            Real.log (profile (M N).nu (γ N) cstar ((s - blockLength κ (γ N) : ℤ) : ℝ))) *
            ∫ x, pgsemiL g x ∂pglawTwo (M N) (D N) (s - blockLength κ (γ N))| ≤
          e * γ N * (pgsemiNorm g).toReal)
    {t : ℝ} (hτ : Tendsto (fun N ↦ Real.log (profile (M N).nu (γ N) cstar (m N : ℝ) /
      profile (M N).nu (γ N) cstar (m₀ N : ℝ))) atTop (𝓝 t))
    {π₀ : Measure ((Fin r → Mat d) × (Fin r → Mat d))}
    (hπ₀ : ∀ g : ((Fin r → Mat d) × (Fin r → Mat d)) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ U, g U ∂designPairLaw (M N) (D N) (m₀ N) (hma N)) atTop (𝓝 (∫ U, g U ∂π₀)))
    {f : (Fin r → Mat d) × (Fin r → Mat d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Tendsto (fun N ↦ ∫ U, f U ∂designPairLaw (M N) (D N) (m N) (hm N)) atTop
      (𝓝 (∫ A, ∫ w, f ((fun j ↦ A.1 j * MatrixChaos.brownianSL hG t.toNNReal w.1),
        (fun j ↦ A.2 j * MatrixChaos.brownianSL hG t.toNNReal w.2)) ∂P₀.prod P₀ ∂π₀)) := by
  have hna' : ∀ N, nflat N ≤ (D N).ambient := fun N ↦
    (hna N ⟨0, Nat.pos_of_ne_zero hr⟩).trans ((D N).slot_le _)
  let f' : (Fin 2 → Fin r → Mat d) → ℝ := fun V ↦ f (V 0, V 1)
  have hf4 : ContDiff ℝ 4 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hf' : ContDiff ℝ 4 f' :=
    hf4.comp ((contDiff_apply ℝ (Fin r → Mat d) 0).prodMk (contDiff_apply ℝ (Fin r → Mat d) 1))
  have hfc' : HasCompactSupport f' :=
    hfc.comp_homeomorph (Homeomorph.finTwoArrow (X := Fin r → Mat d))
  have hn' := pglaw_norm_ne_top hf' hfc'
  obtain ⟨g, hg⟩ := pglaw_semi_bcf hd (by norm_num) hG t.toNNReal hf' hn'
  have key := pglaw_model d hd hc hκ (n := 2) le_rfl hG hγ hγ0 (fun N ↦ (M N).nu_pos.le)
    (R := R) (j₁ := j₁) (nflat := nflat) (a := fun N ↦ (D N).ambient) (m := m) (m₀ := m₀) hna' hR
    hm₀ hma (fun N s ↦ pglawTwo (M N) (D N) s) he hone hτ
    (π' := π₀.map (fun U : (Fin r → Mat d) × (Fin r → Mat d) ↦ (![U.1, U.2] : Fin 2 → Fin r → Mat d)))
    ?_ hf' hn'
  · have hL (N : ℕ) : ∫ x, f' x ∂pglawTwo (M N) (D N) (m N) =
        ∫ U, f U ∂designPairLaw (M N) (D N) (m N) (hm N) :=
      pglawTwo_integral (M N) (D N) (hm N) hf'.continuous
    have hRr : ∫ x, pgsemiP hG t.toNNReal f' x ∂π₀.map (fun U : (Fin r → Mat d) × (Fin r → Mat d) ↦
          (![U.1, U.2] : Fin 2 → Fin r → Mat d)) =
        ∫ A, ∫ w, f ((fun j ↦ A.1 j * MatrixChaos.brownianSL hG t.toNNReal w.1),
          (fun j ↦ A.2 j * MatrixChaos.brownianSL hG t.toNNReal w.2)) ∂P₀.prod P₀ ∂π₀ := by
      have : pgsemiP hG t.toNNReal f' = ⇑g := funext fun V ↦ (hg V).symm
      rw [this, integral_map pglawTwo_measurable.aemeasurable
        (pglaw_measurable g.continuous).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
      show g ![A.1, A.2] = _
      rw [hg]
      exact pglaw_semi_two hG t.toNNReal f A
    simpa only [hL, hRr] using key
  · intro g'
    have e1 (N : ℕ) : ∫ x, g' x ∂pglawTwo (M N) (D N) (m₀ N) =
        ∫ U, g' ![U.1, U.2] ∂designPairLaw (M N) (D N) (m₀ N) (hma N) :=
      pglawTwo_integral (M N) (D N) (hma N) g'.continuous
    have e2 : ∫ x, g' x ∂π₀.map (fun U : (Fin r → Mat d) × (Fin r → Mat d) ↦
        (![U.1, U.2] : Fin 2 → Fin r → Mat d)) = ∫ U, g' ![U.1, U.2] ∂π₀ :=
      integral_map pglawTwo_measurable.aemeasurable (pglaw_measurable g'.continuous).aestronglyMeasurable
    simp only [e1, e2]
    exact hπ₀ (g'.compContinuous ⟨fun U ↦ ![U.1, U.2], continuous_pi fun i ↦ by
      fin_cases i <;> simp [continuous_fst, continuous_snd]⟩)

end IntermittentField
