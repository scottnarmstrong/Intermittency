module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess
public import ScalarMultifractal.Constancy.ANStar.Defs
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import Mathlib.Probability.Independence.Basic
import IntermittentField.Frozen.isEnergyMeasure_ae_eq
import QuenchedIntermittency.Ext.Flat.AllScales
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Constancy.ANStar.Laws
import ScalarMultifractal.Constancy.ANStar.ZeroOne
import ScalarMultifractal.Constancy.Alternative
import ScalarMultifractal.Constancy.Directions
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Thin.Envelope.PositiveMass

/-! # Laws with (AN*) (Proposition 10.6)

Source: `sections/10-typical.tex:113-124`. Part (a) is `ANStar/Laws.lean`. For part (b), the zero-one law
of `ANStar/ZeroOne.lean` holds for all classes of measures determined by the null sets. The class `{0}`
gives the zero-one law for the mass, so that a positive probability of positive mass is enough, and the
classes of the dimensions give the constants as in Theorem 3.16. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open ScalarMultifractal.Constancy QuenchedIntermittency.Flat
open scoped ENNReal

namespace ScalarMultifractal

variable {d : ℕ}

/-- Under (AN) every nonempty open subset of the central cube has positive mass. -/
private theorem exists_mass_pos_of_AN (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ V : Set (Vec d), IsOpen V → V.Nonempty → V ⊆ cube 0 (-2) →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V := by
  obtain ⟨γA, hγA, H⟩ := qinoflat_ae_all_scales_energy_support d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot hAN μ hμ V hV hVn hVA s ↦ ?_⟩
  obtain ⟨hex, h⟩ := H γ hγ hle M hM hrot (.inl hAN)
  choose ν hν using hex
  filter_upwards [h ν hν, isEnergyMeasure_ae_eq M 0 hμ (hν 0)] with ω hω he
  rw [he]
  cases s with
  | none =>
    exact ENNReal.ofReal_pos.2 ((hω 0 (Pi.single 0 1) (by simp)).2 ⟨V, hV⟩ hVn hVA).2.2.2.trace_pos
  | some ξ =>
    have h0 := hω 0 ξ.1 (ne_of_apply_ne Book.Ch02.vecNorm (by rw [ξ.2]; simp [Book.Ch02.vecNorm]))
    exact ENNReal.ofReal_pos.2 (h0.2 ⟨V, hV⟩ hVn hVA).2.2.1

/-- **Theorem 3.16 under (AN*)** (Proposition 10.6(b)); the clauses are those of
`ANStar_laws_and_constancy`. -/
private theorem constancy_of_ANStar (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyANStar M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ V : Set (Vec d), IsOpen V → V.Nonempty → V ⊆ cube 0 0 →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (NullMeasurableSet {ω | 0 < energyCellMass s (μ ω) V} M.P.toMeasure ∧
          (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 0 ∨
            M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1) ∧
          ((V = cube 0 0 ∨ V = cube 0 (-2) ∨ (HasPropertyAN M ∧ V ⊆ cube 0 (-2))) →
            ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V)) ∧
        (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1 →
          ∃ a b c e : EReal, ∀ᵐ ω ∂M.P.toMeasure,
            ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              ∀ t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
                (t = s ∨ (t = none ∧ (V = cube 0 0 ∨ V = cube 0 (-2)))) →
                ∃ hne : (energyMeasureOf t (μ ω) hA).restrict V ≠ 0,
                  lowerDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = a ∧
                  upperDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = b ∧
                  lowerDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = c ∧
                  upperDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = e) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ae_or_ae_not_of_ANStar d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := positive_mass_prob d hd cstar hcstar (3 / 4) (by norm_num)
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_mass_pos_of_AN d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), ?_⟩
  intro γ hγ hle M hM hrot hAN μ hμ V hVo hVn hVD s
  simp only [le_min_iff] at hle
  have hV := hVo.measurableSet
  obtain ⟨κ, hκ, hκm, hκ0, hκA⟩ := exists_family M hμ
  have h := dimensions_of_zero_or_one M hrot hμ hκ hκm hκ0 hκA hV (fun I hI t ↦
    H₁ γ hγ hle.1.1 M hM hrot hAN μ hμ κ hκ hκ0 hκA I hI.toIsNullClass V hV t
      (hI.meas (fun _ ↦ inferInstance) (measurable_restrict_family hV (hκm t)) Metric.isBounded_closedBall
        fun ω ↦ Measure.restrict_le_self.absolutelyContinuous (hκ0 t ω))) s
  refine ⟨⟨h.1.1, h.1.2, ?_⟩, h.2⟩
  rintro (rfl | rfl | ⟨hAN', hVA⟩)
  · filter_upwards [H₂ γ hγ hle.1.2 M hM hrot μ hμ] with ω ⟨hA, h⟩
    rw [← energyMeasureOf_apply s hA hV]
    exact (h s).2.2
  · refine (mem_ae_iff_prob_eq_one₀ h.1.1).2 (h.1.2.resolve_left fun h0 ↦ ?_)
    obtain ⟨-, h'⟩ := H₃ γ hγ hle.2.1 M hM hrot μ hμ s
    exact absurd (h'.trans_eq h0) (by norm_num)
  · exact H₄ γ hγ hle.2.2 M hM hrot hAN' μ hμ V hVo hVn hVA s

/-- **Proposition 10.6 (laws with (AN*)).**

(a) A law has the properties (AN) and (AN*) in each of three cases: `j_0` is a centred Gaussian field
(*Quenched intermittency*, Proposition 3.6(a)); `j_0 = g_0 + r_0` with `g_0`, `r_0` independent, `g_0` centred
Gaussian and the support of the law of `r_0` contained in that of `g_0` (Proposition 3.6(b));
`j_0 = Σ_i W_i F_i` with `(F_i)` a deterministic countable locally finite family of `C²` skew fields and
independent real random variables `W_i` whose laws have no atoms. The last two decompositions are realized on
some probability space carrying a field `j` of the law of `j_0`.

(b) `γ_A` is an existential constant of the data `d`, `c_*`. For `γ ≤ γ_A` and a law with (AN*), the
conclusions of Theorem 3.16 hold, in the form of `dimension_constancy`, for `μ = τ` or `μ = μ_ξ` and `V ⊆ D`
nonempty and open: `ℙ[μ(V) > 0] ∈ {0, 1}` (the event is null-measurable); if the probability is one, the
lower and upper Hausdorff and packing dimensions of `μ|_V` are almost surely constant, and for
`V ∈ {D, A_*}` the constants are those of `τ|_V`. The positivity clause is: `μ(V) > 0` almost surely for
`V ∈ {D, A_*}`, and for every nonempty open `V ⊆ A_*` if the law also has (AN). -/
theorem ANStar_laws_and_constancy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ((∀ M : ABKModel d, IsCentredGaussianProcess
        (fun (t : Vec d × Fin d × Fin d) (ω : ℤ → ShellField d) ↦ (ω 0).val.1 t.1 t.2.1 t.2.2)
        M.P.toMeasure → HasPropertyAN M ∧ HasPropertyANStar M) ∧
      (∀ (M : ABKModel d) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (j g r : Ω' → ShellField d), Measurable j → Measurable g → Measurable r →
        P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0) →
        (∀ ω' x, (j ω').val.1 x = (g ω').val.1 x + (r ω').val.1 x) → IndepFun g r P' →
        IsCentredGaussianProcess
          (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').val.1 t.1 t.2.1 t.2.2) P' →
        (P'.map r).support ⊆ (P'.map g).support → HasPropertyAN M ∧ HasPropertyANStar M) ∧
      ∀ (M : ABKModel d) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (I : Type) [Countable I] (W : I → Ω' → ℝ) (F : I → ShellField d) (j : Ω' → ShellField d),
        (∀ i, Measurable (W i)) → Measurable j → P'.map j = M.P.toMeasure.map (fun ω ↦ ω 0) →
        (∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i).val.1 x ≠ 0}.Finite) →
        (∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').val.1 x = ∑' i, W i ω' • (F i).val.1 x) →
        iIndepFun W P' → (∀ i, NullSingletonClass (P'.map (W i))) →
        HasPropertyAN M ∧ HasPropertyANStar M) ∧
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyANStar M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ V : Set (Vec d), IsOpen V → V.Nonempty → V ⊆ cube 0 0 →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (NullMeasurableSet {ω | 0 < energyCellMass s (μ ω) V} M.P.toMeasure ∧
          (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 0 ∨
            M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1) ∧
          ((V = cube 0 0 ∨ V = cube 0 (-2) ∨ (HasPropertyAN M ∧ V ⊆ cube 0 (-2))) →
            ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) V)) ∧
        (M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) V} = 1 →
          ∃ a b c e : EReal, ∀ᵐ ω ∂M.P.toMeasure,
            ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
              ∀ t : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
                (t = s ∨ (t = none ∧ (V = cube 0 0 ∨ V = cube 0 (-2)))) →
                ∃ hne : (energyMeasureOf t (μ ω) hA).restrict V ≠ 0,
                  lowerDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = a ∧
                  upperDimH ((energyMeasureOf t (μ ω) hA).restrict V) hne = b ∧
                  lowerDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = c ∧
                  upperDimP ((energyMeasureOf t (μ ω) hA).restrict V) hne = e) := by
  have : NeZero d := ⟨by omega⟩
  exact ⟨⟨fun M hG ↦ ANStar_of_gaussian M hG,
    fun M _ _ _ _ _ _ _ hj hg hr hlaw hsum hind hG hs ↦
      ANStar_of_gaussian_add M hj hg hr hlaw hsum hind hG hs,
    fun M _ _ _ _ _ _ _ _ _ hW hj hlaw hfin hsum hind hat ↦
      ANStar_of_frames M hW hj hlaw hfin hsum hind hat⟩, constancy_of_ANStar d hd cstar hcstar⟩

end ScalarMultifractal
