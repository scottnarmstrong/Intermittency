module

public import IntermittentField.Inviscid.MeasureProps.Props.Cone
import IntermittentField.Inviscid.Measure.Assembly.Entry
import IntermittentField.Inviscid.Measure.Assembly.Sign

/-!
# Positive semidefiniteness of an energy measure (Theorem 3.1(d), first clause)

Almost surely `μ_ω(E)` is positive semidefinite for every Borel `E`: the approximants `A^ν(g)` are
symmetric (positive semidefinite for `g ≥ 0`), hence so are `∫ g dμ` for a countable dense family of
`g` (`ivprop_ae_mem`), hence for all continuous `g` (`ivprop_mem_of_dense`), hence for the sets.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The quadratic form `Z ↦ ξᵗ Z ξ` as a continuous linear functional on matrices. -/
@[expose] noncomputable def ivprop_quad (ξ : Fin d → ℝ) : Mat d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ star ξ ⬝ᵥ (Z *ᵥ ξ)
      map_add' := fun Z W ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c Z ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

omit [NeZero d] in
theorem ivprop_quad_apply (ξ : Fin d → ℝ) (Z : Mat d) : ivprop_quad ξ Z = star ξ ⬝ᵥ (Z *ᵥ ξ) := rfl

/-- The antisymmetric entry functional `Z ↦ Z_{ab} - Z_{ba}`. -/
@[expose] noncomputable def ivprop_asym (a b : Fin d) : Mat d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) a) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) b)

omit [NeZero d] in
theorem ivprop_asym_apply (a b : Fin d) (Z : Mat d) : ivprop_asym a b Z = Z a b - Z b a := rfl

omit [NeZero d] in
/-- `L ∫ g dμ = ∫ g d(L ∘ μ)` for a matrix-valued measure carried by a compact set. -/
theorem ivprop_comp_integral {K : Set (Vec d)} (hK : IsCompact K) {m : VectorMeasure (Vec d) (Mat d)}
    (hm : ∀ E, MeasurableSet E → m E = m (E ∩ K)) (L : Mat d →L[ℝ] ℝ) {g : Vec d → ℝ}
    (hg : Continuous g) :
    L (∫ᵛ x, g x ∂•m) = ∫ᵛ x, g x ∂•(m.mapRange L.toAddMonoidHom L.continuous) :=
  ivmeasA_integral_comp hK hm L hg

/-- **Theorem 3.1(d), first clause**: almost surely `μ_ω(E)` is positive semidefinite for every
Borel set `E`. -/
theorem ivprop_psd (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  obtain ⟨f, hfc, hdense⟩ := ivuniq_exists_dense hK
  have hH (n) := ivprop_ae_mem M hμ (hfc n) ivprop_isClosed_hermitian fun ν ω ↦ by
    ext a b
    simp [Matrix.conjTranspose_apply, ivprop_A_symm M ν ω (f n) b a]
  have hP (n) := ivprop_ae_mem M hμ (hfc n).abs ivprop_isClosed_posSemidef fun ν ω ↦
    ivprop_A_posSemidef M ν ω (hfc n).abs fun x ↦ abs_nonneg _
  filter_upwards [ae_all_iff.2 hH, ae_all_iff.2 hP] with ω hH hP E hE
  have hsupp := hμ.1 ω
  have hHg (g : Vec d → ℝ) (hg : Continuous g) : (∫ᵛ x, g x ∂•μ ω).IsHermitian :=
    ivprop_mem_of_dense (G := {g | Continuous g}) hK hsupp ivprop_isClosed_hermitian hfc
      (fun g hg ↦ hdense g hg) hH hg hg
  have hPg (g : Vec d → ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) : (∫ᵛ x, g x ∂•μ ω).PosSemidef :=
    ivprop_mem_of_dense (G := {g | Continuous g ∧ ∀ x, 0 ≤ g x}) hK hsupp ivprop_isClosed_posSemidef
      (fun n ↦ (hfc n).abs) (fun g hg δ hδ ↦ by
        obtain ⟨n, hn⟩ := hdense g hg.1 δ hδ
        refine ⟨n, fun x hx ↦ ?_⟩
        have := abs_abs_sub_abs_le_abs_sub (g x) (f n x)
        rw [abs_of_nonneg (hg.2 x)] at this
        exact this.trans (hn x hx)) hP ⟨hg, hg0⟩ hg
  have hHE : (μ ω E).IsHermitian := by
    ext a b
    have h0 : (μ ω).mapRange (ivprop_asym a b).toAddMonoidHom (ivprop_asym a b).continuous = 0 := by
      refine ivuniq_ext _ _ fun g ↦ ?_
      refine (ivprop_comp_integral hK hsupp (ivprop_asym a b) g.continuous).symm.trans ?_
      refine Eq.trans ?_ VectorMeasure.integral_zero_vectorMeasure.symm
      rw [ivprop_asym_apply]
      have := (hHg g g.continuous).apply a b
      simp only [star_trivial] at this
      rw [this, sub_self]
    have := congrArg (fun m ↦ m E) h0
    have h1 : (μ ω E) a b - (μ ω E) b a = 0 := this
    show star ((μ ω E) b a) = (μ ω E) a b
    rw [star_trivial]
    linarith
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hHE, fun ξ ↦ ?_⟩
  have := ivmeasA_nonneg_of_integral ((μ ω).mapRange (ivprop_quad ξ).toAddMonoidHom
    (ivprop_quad ξ).continuous) (fun g hg ↦ ?_) hE
  · exact this
  · rw [← ivprop_comp_integral hK hsupp (ivprop_quad ξ) g.continuous, ivprop_quad_apply]
    exact (hPg g g.continuous hg).dotProduct_mulVec_nonneg ξ

end IntermittentField
