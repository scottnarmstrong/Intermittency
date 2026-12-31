module

public import AZCondensed.Frozen.Defs.solutionZeroTrace
import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Prelim.DirichletMap.Linearity

/-! Linearity and Borel measurability of the Dirichlet map. -/

public section

open MeasureTheory Homogenization
open DivergenceFormProcess.Form
open scoped Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

/-- Lemma 2.3. The zero-trace part of F is linear and jointly Borel; the affine lift is linear and
continuous in the slope. -/
theorem dirichlet_map_linear_measurable [NeZero d]
    (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U) :
    (∀ (a : CoeffField d) (ha : IsUniformlyElliptic U a),
      IsLinearMap ℝ (fun t : Vec d × VectorL2 U ↦ solutionZeroTrace U hU a ha t.1 t.2)) ∧
    (let A := {a : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U a}
     @Measurable (Vec d × VectorL2 U × A) (ZeroTraceSobolev U) (borel _) (borel _)
       (fun t ↦ solutionZeroTrace U hU t.2.2.1 t.2.2.2 t.1 t.2.1)) ∧
    ∀ (a : CoeffField d) (_ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U),
      ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w :=
  by
    refine ⟨?_, ?_, fun _ ha ξ g ↦ existsUnique_isWeakSolution hU ha ξ g⟩
    · intro a ha
      constructor
      · intro x y
        simpa only [Prod.fst_add, Prod.snd_add, one_smul] using (DirichletMap.solution_smul_add hU ha 1 x.1 y.1 x.2 y.2).1
      · rintro c ⟨ξ, f⟩
        have hzero : solutionZeroTrace U hU a ha 0 0 = 0 := by
          have h := (DirichletMap.solution_smul_add hU ha 1
            (0 : Vec d) 0 (0 : VectorL2 U) 0).1
          have he : solutionZeroTrace U hU a ha 0 0 =
              solutionZeroTrace U hU a ha 0 0 + solutionZeroTrace U hU a ha 0 0 := by
            simpa only [one_smul, add_zero] using h
          exact add_left_cancel (he.symm.trans (add_zero _).symm)
        change solutionZeroTrace U hU a ha (c • ξ) (c • f) = _
        simpa only [add_zero, hzero] using
          (DirichletMap.solution_smul_add hU ha c ξ 0 f 0).1
    · let D := Model.DirichletData U
      let F (t : D) : ZeroTraceSobolev U := solutionZeroTrace U hU t.2.2.1 t.2.2.2 t.1 t.2.1
      let : MeasurableSpace D := borel _
      let : BorelSpace D := ⟨rfl⟩
      let : MeasurableSpace (ZeroTraceSobolev U) := borel _
      let : BorelSpace (ZeroTraceSobolev U) := ⟨rfl⟩
      let : MeasurableSpace (h1GraphClosedSubmodule (U := U)) := borel _
      let : BorelSpace (h1GraphClosedSubmodule (U := U)) := ⟨rfl⟩
      let : MeasurableSpace (ScalarL2 U × HilbertVectorL2 U) := borel _
      let : BorelSpace (ScalarL2 U × HilbertVectorL2 U) := ⟨rfl⟩
      let : MeasurableSpace (zeroTraceAmbient (U := U)) := borel _
      let : BorelSpace (zeroTraceAmbient (U := U)) := ⟨rfl⟩
      have hA : Continuous (fun ξ : Vec d ↦ ((Model.dirichletAffine hU ξ).toScalarL2,
          (Model.dirichletAffine hU ξ).gradToHilbertVectorL2)) := by
        let L : Vec d →ₗ[ℝ] ScalarL2 U × HilbertVectorL2 U :=
          { toFun := fun ξ ↦ ((Model.dirichletAffine hU ξ).toScalarL2,
              (Model.dirichletAffine hU ξ).gradToHilbertVectorL2)
            map_add' := by
              intro x y
              have h : Model.dirichletAffine hU (x + y) =
                  Model.dirichletAffine hU x + Model.dirichletAffine hU y := by
                ext z
                · simpa [Model.dirichletAffine, vecDot] using vecDot_add_left x y z
                · simp [Model.dirichletAffine]
              simp only [h, H1Function.toScalarL2_add, H1Function.gradToHilbertVectorL2_add,
                Prod.mk_add_mk]
            map_smul' := by
              intro c x
              have h : Model.dirichletAffine hU (c • x) = c • Model.dirichletAffine hU x := by
                ext z
                · simpa [Model.dirichletAffine, vecDot, smul_eq_mul] using vecDot_smul_left c x z
                · simp [Model.dirichletAffine]
              simp only [h, H1Function.toScalarL2_smul, H1Function.gradToHilbertVectorL2_smul,
                RingHom.id_apply, Prod.smul_mk] }
        exact L.continuous_of_finiteDimensional
      have hG := (continuous_subtype_val : Continuous (fun u :
        h1GraphClosedSubmodule (U := U) ↦ u.val)).measurable.comp (Model.dirichlet_map_borel hU).2
      have hmeas : Measurable (fun t : D ↦ (zeroTraceAmbientEquiv (U := U)) (F t).val) := by
        have h := hG.sub ((hA.comp continuous_fst).measurable)
        convert h using 1
        funext t
        let P := (ZeroTraceSobolev.toL2 (F t), ZeroTraceSobolev.gradient (F t))
        let A := ((Model.dirichletAffine hU t.1).toScalarL2,
          (Model.dirichletAffine hU t.1).gradToHilbertVectorL2)
        change P = A + P - A
        exact (add_sub_cancel_left A P).symm
      have hsub : Measurable (fun t : D ↦
          (F t).val : D → zeroTraceAmbient (U := U)) :=
        (zeroTraceAmbientEquiv (U := U)).symm.continuous.measurable.comp hmeas
      change @Measurable D (ZeroTraceSobolev U) _ (borel _) F
      rw [show borel (ZeroTraceSobolev U) =
        MeasurableSpace.comap (fun w : ZeroTraceSobolev U ↦ w.val) (borel _) from borel_comap]
      exact measurable_comap_iff.mpr hsub

end AZCondensed
