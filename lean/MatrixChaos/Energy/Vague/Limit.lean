module

public import MatrixChaos.Common.Radon.Representation
import MatrixChaos.Energy.Vague.Tests

/-! Reconstruction of a positive matrix-valued Radon measure from convergence on
countably many tests. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped CompactlySupported

namespace MatrixChaos.Energy

variable {d : ℕ}

private theorem vague_posSemidef_of_tendsto {T : Type*} {l : Filter T} [NeBot l]
    {M : T → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hM : Tendsto M l (𝓝 A)) (h : ∀ t, (M t).PosSemidef) : A.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun e => ?_
  · have h₁ := ((continuous_id.matrix_elem j i).tendsto A).comp hM
    have h₂ := ((continuous_id.matrix_elem i j).tendsto A).comp hM
    rw [star_trivial]
    refine tendsto_nhds_unique h₁ (h₂.congr fun t => ?_)
    simpa only [Function.comp_apply, id_eq, star_trivial] using ((h t).isHermitian.apply i j).symm
  · rw [star_trivial]
    have hc : Continuous fun B : Matrix (Fin d) (Fin d) ℝ => e ⬝ᵥ (B *ᵥ e) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.tendsto A).comp hM)
    intro t
    simpa only [star_trivial, Function.comp_apply] using (h t).dotProduct_mulVec_nonneg e

/-- For positive matrix-valued functionals, convergence on a fixed countable
family of nonnegative tests suffices for vague convergence to a Radon measure. -/
theorem exists_matrix_vague_convergence_tests (hd : 0 < d) :
    ∃ g : ℕ ⊕ (ℕ × ℕ) → C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ n, 0 ≤ g n) ∧
      ∀ {T : Type} (l : Filter T) [NeBot l]
        (L : T → C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ),
        (∀ t (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)), 0 ≤ f → (L t f).PosSemidef) →
        (∀ n, ∃ A : Matrix (Fin d) (Fin d) ℝ, Tendsto (fun t => L t (g n)) l (𝓝 A)) →
        ∃ (ν : Measure (EuclideanSpace ℝ (Fin d)))
          (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
          IsSymPosRadon ν dens ∧
          ∀ f : C_c(EuclideanSpace ℝ (Fin d), ℝ),
            Tendsto (fun t => L t f) l (𝓝 (matrixIntegral ν fun x => f x • dens x)) := by
  obtain ⟨g, hg, htests⟩ := exists_vague_convergence_tests (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨g, hg, ?_⟩
  intro T l _ L hpos hgL
  let tr := Matrix.traceLinearMap (Fin d) ℝ ℝ
  let entry (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) i)
  have hc : Continuous tr := by
    change Continuous fun A : Matrix (Fin d) (Fin d) ℝ => ∑ i, A i i
    exact continuous_finsetSum Finset.univ fun i _ => continuous_id.matrix_elem i i
  have ht := htests l (fun t => tr.comp (L t))
    (fun t f hf => (hpos t f hf).trace_nonneg)
    (fun n => by
      obtain ⟨A, hA⟩ := hgL n
      exact ⟨tr A, (hc.tendsto A).comp hA⟩)
  have he (i j : Fin d) := htests l (fun t => (tr + entry i j).comp (L t)) (by
    intro t f hf
    change 0 ≤ (L t f).trace + L t f i j
    linarith [(neg_le_abs (L t f i j)).trans (posSemidef_abs_apply_le_trace (hpos t f hf) i j)])
    (fun n => by
      obtain ⟨A, hA⟩ := hgL n
      exact ⟨tr A + A i j, ((hc.add (continuous_id.matrix_elem i j)).tendsto A).comp hA⟩)
  have hentry (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (i j : Fin d) :
      ∃ a : ℝ, Tendsto (fun t => L t f i j) l (𝓝 a) := by
    obtain ⟨b, hb⟩ := ht f
    obtain ⟨c, hcf⟩ := he i j f
    have h := hcf.sub hb
    change Tendsto (fun t => (L t f).trace + L t f i j - (L t f).trace) l (𝓝 (c - b)) at h
    exact ⟨c - b, h.congr fun _ => add_sub_cancel_left _ _⟩
  classical
  choose v hv using hentry
  have hl (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
      Tendsto (fun t => L t f) l (𝓝 (Matrix.of (v f))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hv f i j
  let Λ : C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun f => Matrix.of (v f)
      map_add' := fun f g => tendsto_nhds_unique (hl (f + g)) (by
        simpa only [map_add] using (hl f).add (hl g))
      map_smul' := fun c f => tendsto_nhds_unique (hl (c • f)) (by
        simpa only [map_smul, RingHom.id_apply] using (hl f).const_smul c) }
  obtain ⟨ν, dens, hν, hrep⟩ := exists_isSymPosRadon_of_posFunctional hd Λ
    (fun f hf => vague_posSemidef_of_tendsto (hl f) fun t => hpos t f hf)
  refine ⟨ν, dens, hν, fun f => ?_⟩
  rw [← hrep f]
  exact hl f

end MatrixChaos.Energy
