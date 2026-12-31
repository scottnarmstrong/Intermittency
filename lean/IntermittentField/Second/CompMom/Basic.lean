module

public import IntermittentField.Frozen.Defs.IsSingleShellMap
import IntermittentField.Second.Law.Basic
import IntermittentField.Second.Meas.Basic

/-! # Single-shell maps: measurability and pull-back

`sections/10-second.tex:79-83`. The `C¹(K)` norm of a measurable family of maps which are `C¹` on `D` is
measurable (`sbmom_measurable_c1NormOn`), in particular the error of (e.F.maps) (`sbmom_measurable_err`) and
the potential of a measurable family of shells (`sbmom_measurable_c1Norm_shell`). Hence a single-shell map
pulls back along a measure-preserving map of the extra randomness (`sbmom_lift`), for instance a projection of
a product of probability spaces.
-/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The sup of the norm of a continuous function over `K` is the sup over a dense subset of `K`. -/
private theorem sbmom_biSup_eq {α E : Type*} [TopologicalSpace α] [SeminormedAddGroup E]
    {g : α → E} {t K : Set α} (hg : ContinuousOn g K) (ht : t ⊆ K) (hKt : K ⊆ closure t) :
    (⨆ x ∈ K, ‖g x‖ₑ) = ⨆ x ∈ t, ‖g x‖ₑ := by
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (biSup_mono ht)
  have h : g x ∈ closure (g '' t) := ((hg x hx).mono ht).mem_closure_image (hKt hx)
  refine closure_minimal (t := {y : E | ‖y‖ₑ ≤ ⨆ z ∈ t, ‖g z‖ₑ}) (image_subset_iff.2 fun y hy ↦ ?_)
    (isClosed_le continuous_enorm continuous_const) h
  exact le_iSup₂ (f := fun z (_ : z ∈ t) ↦ ‖g z‖ₑ) y hy

/-- The `C¹(K)` norm, `K ⊆ D`, of a measurable family of maps which are `C¹` on `D` is
measurable. -/
theorem sbmom_measurable_c1NormOn {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Vec d → Vec d}
    (hf : ∀ x, Measurable fun ω ↦ f ω x)
    (hfC : ∀ ω, ContDiffOn ℝ 1 (f ω) (cube (0 : Vec d) 0)) {K : Set (Vec d)}
    (hKD : K ⊆ cube (0 : Vec d) 0) : Measurable fun ω ↦ c1NormOn K (f ω) := by
  have hD : IsOpen (cube (0 : Vec d) 0) := (cube_isDomain (0 : Vec d) 0).1
  have happly (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) (v : Vec d) :
      Measurable fun ω ↦ fderiv ℝ (f ω) x v := by
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) ω ↦ (n : ℝ) • (f ω (x + (n : ℝ)⁻¹ • v) - f ω x))
      (fun n ↦ ((hf _).sub (hf _)).const_smul (n : ℝ)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    exact (((hfC ω).contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.lim v
      (c := fun n : ℕ ↦ (n : ℝ)) (by simpa using tendsto_natCast_atTop_atTop)
  have hfd (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) : Measurable fun ω ↦ fderiv ℝ (f ω) x := by
    have e : (fun ω ↦ fderiv ℝ (f ω) x) = fun ω ↦ ∑ i,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).smulRight
          (fderiv ℝ (f ω) x (Pi.single i 1)) := by
      funext ω
      refine ContinuousLinearMap.ext fun v ↦ ?_
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp
    rw [e]
    exact Finset.measurable_sum _ fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Vec d) (Vec d)
        (ContinuousLinearMap.proj i)).continuous.measurable.comp (happly x hx _)
  obtain ⟨t, htK, htc, hKt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have e : (fun ω ↦ c1NormOn K (f ω)) =
      fun ω ↦ (⨆ x ∈ t, ‖f ω x‖ₑ) + ⨆ x ∈ t, ‖fderiv ℝ (f ω) x‖ₑ := by
    funext ω
    rw [c1NormOn, sbmom_biSup_eq ((hfC ω).continuousOn.mono hKD) htK hKt,
      sbmom_biSup_eq (((hfC ω).continuousOn_fderiv_of_isOpen hD le_rfl).mono hKD) htK hKt]
  rw [e]
  exact (Measurable.biSup t htc fun x _ ↦ (hf x).enorm).add
    (Measurable.biSup t htc fun x hx ↦ (hfd x (hKD (htK hx))).enorm)

/-- `‖ψ‖_{C¹(K)}`, `K ⊆ D`, for the potential `ψ` of a measurable family of shells, is
measurable. -/
theorem sbmom_measurable_c1Norm_shell [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → ShellField d}
    (hG : Measurable G) (k : ℕ) {K : Set (Vec d)} (hKD : K ⊆ cube (0 : Vec d) 0) :
    Measurable fun ω ↦ c1NormOn K (shellPotential fun y ↦ G ω ((3 : ℝ) ^ k • y)) :=
  sbmom_measurable_c1NormOn
    (fun _ ↦ (srmeas_joint k).1.comp (f := fun ω ↦ (G ω, _)) (hG.prodMk measurable_const))
    (fun ω ↦ srmeas_contDiffOn_potential ((G ω).contDiff_two.comp (contDiff_const_smul _))) hKD

variable [NeZero d] {M : ℕ → ABKModel d} {γ : ℕ → ℝ} {m : ℕ → ℤ} {k : ℕ} {c₀ : ℝ} {Ω' : Type}
  [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Φ : ℕ → Bool → (ℤ → ShellField d) → Ω' → Vec d → Vec d}

/-- The `C¹(K)` norm of `a (Φ − id) − c ψ^{[k]}` for a single-shell map `Φ` is measurable on
`ℙ_N ⊗ Q`. For `c = 0` this is the displacement; for `a = γ_N^{−1/2}`, `c = ±c₀`, it is the error
of (e.F.maps). -/
theorem sbmom_measurable_err (hΦ : IsSingleShellMap M γ m k c₀ Q Φ) (N : ℕ) (b : Bool) (a c : ℝ)
    {K : Set (Vec d)} (hKD : K ⊆ cube (0 : Vec d) 0) :
    Measurable fun q : (ℤ → ShellField d) × Ω' ↦ c1NormOn K (fun x ↦
      a • (Φ N b q.1 q.2 x - x) -
        c • shellPotential (fun y ↦ unitShell (γ N) (m N) k q.1 ((3 : ℝ) ^ k • y)) x) := by
  have e (ω : ℤ → ShellField d) : (fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)) =
      fun y ↦ srlawShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y) :=
    funext fun _ ↦ (srlawShell_apply _ _ _ _ _).symm
  simp only [e]
  refine sbmom_measurable_c1NormOn (fun x ↦ ?_) (fun q ↦ ?_) hKD
  · have hΦx : Measurable fun q : (ℤ → ShellField d) × Ω' ↦ Φ N b q.1 q.2 x :=
      (hΦ.2.1 N b).comp (measurable_id.prodMk measurable_const)
    have hG : Measurable fun G : ShellField d ↦
        shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)) x :=
      Measurable.of_eval fun a ↦ srmeas_value k (Pi.single a 1) x
    have hψ : Measurable fun q : (ℤ → ShellField d) × Ω' ↦ shellPotential
        (fun y ↦ srlawShell (γ N) (m N) k q.1 ((3 : ℝ) ^ k • y)) x :=
      hG.comp (f := fun q : (ℤ → ShellField d) × Ω' ↦ srlawShell (γ N) (m N) k q.1)
        ((measurable_srlawShell (γ N) (m N) k).comp measurable_fst)
    exact ((hΦx.sub_const x).const_smul a).sub (hψ.const_smul c)
  · exact (((hΦ.2.2.2.1 N b q.1 q.2).sub contDiffOn_id).const_smul a).sub
      ((srmeas_contDiffOn_potential ((srlawShell (γ N) (m N) k q.1).contDiff_two.comp
        (contDiff_const_smul _))).const_smul c)

/-- **Pull-back of a single-shell map** along a measure-preserving map `π` of the extra randomness
(in particular a projection of a product of probability spaces). -/
theorem sbmom_lift {Ω : Type} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    (hΦ : IsSingleShellMap M γ m k c₀ Q Φ) {π : Ω → Ω'} (hπ : MeasurePreserving π R Q) :
    IsSingleShellMap M γ m k c₀ R fun N b ω ω' ↦ Φ N b ω (π ω') := by
  refine ⟨hΦ.1, fun N b ↦ ?_, fun N b ω ω' ↦ hΦ.2.2.1 N b ω (π ω'),
    fun N b ω ω' ↦ hΦ.2.2.2.1 N b ω (π ω'), fun K hK hKD p hp b ↦ ?_⟩
  · exact (hΦ.2.1 N b).comp ((measurable_fst.fst.prodMk (hπ.measurable.comp measurable_fst.snd)
      ).prodMk measurable_snd)
  · refine (hΦ.2.2.2.2 K hK hKD p hp b).congr fun N ↦ ?_
    exact (((MeasurePreserving.id (M N).P.toMeasure).prod hπ).lintegral_comp
      ((sbmom_measurable_err hΦ N b _ _ hKD).pow_const p)).symm

end

end IntermittentField
