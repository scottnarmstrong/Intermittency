module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.shellPotential
public import IntermittentField.Frozen.Defs.shellResponseC1
import IntermittentField.Second.MarkComp.Limit
import IntermittentField.Second.MarkB.Marks
import IntermittentField.Second.CompMom.Moments
import IntermittentField.Second.Law.Basic
import IntermittentField.Second.Meas.Basic
import AnomalousScaling.Model.Basic.Domains
import IntermittentField.Second.CompMom.Basic

/-! # The marked moment of a composition: the shells

Source: *The intermittent field*, `sections/10-second.tex:144-150`. The limit argument
`sccomp_limit` applied to `Z_N = (ψ^{[a]}·∇)ψ^{[b]}` and to the product `L_{k₀} L_{k₀+1}` of the
marks: the moments and the modulus of continuity of `Z_N` and the second moment of the marks are
bounded uniformly in `N`.
-/

public section

open MeasureTheory Filter Topology Set Homogenization Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling Matrix
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `(a, x) ↦ ψ(x), Dψ(x)` are measurable for a measurable family of shells. -/
private theorem sccomp_joint {α : Type*} [MeasurableSpace α] (k : ℕ) {g : α → ShellField d}
    (hg : Measurable g) :
    (Measurable fun r : α × Vec d ↦
        shellPotential (fun y ↦ g r.1 ((3 : ℝ) ^ k • y)) r.2) ∧
      Measurable fun r : α × Vec d ↦
        fderiv ℝ (shellPotential fun y ↦ g r.1 ((3 : ℝ) ^ k • y)) r.2 := by
  have hp : Measurable fun r : α × Vec d ↦ (g r.1, r.2) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  have h1 := (srmeas_joint (d := d) k).1.comp hp
  have h2 := (srmeas_joint (d := d) k).2.comp hp
  exact ⟨h1, h2⟩

/-- **Steps 3 and 4 of the proof of Theorem 3.15(c)** for the shells: if
`γ_N⁻¹ V_N → c (ψ^{[a]}·∇)ψ^{[b]}`, then
`γ_N⁻¹ E[⟨V_N ∘ Y_N, w⟩ L_{k₀} L_{k₀+1}] − c E[⟨(ψ^{[a]}·∇)ψ^{[b]}, w⟩ L_{k₀} L_{k₀+1}] → 0`. -/
theorem sccomp_shells (M : ℕ → ABKModel d) {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {cstar : ℝ} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (μ₀ : Measure (ShellField d)) (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (m : ℕ → ℤ) (k₀ a b : ℕ) (e e' i : Fin d) {xstar : Vec d} (hx : xstar ∈ cube (0 : Vec d) 0)
    {c : ℝ} (hc : 0 ≤ c) {w : Vec d → ℝ} (hw : Continuous w)
    (hw0 : ∀ x ∉ cube (0 : Vec d) (-2), w x = 0) {Θ : Type*} [MeasurableSpace Θ] (T : Measure Θ)
    [IsProbabilityMeasure T] {V : ℕ → (ℤ → ShellField d) × Θ → Vec d → Vec d}
    (hVm : ∀ N, Measurable fun r : ((ℤ → ShellField d) × Θ) × Vec d ↦ V N r.1 r.2)
    (hV1 : ∀ N q, ∀ x ∈ cube (0 : Vec d) 0, ‖V N q x‖ ≤ 1)
    {Y : ℕ → Θ → Vec d → Vec d} (hYm : ∀ N, Measurable fun r : Θ × Vec d ↦ Y N r.1 r.2)
    (hYD : ∀ N θ, MapsTo (Y N θ) (cube (0 : Vec d) 0) (cube (0 : Vec d) 0))
    {p : ℝ} (hp : 2 < p) {CY : ℝ} (hYp : ∀ N, ∫⁻ x in closedBall (0 : Vec d) (1 / 4),
      ∫⁻ θ, ‖Y N θ x - x‖ₑ ^ p ∂T ≤ ENNReal.ofReal (CY * γ N ^ (p / 2))) :
    let ψ : ℕ → ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun N k ω ↦
      shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)
    let L : ℕ → ℕ → (ℤ → ShellField d) → ℝ := fun N k ω ↦
      fderiv ℝ (shellResponseC1 fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y) *ᵥ
        Pi.single e 1) xstar (Pi.single e' 1)
    Tendsto (fun N ↦ ∫⁻ q, (⨆ x ∈ closedBall (0 : Vec d) (1 / 4),
        ‖(γ N)⁻¹ • V N q x - c • fderiv ℝ (ψ N a q.1) x (ψ N b q.1 x)‖ₑ) ^ 2
          ∂(M N).P.toMeasure.prod T) atTop (𝓝 0) →
    Tendsto (fun N ↦ (γ N)⁻¹ * (∫ q, (-∫ x in cube (0 : Vec d) 0, V N q (Y N q.2 x) i * w x) *
          (L N k₀ q.1 * L N (k₀ + 1) q.1) ∂(M N).P.toMeasure.prod T) -
        c * ∫ ω, (-∫ x in cube (0 : Vec d) 0, fderiv ℝ (ψ N a ω) x (ψ N b ω x) i * w x) *
          (L N k₀ ω * L N (k₀ + 1) ω) ∂(M N).P.toMeasure) atTop (𝓝 0) := by
  intro ψ L hS
  set K := closedBall (0 : Vec d) (1 / 4) with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKD : K ⊆ cube (0 : Vec d) 0 := sccomp_ball_subset
  have hD : IsOpen (cube (0 : Vec d) 0) := (Model.cube_isDomain (0 : Vec d) 0).1
  have hψ : ∀ N k ω, ψ N k ω =
      shellPotential fun y ↦ srlawShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y) := fun N k ω ↦
    congrArg shellPotential (funext fun _ ↦ (srlawShell_apply _ _ _ _ _).symm)
  have hψu : ∀ N k ω, ψ N k ω =
      shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y) := fun _ _ _ ↦ rfl
  clear_value ψ
  have hψ1 : ∀ N k ω, ContDiffOn ℝ 1 (ψ N k ω) (cube (0 : Vec d) 0) := fun N k ω ↦ by
    rw [hψ]
    exact srmeas_contDiffOn_potential ((srlawShell (γ N) (m N) k ω).contDiff_two.comp
      (contDiff_const_smul _))
  have hψd : ∀ N k ω, ∀ x ∈ K, DifferentiableAt ℝ (ψ N k ω) x := fun N k ω x hx ↦
    ((hψ1 N k ω).contDiffAt (hD.mem_nhds (hKD hx))).differentiableAt one_ne_zero
  have hjoint : ∀ N k, (Measurable fun r : (ℤ → ShellField d) × Vec d ↦ ψ N k r.1 r.2) ∧
      Measurable fun r : (ℤ → ShellField d) × Vec d ↦ fderiv ℝ (ψ N k r.1) r.2 := fun N k ↦ by
    simp only [hψ]
    exact sccomp_joint k (measurable_srlawShell (γ N) (m N) k)
  -- the norms of the potentials and the moduli of their derivatives
  set Q : ℕ → ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N k ω ↦ c1NormOn K (ψ N k ω) with hQ
  set O : ℝ → ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun η N ω ↦ srmeasModulus K (ψ N a ω) η with hO
  have hQm : ∀ N k, Measurable (Q N k) := fun N k ↦ by
    simp only [hQ, hψ]
    exact sbmom_measurable_c1Norm_shell (measurable_srlawShell (γ N) (m N) k) k hKD
  have hOm : ∀ η N, Measurable (O η N) := fun η N ↦ by
    simp only [hO, hψ]
    exact (srmeas_modulus a hKD η).comp (measurable_srlawShell (γ N) (m N) a)
  have hQ4 : ∀ k, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N, ∫⁻ ω, (Q N k ω ^ 2) ^ 2 ∂(M N).P.toMeasure ≤ C := by
    intro k
    obtain ⟨C, hC, h⟩ := sbmom_psi_moment M γ hM μ₀ hlaw m k hK hKD
      (r := 4) (by norm_num)
    refine ⟨C, hC, fun N ↦ ?_⟩
    simp only [ENNReal.rpow_ofNat, ← hψu] at h
    simp only [← pow_mul, Nat.reduceMul]
    exact h N
  obtain ⟨Ca, hCa, hQa⟩ := hQ4 a
  obtain ⟨Cb, hCb, hQb⟩ := hQ4 b
  have hQpt : ∀ N k ω, ∀ x ∈ K, ‖ψ N k ω x‖ₑ ≤ Q N k ω ∧ ‖fderiv ℝ (ψ N k ω) x‖ₑ ≤ Q N k ω :=
    fun N k ω x hx ↦ ⟨(le_iSup₂ (f := fun y (_ : y ∈ K) ↦ ‖ψ N k ω y‖ₑ) x hx).trans le_self_add,
      (le_iSup₂ (f := fun y (_ : y ∈ K) ↦ ‖fderiv ℝ (ψ N k ω) y‖ₑ) x hx).trans le_add_self⟩
  -- the marks
  have hLm : ∀ N k, Measurable (L N k) := fun N k ↦
    scgrad_measurable_mark (γ N) (m N) k _ hx _
  obtain ⟨CL, hCL, hLL⟩ := scgrad_marks_moment μ₀ (M 0) (hM 0) (hlaw 0) k₀ (k₀ + 1) e e' hx
  -- the modulus of `Z`
  have hW : Tendsto (fun t : ℝ × ℕ ↦ ∫⁻ ω, (O t.1 t.2 ω * Q t.2 b ω) ^ 2
      ∂(M t.2).P.toMeasure) ((𝓝[>] (0 : ℝ)).curry atTop) (𝓝 0) := by
    simp only [mul_pow]
    refine sccomp_tendsto_mul (fun t : ℝ × ℕ ↦ (M t.2).P.toMeasure)
      (fun (t : ℝ × ℕ) ω ↦ O t.1 t.2 ω ^ 2) (fun (t : ℝ × ℕ) ω ↦ Q t.2 b ω ^ 2)
      (fun t : ℝ × ℕ ↦ (hQm t.2 b).pow_const 2) hCb (fun t : ℝ × ℕ ↦ hQb t.2) ?_
    have h := sbmom_modulus_moment M γ hM μ₀ hlaw m a hK hKD (r := 4) (by norm_num)
    simp only [ENNReal.rpow_ofNat, ← hψu] at h
    have hfst : Tendsto Prod.fst ((𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ)) (𝓝 0) :=
      (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp hfst)
      (fun _ ↦ zero_le) fun t ↦ ?_
    simp only [← pow_mul, Nat.reduceMul]
    exact le_iSup (fun N ↦ ∫⁻ ω, O t.1 N ω ^ 4 ∂(M N).P.toMeasure) t.2
  refine sccomp_limit (fun N ↦ (M N).P.toMeasure) T hγ hγ0 hc hw hw0 i hVm hV1 hYm hYD hp hYp
    (Z := fun N ω x ↦ fderiv ℝ (ψ N a ω) x (ψ N b ω x))
    (LL := fun N ω ↦ L N k₀ ω * L N (k₀ + 1) ω)
    (B := fun N ω ↦ Q N a ω * Q N b ω)
    (W := fun η N ω ↦ O η N ω * Q N b ω)
    (fun N ↦ (hjoint N a).2.clm_apply (hjoint N b).1)
    (fun N ω ↦ ((hψ1 N a ω).continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply
      (hψ1 N b ω).continuousOn)
    (fun N ↦ (hLm N k₀).mul (hLm N (k₀ + 1))) (CL := CL) hCL
    (fun N ↦ by
      have h := hLL (M N) (γ N) cstar (hM N) (hlaw N) (m N)
      simp only [ENNReal.rpow_ofNat] at h
      exact h)
    (fun N ↦ (hQm N a).mul (hQm N b)) (CB := Ca + Cb) (ENNReal.add_ne_top.2 ⟨hCa, hCb⟩)
    (fun N ↦ ?_) (fun N ω x hx ↦ ?_) (fun η N ↦ (hOm η N).mul (hQm N b)) hW
    (fun η hη N ω x hx y hy hyx ↦ ?_) hS
  · refine le_trans (lintegral_mono fun ω ↦ ?_)
      ((lintegral_add_left (((hQm N a).pow_const 2).pow_const 2) _).trans_le
        (add_le_add (hQa N) (hQb N)))
    rw [mul_pow]
    simpa using sccomp_young (Q N a ω ^ 2) (Q N b ω ^ 2) one_ne_zero ENNReal.one_ne_top
  · exact ((fderiv ℝ (ψ N a ω) x).le_opENorm _).trans
      (mul_le_mul' (hQpt N a ω x hx).2 (hQpt N b ω x hx).1)
  · have hlip : ‖ψ N b ω y - ψ N b ω x‖ₑ ≤ Q N b ω * ENNReal.ofReal η := by
      by_cases htop : Q N b ω = ⊤
      · rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.2 hη).ne']
        exact le_top
      have h := (convex_closedBall (0 : Vec d) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
        (C := (Q N b ω).toReal) (hψd N b ω) (fun z hz ↦ by
          rw [← toReal_enorm]
          exact ENNReal.toReal_mono htop (hQpt N b ω z hz).2) hx hy
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left
        ((dist_eq_norm y x).symm.trans_le hyx) ENNReal.toReal_nonneg))).trans_eq ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
    have hsplit : fderiv ℝ (ψ N a ω) y (ψ N b ω y) - fderiv ℝ (ψ N a ω) x (ψ N b ω x) =
        (fderiv ℝ (ψ N a ω) y - fderiv ℝ (ψ N a ω) x) (ψ N b ω y) +
          fderiv ℝ (ψ N a ω) x (ψ N b ω y - ψ N b ω x) := by
      rw [_root_.sub_apply, map_sub]
      abel
    rw [hsplit]
    refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul' ?_ (hQpt N b ω y hy).1)
      exact le_iSup₂_of_le y hy (le_iSup₂_of_le x hx (le_iSup_of_le hyx le_rfl))
    · refine (ContinuousLinearMap.le_opENorm _ _).trans
        ((mul_le_mul' (hQpt N a ω x hx).2 hlip).trans_eq ?_)
      ring

end IntermittentField
