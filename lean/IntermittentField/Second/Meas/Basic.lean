module

public import IntermittentField.Frozen.Defs.shellPotential
import IntermittentField.Second.C1.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Measurability of the potentials, marks and moduli

`sections/10-second.tex:104`. For a shell `G` and `k ∈ ℕ` let `J_G(y) = G(3^k y)`,
`v_e = shellResponseC1 (J_G e)` and `ψ = shellPotential J_G`. The compact-open topology of
`ShellField d` controls the first derivative of `G` uniformly on compact sets, so the bound of Lemma
13.2(i) and linearity make `G ↦ v_e` continuous into `C¹(D)`. This gives the joint measurability of
`(G, x) ↦ ψ(x), Dψ(x)`, and the measurability in `G` of the marks `∂_v v_e(x)` and of the modulus of
continuity of `Dψ` on `K`.
-/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

private theorem srmeas_field_contDiff (G : ShellField d) (k : ℕ) :
    ContDiff ℝ 2 fun y ↦ G ((3 : ℝ) ^ k • y) :=
  G.contDiff_two.comp (contDiff_const_smul _)

/-- The `l`-th term of `∇·(J_G e)`, in terms of the stored derivative of the shell. -/
private theorem srmeas_entry (G : ShellField d) (k : ℕ) (e y : Vec d) (l : Fin d) :
    DifferentiableAt ℝ (fun z ↦ (G ((3 : ℝ) ^ k • z) *ᵥ e) l) y ∧
      fderiv ℝ (fun z ↦ (G ((3 : ℝ) ^ k • z) *ᵥ e) l) y (Pi.single l 1) =
        ∑ j, ((3 : ℝ) ^ k • ShellField.deriv G ((3 : ℝ) ^ k • y) (Pi.single l 1)) l j * e j := by
  have h : HasFDerivAt (fun z ↦ G ((3 : ℝ) ^ k • z))
      ((ShellField.deriv G ((3 : ℝ) ^ k • y)).comp
        ((3 : ℝ) ^ k • ContinuousLinearMap.id ℝ (Vec d))) y :=
    (G.hasFDerivAt _).comp y ((3 : ℝ) ^ k • ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h l) j).mul_const (e j)
  refine ⟨hs.differentiableAt, (congrArg (· (Pi.single l 1)) hs.fderiv).trans ?_⟩
  simp [mul_comm]
  rfl

private theorem srmeas_continuous_div (k : ℕ) (e : Vec d) :
    Continuous fun q : ShellField d × Vec d ↦
      ∑ l, fderiv ℝ (fun z ↦ (q.1 ((3 : ℝ) ^ k • z) *ᵥ e) l) q.2 (Pi.single l 1) := by
  simp only [fun (G : ShellField d) y l ↦ (srmeas_entry G k e y l).2]
  have h : Continuous fun q : ShellField d × Vec d ↦
      ShellField.deriv q.1 ((3 : ℝ) ^ k • q.2) :=
    (continuous_subtype_val.comp continuous_fst).snd.fst.eval ((continuous_const_smul ((3 : ℝ) ^ k)).comp continuous_snd)
  refine continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hl : Continuous fun q : ShellField d × Vec d ↦
      (3 : ℝ) ^ k • ShellField.deriv q.1 ((3 : ℝ) ^ k • q.2) (Pi.single l 1) :=
    (h.clm_apply continuous_const).const_smul ((3 : ℝ) ^ k)
  exact ((continuous_apply j).comp ((continuous_apply l).comp hl)).mul continuous_const

variable [NeZero d]

private theorem srmeas_differentiableAt {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) (e : Vec d)
    {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    DifferentiableAt ℝ (shellResponseC1 fun y ↦ J y *ᵥ e) x :=
  (((srone_spec hJ e).1.mono subset_closure).contDiffAt
    ((cube_isDomain (0 : Vec d) 0).1.mem_nhds hx)).differentiableAt one_ne_zero

/-- Uniform `C¹` continuity of `G ↦ v_e`. -/
private theorem srmeas_eventually (k : ℕ) (e : Vec d) (G₀ : ShellField d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G in 𝓝 G₀,
      (∀ x, |shellResponseC1 (fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) x -
          shellResponseC1 (fun y ↦ G₀ ((3 : ℝ) ^ k • y) *ᵥ e) x| ≤ ε) ∧
        ∀ x ∈ cube (0 : Vec d) 0,
          ‖fderiv ℝ (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) x -
            fderiv ℝ (shellResponseC1 fun y ↦ G₀ ((3 : ℝ) ^ k • y) *ᵥ e) x‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := srone_bound d
  have hF := srmeas_continuous_div k e
  have hnear : ∀ᶠ G in 𝓝 G₀, ∀ y ∈ closure (cube (0 : Vec d) 0),
      |(∑ l, fderiv ℝ (fun z ↦ (G ((3 : ℝ) ^ k • z) *ᵥ e) l) y (Pi.single l 1)) -
        ∑ l, fderiv ℝ (fun z ↦ (G₀ ((3 : ℝ) ^ k • z) *ᵥ e) l) y (Pi.single l 1)| < ε / C := by
    refine (cube_isDomain (0 : Vec d) 0).2.1.isCompact_closure.eventually_forall_of_forall_eventually
      fun y _ ↦ ?_
    have h := ((hF.sub (hF.comp (continuous_const.prodMk continuous_snd (f := fun _ ↦ G₀)))).abs
      ).tendsto (G₀, y)
    simp only [Pi.sub_apply, Function.comp_apply, sub_self, abs_zero] at h
    exact h.eventually (gt_mem_nhds (div_pos hε hC0))
  filter_upwards [hnear] with G hG
  have hJ := srmeas_field_contDiff G k
  have hJ₀ := srmeas_field_contDiff G₀ k
  have hsub : (shellResponseC1 fun y ↦ (G ((3 : ℝ) ^ k • y) - G₀ ((3 : ℝ) ^ k • y)) *ᵥ e) =
      (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) -
        shellResponseC1 fun y ↦ G₀ ((3 : ℝ) ^ k • y) *ᵥ e := by
    have h := srone_lin hJ hJ₀ e e (-1)
    simp only [neg_one_smul, ← sub_eq_add_neg, ← sub_mulVec] at h
    exact h
  have hb := hC _ (hJ.sub hJ₀) e (ε / C) fun y hy ↦ by
    refine le_of_eq_of_le (congrArg _ ?_) (hG y hy).le
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [sub_mulVec, Pi.sub_apply]
    rw [fderiv_fun_sub (srmeas_entry G k e y l).1 (srmeas_entry G₀ k e y l).1]
    rfl
  rw [mul_div_cancel₀ _ hC0.ne', hsub] at hb
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ cube (0 : Vec d) 0
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hb x hx)
    · rw [srone_zero_off hJ e hx, srone_zero_off hJ₀ e hx, sub_zero, abs_zero]
      exact hε.le
  · rw [← fderiv_sub (srmeas_differentiableAt hJ e hx) (srmeas_differentiableAt hJ₀ e hx)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hb x hx)

/-- `v_e` is continuous on all of `ℝ^d`: it is `C¹` on `D̄` and vanishes off `D`. -/
private theorem srmeas_continuous_response {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    Continuous (shellResponseC1 fun y ↦ J y *ᵥ e) := by
  rw [← continuousOn_univ]
  refine (((srone_spec hJ e).1.continuousOn).union_of_isClosed
    (continuousOn_const.congr fun x hx ↦ srone_zero_off hJ e hx) isClosed_closure
    (cube_isDomain (0 : Vec d) 0).1.isClosed_compl).mono fun x _ ↦ ?_
  exact (em (x ∈ cube (0 : Vec d) 0)).imp (fun h ↦ subset_closure h) id

/-- `(G, x) ↦ v_e(x)` is continuous on `ShellField d × ℝ^d`. -/
theorem srmeas_continuous_joint (k : ℕ) (e : Vec d) :
    Continuous fun q : ShellField d × Vec d ↦
      shellResponseC1 (fun y ↦ q.1 ((3 : ℝ) ^ k • y) *ᵥ e) q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h1 := (continuous_fst.tendsto q₀).eventually (srmeas_eventually k e q₀.1 (half_pos hε))
  have h2 := Metric.tendsto_nhds.1 (((srmeas_continuous_response
    (srmeas_field_contDiff q₀.1 k) e).comp continuous_snd).tendsto q₀) _ (half_pos hε)
  filter_upwards [h1, h2] with q hq1 hq2
  refine (dist_triangle _ (shellResponseC1 (fun y ↦ q₀.1 ((3 : ℝ) ^ k • y) *ᵥ e) q.2) _).trans_lt ?_
  rw [← add_halves ε]
  exact add_lt_add_of_le_of_lt (hq1.1 q.2) hq2

/-- The value `v_e(x)` is a measurable function of the shell. -/
theorem srmeas_value (k : ℕ) (e x : Vec d) :
    Measurable fun G : ShellField d ↦ shellResponseC1 (fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) x :=
  ((srmeas_continuous_joint k e).comp (continuous_id.prodMk continuous_const)).measurable

private theorem srmeas_continuous_fderiv (k : ℕ) (e : Vec d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    Continuous fun G : ShellField d ↦
      fderiv ℝ (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) x := by
  refine continuous_iff_continuousAt.2 fun G₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [srmeas_eventually k e G₀ (half_pos hε)] with G hG
  rw [dist_eq_norm]
  exact (hG.2 x hx).trans_lt (half_lt_self hε)

/-- The mark `∂_v v_e(x)`, `x ∈ D`, is a measurable function of the shell. -/
theorem srmeas_point (k : ℕ) (e : Vec d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) (v : Vec d) :
    Measurable fun G : ShellField d ↦
      fderiv ℝ (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e) x v :=
  ((srmeas_continuous_fderiv k e hx).clm_apply continuous_const).measurable

/-- `(G, x) ↦ Dv_e(x)` is jointly measurable. -/
theorem srmeas_joint_response (k : ℕ) (e : Vec d) :
    Measurable fun q : ShellField d × Vec d ↦
      fderiv ℝ (shellResponseC1 fun y ↦ q.1 ((3 : ℝ) ^ k • y) *ᵥ e) q.2 :=
  measurable_fderiv_with_param ℝ
    (f := fun (G : ShellField d) ↦ shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ e)
    (srmeas_continuous_joint k e)

/-- `(G, x) ↦ ψ(x)` and `(G, x) ↦ Dψ(x)` are jointly measurable. -/
theorem srmeas_joint (k : ℕ) :
    (Measurable fun q : ShellField d × Vec d ↦
        shellPotential (fun y ↦ q.1 ((3 : ℝ) ^ k • y)) q.2) ∧
      Measurable fun q : ShellField d × Vec d ↦
        fderiv ℝ (shellPotential fun y ↦ q.1 ((3 : ℝ) ^ k • y)) q.2 := by
  have h : Continuous fun q : ShellField d × Vec d ↦
      shellPotential (fun y ↦ q.1 ((3 : ℝ) ^ k • y)) q.2 :=
    continuous_pi fun a ↦ srmeas_continuous_joint k (Pi.single a 1)
  exact ⟨h.measurable, measurable_fderiv_with_param ℝ
    (f := fun (G : ShellField d) ↦ shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) h⟩

/-- The potential `ψ` of a `C²` matrix field is `C¹` in `D`. -/
theorem srmeas_contDiffOn_potential {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) :
    ContDiffOn ℝ 1 (shellPotential J) (cube (0 : Vec d) 0) :=
  contDiffOn_pi.2 fun a ↦ (srone_spec hJ (Pi.single a 1)).1.mono subset_closure

/-- `G ↦ Dψ(x)` is continuous for `x ∈ D`. -/
private theorem srmeas_continuous_fderiv_potential (k : ℕ) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    Continuous fun G : ShellField d ↦ fderiv ℝ (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) x := by
  refine continuous_clm_apply.2 fun v ↦ ?_
  have h (G : ShellField d) :
      fderiv ℝ (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) x v = fun a ↦
        fderiv ℝ (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) x v :=
    congrArg (· v) (fderiv_pi fun a ↦
      srmeas_differentiableAt (srmeas_field_contDiff G k) (Pi.single a 1) hx)
  simp only [h]
  exact continuous_pi fun a ↦
    (srmeas_continuous_fderiv k (Pi.single a 1) hx).clm_apply continuous_const

/-- The modulus of continuity of `Df` on `K`:
`sup {‖Df(x) − Df(y)‖ : x, y ∈ K, |x − y|_∞ ≤ δ}`. -/
@[expose] def srmeasModulus (K : Set (Vec d)) (f : Vec d → Vec d) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ K, ⨆ y ∈ K, ⨆ _ : dist x y ≤ δ, ‖fderiv ℝ f x - fderiv ℝ f y‖ₑ

/-- The modulus of continuity of `Dψ` on `K ⊆ D` is a measurable function of the shell. -/
theorem srmeas_modulus (k : ℕ) {K : Set (Vec d)} (hKD : K ⊆ cube (0 : Vec d) 0) (δ : ℝ) :
    Measurable fun G : ShellField d ↦
      srmeasModulus K (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) δ := by
  exact (lowerSemicontinuous_biSup fun x hx ↦ lowerSemicontinuous_biSup fun y hy ↦
    lowerSemicontinuous_iSup fun _ ↦
      ((srmeas_continuous_fderiv_potential k (hKD hx)).sub
        (srmeas_continuous_fderiv_potential k (hKD hy))).enorm.lowerSemicontinuous).measurable

/-- The modulus of continuity of `Dψ` on a compact `K ⊆ D` tends to `0` with `δ`. -/
theorem srmeas_modulus_tendsto {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) {K : Set (Vec d)}
    (hK : IsCompact K) (hKD : K ⊆ cube (0 : Vec d) 0) :
    Tendsto (srmeasModulus K (shellPotential J)) (𝓝 0) (𝓝 0) := by
  have hu := hK.uniformContinuousOn_of_continuous
    (((srmeas_contDiffOn_potential hJ).continuousOn_fderiv_of_isOpen
      (cube_isDomain (0 : Vec d) 0).1 le_rfl).mono hKD)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff_le.1 hu r (by exact_mod_cast hr0)
  filter_upwards [gt_mem_nhds hη] with δ hδ
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦ le_trans ?_ hr.le
  have := h x hx y hy (hxy.trans hδ.le)
  rw [dist_eq_norm, ← coe_nnnorm, NNReal.coe_le_coe] at this
  exact ENNReal.coe_le_coe.2 this

end

end IntermittentField
