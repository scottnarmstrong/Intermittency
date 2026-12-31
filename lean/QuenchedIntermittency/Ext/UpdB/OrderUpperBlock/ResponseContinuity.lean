module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.InnerBound
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Splitting
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The responses of a block are continuous in the shells

The slope, the excess and the oscillation of the zero-trace response to finitely many shells are
continuous functions of the shell sequence, for the product of the topologies of locally uniform
convergence with two derivatives. By linearity the difference of two responses solves the equation
with the difference of the forcings, and the energy estimate bounds its oscillation by the largest
difference of the shells on the cube. Used in Step 5f(b) of Section 11
(`sections/12-order.tex:233`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped Topology

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The difference of two zero-trace solutions solves with the difference of the forcings. -/
theorem isWeakSolution_sub {U : Set (Vec d)} {ψ ψ' : H10Function U} {g g' : Vec d → Vec d}
    (hg : MemVectorL2 U g) (hg' : MemVectorL2 U g')
    (h : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U ψ.toH1Function g)
    (h' : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U ψ'.toH1Function g') :
    IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U (ψ + (-1 : ℝ) • ψ').toH1Function
      (fun y ↦ g y + (-1 : ℝ) • g' y) := by
  intro η
  have hint {P : Vec d → Vec d} (hP : MemVectorL2 U P) :
      Integrable (fun y ↦ vecDot (P y) (η.toH1Function.grad y)) (volume.restrict U) :=
    LocalStability.locMeas_integrable_vecDot hP η.toH1Function.grad_memVectorL2
  have h₁ := h η
  have h₂ := h' η
  have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  simp only [hone] at h₁ h₂ ⊢
  change ∫ y in U, vecDot (ψ.toH1Function.grad y + (-1 : ℝ) • ψ'.toH1Function.grad y) _ = _
  simp only [vecDot_add_left, vecDot_smul_left]
  rw [integral_add (hint ψ.toH1Function.grad_memVectorL2)
      ((hint ψ'.toH1Function.grad_memVectorL2).const_mul _),
    integral_add (hint hg) ((hint hg').const_mul _), integral_const_mul, integral_const_mul, h₁, h₂]
  ring

/-- The difference of two responses oscillates at most by the difference of the shells. -/
theorem exists_shellResponse_sub_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ) (ω ω' : ℤ → ShellField d) (β : ℝ),
      0 < σ → 0 ≤ β →
      (∀ y ∈ cube x l, ∑ k ∈ I, matrixOperatorNorm (ω k y - ω' k y) ≤ σ * β) →
      ∀ i, cubeOscillation (cube x l) l (fun y ↦ (shellResponse σ x l I ω i).toH1Function.toFun y -
        (shellResponse σ x l I ω' i).toH1Function.toFun y) ≤ C * β := by
  obtain ⟨C, hC, h⟩ := exists_dirichlet_oscillation d
  refine ⟨C, hC, fun σ x l I ω ω' β hσ hβ hsize i ↦ ?_⟩
  have hg := memVectorL2_shells σ x l I ω i
  have hg' := memVectorL2_shells σ x l I ω' i
  have hsol := isWeakSolution_sub hg hg' (isWeakSolution_shellResponse σ x l I ω i)
    (isWeakSolution_shellResponse σ x l I ω' i)
  have h' := h x l 1 one_pos (fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i) +
      (-1 : ℝ) • σ⁻¹ • matVecMul (∑ k ∈ I, ω' k y) (basisVec i))
    (hg.add (hg'.const_smul (-1 : ℝ))) _
    (by simpa only [one_smul] using hsol)
  rw [inv_one, one_mul] at h'
  have e (y : Vec d) : σ⁻¹ • matVecMul (∑ k ∈ I, ω k y) (basisVec i) +
      (-1 : ℝ) • σ⁻¹ • matVecMul (∑ k ∈ I, ω' k y) (basisVec i) =
        σ⁻¹ • matVecMul (∑ k ∈ I, (ω k y - ω' k y)) (basisVec i) := by
    rw [smul_comm (-1 : ℝ), ← smul_add, neg_one_smul, ← sub_eq_add_neg, Finset.sum_sub_distrib]
    exact congrArg _ (Matrix.sub_mulVec _ _ _).symm
  have eψ : (fun y ↦ (shellResponse σ x l I ω i).toH1Function.toFun y -
      (shellResponse σ x l I ω' i).toH1Function.toFun y) =
        (shellResponse σ x l I ω i + (-1 : ℝ) • shellResponse σ x l I ω' i).toH1Function.toFun := by
    funext y
    change _ = _ + (-1 : ℝ) * _
    ring
  rw [eψ]
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [e]
  exact normalizedL2On_forcing_le x l I (fun k y ↦ ω k y - ω' k y) hσ hβ hsize i

private theorem eventually_shells_close (x : Vec d) (l : ℤ) (I : Finset ℤ) (ω₀ : ℤ → ShellField d)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ω in 𝓝 ω₀, ∀ y ∈ cube x l,
      ∑ k ∈ I, matrixOperatorNorm (ω k y - ω₀ k y) ≤ ε ∧
        ∑ k ∈ I, matrixOperatorNorm (ω₀ k y - ω k y) ≤ ε := by
  have hK : IsCompact (closure (cube x l)) := (cube_isDomain x l).2.1.isCompact_closure
  have hev : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
  have h₁ (k : ℤ) : Continuous fun p : (ℤ → ShellField d) × Vec d ↦ p.1 k p.2 :=
    hev.comp (f := fun p : (ℤ → ShellField d) × Vec d ↦ (p.1 k, p.2))
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)
  have h₂ (k : ℤ) : Continuous fun p : (ℤ → ShellField d) × Vec d ↦ ω₀ k p.2 :=
    hev.comp (f := fun p : (ℤ → ShellField d) × Vec d ↦ (ω₀ k, p.2))
      (continuous_const.prodMk continuous_snd)
  have hc : Continuous fun p : (ℤ → ShellField d) × Vec d ↦
      ∑ k ∈ I, matrixOperatorNorm (p.1 k p.2 - ω₀ k p.2) := continuous_finsetSum _ fun k _ ↦
    ShellField.continuous_matrixOperatorNorm.comp ((h₁ k).sub (h₂ k))
  have hc' : Continuous fun p : (ℤ → ShellField d) × Vec d ↦
      ∑ k ∈ I, matrixOperatorNorm (ω₀ k p.2 - p.1 k p.2) := continuous_finsetSum _ fun k _ ↦
    ShellField.continuous_matrixOperatorNorm.comp ((h₂ k).sub (h₁ k))
  have hz : matrixOperatorNorm (0 : Mat d) = 0 := by simp [matrixOperatorNorm]
  have h := hK.eventually_forall_of_forall_eventually (x₀ := ω₀) (P := fun ω y ↦
    ∑ k ∈ I, matrixOperatorNorm (ω k y - ω₀ k y) ≤ ε ∧
      ∑ k ∈ I, matrixOperatorNorm (ω₀ k y - ω k y) ≤ ε) fun y _ ↦ by
    refine ((hc.tendsto (ω₀, y)).eventually_le_const ?_).and
      ((hc'.tendsto (ω₀, y)).eventually_le_const ?_) <;>
    simpa only [sub_self, hz, Finset.sum_const_zero] using hε
  exact h.mono fun ω hω y hy ↦ hω y (subset_closure hy)

/-- The response converges in oscillation as the shells converge. -/
theorem tendsto_shellResponse_oscillation [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (l : ℤ)
    (I : Finset ℤ) (ω₀ : ℤ → ShellField d) (i : Fin d) :
    Filter.Tendsto (fun ω ↦
      cubeOscillation (cube x l) l (fun y ↦ (shellResponse σ x l I ω i).toH1Function.toFun y -
        (shellResponse σ x l I ω₀ i).toH1Function.toFun y) +
      cubeOscillation (cube x l) l (fun y ↦ (shellResponse σ x l I ω₀ i).toH1Function.toFun y -
        (shellResponse σ x l I ω i).toH1Function.toFun y)) (𝓝 ω₀) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_shellResponse_sub_oscillation_le d
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let β := ε / (4 * (C + 1))
  have hβ : 0 < β := by positivity
  have hCβ : C * β ≤ ε / 4 := by
    have : (C + 1) * β = ε / 4 := by
      dsimp only [β]
      field_simp
    linarith only [this, hβ]
  filter_upwards [eventually_shells_close x l I ω₀ (mul_pos hσ hβ)] with ω hω
  have h₁ := h σ x l I ω ω₀ β hσ hβ.le (fun y hy ↦ (hω y hy).1) i
  have h₂ := h σ x l I ω₀ ω β hσ hβ.le (fun y hy ↦ (hω y hy).2) i
  rw [dist_zero_right, Real.norm_of_nonneg (add_nonneg (oscillation_nonneg _ _ _)
    (oscillation_nonneg _ _ _))]
  linarith only [h₁, h₂, hCβ, hε]

private theorem continuousAt_of_le_add {X : Type*} [TopologicalSpace X] {F G : X → ℝ} {x : X}
    (hG : Filter.Tendsto G (𝓝 x) (𝓝 0)) (h : ∀ z, F z ≤ F x + G z ∧ F x ≤ F z + G z) :
    ContinuousAt F x := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ ?_) hG)
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith only [(h z).2]
  · linarith only [(h z).1]

/-- A functional which is Lipschitz for the oscillation is continuous along the responses. -/
private theorem continuous_readout_shellResponse [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (l : ℤ)
    (I : Finset ℤ) (i : Fin d) {Φ : (Vec d → ℝ) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hΦ : ∀ f g : Vec d → ℝ, MemLp f 2 (volume.restrict (cube x l)) →
      MemLp g 2 (volume.restrict (cube x l)) →
        Φ f ≤ Φ g + B * cubeOscillation (cube x l) l (f - g)) :
    Continuous fun ω : ℤ → ShellField d ↦ Φ (shellResponse σ x l I ω i).toH1Function.toFun := by
  refine continuous_iff_continuousAt.2 fun ω₀ ↦ ?_
  have ht := (tendsto_shellResponse_oscillation hσ x l I ω₀ i).const_mul B
  rw [mul_zero] at ht
  have hu (ω : ℤ → ShellField d) := (shellResponse σ x l I ω i).toH1Function.memL2
  exact continuousAt_of_le_add ht fun ω ↦
    ⟨(hΦ _ _ (hu ω) (hu ω₀)).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (oscillation_nonneg _ _ _)) hB) _),
    (hΦ _ _ (hu ω₀) (hu ω)).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (oscillation_nonneg _ _ _)) hB) _)⟩

/-- The slope of the response on a smaller cube is continuous in the shells. -/
theorem continuous_cubeSlope_shellResponse [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) {l v : ℤ}
    (hvl : v ≤ l) (I : Finset ℤ) (i : Fin d) : Continuous fun ω : ℤ → ShellField d ↦
      cubeSlope x v (shellResponse σ x l I ω i).toH1Function.toFun := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l - v by omega)
  refine continuous_pi fun j ↦ continuous_readout_shellResponse hσ x l I i
    (Φ := fun f ↦ cubeSlope x v f j) (B := 14 * ((3 : ℝ) ^ (d + 1)) ^ n) (by positivity)
    fun f g hf hg ↦ ?_
  have hsub := hf.sub hg
  have e := congrFun (cubeSlope_add (memLp_child hvl hg) (memLp_child hvl hsub)) j
  simp only [Pi.sub_apply, add_sub_cancel, Pi.add_apply] at e
  rw [e]
  refine add_le_add_right ((le_abs_self _).trans ((compare_abs_le_vecNorm _ j).trans
    ((vecNorm_cubeSlope_le (memLp_child hvl hsub)).trans ?_))) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (oscillation_child_le (n := n) (by omega) hsub) (by norm_num)

/-- The excess of the response on a smaller cube is continuous in the shells. -/
theorem continuous_cubeExcess_shellResponse [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) {l v : ℤ}
    (hvl : v ≤ l) (I : Finset ℤ) (i : Fin d) : Continuous fun ω : ℤ → ShellField d ↦
      cubeExcess x v (shellResponse σ x l I ω i).toH1Function.toFun := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l - v by omega)
  refine continuous_readout_shellResponse hσ x l I i (Φ := cubeExcess x v)
    (B := ((3 : ℝ) ^ (d + 1)) ^ n) (by positivity) fun f g hf hg ↦ ?_
  have h := cubeExcess_add_le (memLp_child hvl hg) (memLp_child hvl (hf.sub hg))
  simp only [Pi.sub_apply, add_sub_cancel] at h
  exact h.trans (add_le_add_right ((cubeExcess_le_oscillation _ _ _).trans
    (oscillation_child_le (n := n) (by omega) (hf.sub hg))) _)

/-- The oscillation of the sum of two responses is continuous in the shells. -/
theorem continuous_oscillation_shellResponse_add [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (l : ℤ)
    (I J : Finset ℤ) (i : Fin d) : Continuous fun ω : ℤ → ShellField d ↦
      cubeOscillation (cube x l) l fun y ↦ (shellResponse σ x l I ω i).toH1Function.toFun y +
        (shellResponse σ x l J ω i).toH1Function.toFun y := by
  let u (ω : ℤ → ShellField d) := (shellResponse σ x l I ω i).toH1Function.toFun
  let w (ω : ℤ → ShellField d) := (shellResponse σ x l J ω i).toH1Function.toFun
  have hu (ω : ℤ → ShellField d) : MemLp (u ω) 2 (volume.restrict (cube x l)) :=
    (shellResponse σ x l I ω i).toH1Function.memL2
  have hw (ω : ℤ → ShellField d) : MemLp (w ω) 2 (volume.restrict (cube x l)) :=
    (shellResponse σ x l J ω i).toH1Function.memL2
  refine continuous_iff_continuousAt.2 fun ω₀ ↦ ?_
  have ht := (tendsto_shellResponse_oscillation hσ x l I ω₀ i).add
    (tendsto_shellResponse_oscillation hσ x l J ω₀ i)
  rw [add_zero] at ht
  refine continuousAt_of_le_add ht fun ω ↦ ?_
  have key (ω ω' : ℤ → ShellField d) : cubeOscillation (cube x l) l (fun y ↦ u ω y + w ω y) ≤
      cubeOscillation (cube x l) l (fun y ↦ u ω' y + w ω' y) +
        (cubeOscillation (cube x l) l (fun y ↦ u ω y - u ω' y) +
          cubeOscillation (cube x l) l (fun y ↦ w ω y - w ω' y)) := by
    have hsu := (hu ω).sub (hu ω')
    have hsw := (hw ω).sub (hw ω')
    have h₁ := oscillation_add_le ((hu ω').add (hw ω')) (hsu.add hsw)
    have h₂ := oscillation_add_le hsu hsw
    have e : (fun y ↦ (u ω' + w ω') y + (u ω - u ω' + (w ω - w ω')) y) =
        fun y ↦ u ω y + w ω y := funext fun y ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [e] at h₁
    exact h₁.trans (add_le_add_right h₂ _)
  have hn := oscillation_nonneg (cube x l) l
  constructor
  · linarith only [key ω ω₀, hn fun y ↦ u ω₀ y - u ω y, hn fun y ↦ w ω₀ y - w ω y]
  · linarith only [key ω₀ ω, hn fun y ↦ u ω y - u ω₀ y, hn fun y ↦ w ω y - w ω₀ y]

end QuenchedIntermittency.OrderBlock
