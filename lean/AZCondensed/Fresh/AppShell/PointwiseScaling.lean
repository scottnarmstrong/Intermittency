module

public import AZCondensed.Fresh.AppShell.PointLaw
public import AZCondensed.Fresh.AppShell.Dilation
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-! Rescaling the weak shell response and the law of its continuous representative.
Adapted from `AnomalousScaling/Prelim/Shell/ScaleLaw.lean`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

theorem map_normalized_shell_eq_zero (M : ABKModel d) (k : ℤ) :
    Measure.map (fun ω : ℤ → ShellField d ↦
      ShellField.rescale ((3 : ℝ) ^ (M.gamma * (k : ℝ)))⁻¹ ((3 : ℝ) ^ k) (ω k)) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure := by
  let a := (3 : ℝ) ^ (M.gamma * (k : ℝ))
  let r := (3 : ℝ) ^ k
  let R := ShellField.rescale (d := d) a⁻¹ r
  let S := ShellField.triadicScale (d := d) M.gamma k
  have hmR : Measurable R := (ShellField.continuous_rescale _ _).measurable
  have hmS : Measurable S := ShellField.measurable_triadicScale _ _
  have ha : a ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hr : r ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 3) _).ne'
  have hRS : R ∘ S = id := by
    funext j
    apply ShellField.ext
    intro x
    change a⁻¹ • (a • j (r⁻¹ • (r • x))) = j x
    rw [inv_smul_smul₀ hr, inv_smul_smul₀ ha]
  have hM : Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure =
      (Measure.map (fun ω : ℤ → ShellField d ↦ ω 0) M.P.toMeasure).map S := by
    simpa only [ShellField.shellMarginalLaw, ShellField.zeroShellLaw,
      ProbabilityMeasure.toMeasure_map] using
        congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
  change Measure.map (R ∘ fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure = _
  rw [← Measure.map_map hmR (ShellField.measurable_shellCoordinate k), hM,
    Measure.map_map hmR hmS, hRS, Measure.map_id]

variable [NeZero d]

/-- Dilation and multiplication of the pointwise field are compatible
with the same dilation and multiplication of its shell. -/
theorem one_shell_tensor_at_rescale (z : Vec d) (m k : ℤ) (c : ℝ)
    (j : ShellField d) (x : cube z m) :
    oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k)
      (ShellField.rescale c ((3 : ℝ) ^ k) j)
      ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩ =
      c • oneShellTensorAt z m j x := by
  let r := (3 : ℝ) ^ k
  let z' := (3 : ℝ) ^ (-k) • z
  let U := cube z' (m - k)
  let Q := cube z m
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hQ : Q = r • U := shell_cube_rescale z m k
  have hUo := (Model.cube_isDomain z' (m - k)).1
  let j' := ShellField.rescale c r j
  have hmap : Set.MapsTo (fun t : Vec d ↦ r • t) U Q := by
    intro t ht
    rw [hQ]
    exact Set.smul_mem_smul_set ht
  have hp := shell_quasiMeasurePreserving_dilation hr hQ
  ext i l
  let f (t : Vec d) := shrinkingAverageLimit (fun s ↦ oneShellTensor z' (m - k) j' s i l) t
  let g (t : Vec d) := shrinkingAverageLimit (fun s ↦ oneShellTensor z m j s i l) t
  have hf : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2
    ((continuous_apply l).comp
      ((continuous_apply i).comp (one_shell_tensor_at_continuous_ae_eq z' (m - k) j').1))
  have hg : ContinuousOn g Q := continuousOn_iff_continuous_domRestrict.2
    ((continuous_apply l).comp ((continuous_apply i).comp (one_shell_tensor_at_continuous_ae_eq z m j).1))
  have hg' : ContinuousOn (fun t : Vec d ↦ c * g (r • t)) U :=
    continuousOn_const.mul (hg.comp (continuous_const_smul r).continuousOn hmap)
  have he : f =ᵐ[volume.restrict U] fun t ↦ c * g (r • t) := by
    filter_upwards [ae_restrict_mem hUo.measurableSet,
      (one_shell_tensor_at_continuous_ae_eq z' (m - k) j').2,
      hp.ae (one_shell_tensor_at_continuous_ae_eq z m j).2,
      one_shell_gradient_rescale_ae z m k c j (Pi.single l 1)] with t ht htS htL hD
    have h₁ := congrFun (congrFun (htS ht) i) l
    have h₂ := congrFun (congrFun (htL (hmap ht)) i) l
    have h₃ := congrFun hD i
    change c * oneShellTensor z m j (r • t) i l = oneShellTensor z' (m - k) j' t i l at h₃
    change f t = c * g (r • t)
    exact h₁.trans (h₃.symm.trans (congrArg (c * ·) h₂.symm))
  have h := eqOn_of_continuousOn_of_ae_eq hUo hf hg' he (zpow_smul_mem_cube z m k x)
  change f ((3 : ℝ) ^ (-k) • x.1) = c * g (r • ((3 : ℝ) ^ (-k) • x.1)) at h
  rw [zpow_neg, smul_inv_smul₀ hr.ne'] at h
  rw [← zpow_neg] at h
  exact h

omit [NeZero d] in
/-- The two pushforwards are equal after any measurable readout of the supplying shell. -/
theorem map_normalized_shell_readout_eq {T : Type*} [MeasurableSpace T]
    (M : ABKModel d) (γ cstar : ℝ) (hM : IsShellModel M γ cstar) (k : ℤ)
    {F : ShellField d → T} (hF : Measurable F) :
    Measure.map (fun w : ℤ → ShellField d ↦
      F (ShellField.rescale ((3 : ℝ) ^ (-γ * (k : ℝ))) ((3 : ℝ) ^ k) (w k))) M.P.toMeasure =
      Measure.map (fun w : ℤ → ShellField d ↦ F (w 0)) M.P.toMeasure := by
  let R (w : ℤ → ShellField d) := ShellField.rescale ((3 : ℝ) ^ (-γ * (k : ℝ))) ((3 : ℝ) ^ k) (w k)
  have hR : Measurable R := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hLaw : Measure.map R M.P.toMeasure = Measure.map (fun w : ℤ → ShellField d ↦ w 0) M.P.toMeasure := by
    simpa only [R, hM.1, neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] using
      map_normalized_shell_eq_zero M k
  change Measure.map (F ∘ R) M.P.toMeasure = _
  rw [← Measure.map_map hF hR, hLaw, Measure.map_map hF (ShellField.measurable_shellCoordinate 0)]
  rfl

/-- Equation (4.6). The rescaled continuous one-shell field has the law of the zero-shell field on
the rescaled cube, indexed at the corresponding points. -/
theorem one_shell_tensor_scaling (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (z : Vec d) (m k : ℤ) :
    Measure.map (fun w : ℤ → ShellField d ↦ fun x : cube z m ↦
        (3 : ℝ) ^ (-γ * (k : ℝ)) • oneShellTensorAt z m (w k) x) M.P.toMeasure =
      Measure.map (fun w : ℤ → ShellField d ↦ fun x : cube z m ↦
        oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) (w 0)
          ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩) M.P.toMeasure := by
  let F (j : ShellField d) (x : cube z m) :=
    oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) j
      ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩
  have hm : Measurable F := Measurable.of_eval fun x ↦ measurable_one_shell_tensor_at _ _ _
  have h (w : ℤ → ShellField d) (x : cube z m) :=
    (one_shell_tensor_at_rescale z m k ((3 : ℝ) ^ (-γ * (k : ℝ))) (w k) x).symm
  exact (congrArg (fun G ↦ Measure.map G M.P.toMeasure) (funext fun w ↦ funext (h w))).trans
    (map_normalized_shell_readout_eq M γ cstar hM k hm)

/-- Lemma 4.2 (joint scaling). The fields on the two cubes rescale jointly because both use a single
input shell. -/
theorem one_shell_tensor_joint_scaling (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (z : Vec d) (m N k : ℤ) (_hkm : k ≤ m)
    (_hQ : cube z m ⊆ cube (0 : Vec d) N) :
    Measure.map (fun w : ℤ → ShellField d ↦
      ((fun x : cube (0 : Vec d) N ↦ (3 : ℝ) ^ (-γ * (k : ℝ)) • oneShellTensorAt 0 N (w k) x),
        (fun x : cube z m ↦ (3 : ℝ) ^ (-γ * (k : ℝ)) • oneShellTensorAt z m (w k) x))) M.P.toMeasure =
      Measure.map (fun w : ℤ → ShellField d ↦
        ((fun x : cube (0 : Vec d) N ↦ oneShellTensorAt ((3 : ℝ) ^ (-k) • (0 : Vec d)) (N - k) (w 0)
          ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube 0 N k x⟩),
          (fun x : cube z m ↦ oneShellTensorAt ((3 : ℝ) ^ (-k) • z) (m - k) (w 0)
            ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩))) M.P.toMeasure := by
  let F (w : Vec d) (l : ℤ) (j : ShellField d) (x : cube w l) :=
    oneShellTensorAt ((3 : ℝ) ^ (-k) • w) (l - k) j
      ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube w l k x⟩
  have hm (w : Vec d) (l : ℤ) : Measurable (F w l) :=
    Measurable.of_eval fun _ ↦ measurable_one_shell_tensor_at _ _ _
  have h (j : ShellField d) (w : Vec d) (l : ℤ) : (fun x : cube w l ↦
      (3 : ℝ) ^ (-γ * (k : ℝ)) • oneShellTensorAt w l j x) =
        F w l (ShellField.rescale ((3 : ℝ) ^ (-γ * (k : ℝ))) ((3 : ℝ) ^ k) j) := by
    funext x
    exact (one_shell_tensor_at_rescale w l k _ j x).symm
  exact (congrArg (fun G ↦ Measure.map G M.P.toMeasure)
    (funext fun w : ℤ → ShellField d ↦ Prod.ext (h (w k) 0 N) (h (w k) z m))).trans
    (map_normalized_shell_readout_eq M γ cstar hM k ((hm 0 N).prodMk (hm z m)))

end AZCondensed
