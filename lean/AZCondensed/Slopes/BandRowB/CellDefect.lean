module

public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.MeanControlReduction
import Algsuperdiff.Section5.Support.VecGauge

/-! The comparison-pair defect on the lower cell. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open scoped ENNReal BigOperators

namespace AZCondensed.Slopes

noncomputable section

private theorem band_volumeAverage_mul {d : ℕ} (V : Set (Vec d)) (b : ℝ) (u : Vec d → ℝ) :
    volumeAverage V (fun y ↦ b * u y) = b * volumeAverage V u := by
  rw [volumeAverage, volumeAverage, integral_const_mul]
  ring

/-- Oscillation scales by a nonnegative constant. -/
theorem band_oscillation_mul {d : ℕ} (V : Set (Vec d)) (j : ℤ)
    (b : ℝ) (hb : 0 ≤ b) (u : Vec d → ℝ) :
    oscillationScaled j V (fun y ↦ b * u y) = b * oscillationScaled j V u := by
  unfold oscillationScaled
  simp_rw [band_volumeAverage_mul, ← mul_sub, normalizedL2On_const_mul, abs_of_nonneg hb]
  ring

/-- The forcing defect depends only on the almost-everywhere class. -/
theorem band_sizeDelta_congr_ae {d : ℕ} (M : ABKModel d) (i : ℤ) {V : Set (Vec d)}
    {g g' : Vec d → Vec d} (h : g =ᵐ[volume.restrict V] g') :
    sizeDelta M i V g = sizeDelta M i V g' := by
  unfold sizeDelta holderHalfSeminorm
  simp only [show ∀ f, (f =ᵐ[volume.restrict V] g) ↔ (f =ᵐ[volume.restrict V] g') from
    fun _ ↦ ⟨(·.trans h), (·.trans h.symm)⟩]

/-- Positive scaling of an admissible forcing scales its defect. -/
theorem band_sizeDelta_smul_le {d : ℕ} (M : ABKModel d) (i : ℤ) (V : Set (Vec d))
    (a : ℝ) (ha : 0 < a) (g : Vec d → Vec d) :
    sizeDelta M i V (a • g) ≤ ENNReal.ofReal a * sizeDelta M i V g := by
  unfold sizeDelta
  rw [mul_left_comm (ENNReal.ofReal a)]
  refine mul_le_mul' le_rfl ?_
  unfold holderHalfSeminorm
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  simp_rw [ENNReal.mul_iInf_of_ne ha₀ ENNReal.ofReal_ne_top]
  refine le_iInf fun f ↦ le_iInf fun hf ↦ ?_
  refine (iInf₂_le (a • f) (hf.fun_comp (a • ·))).trans_eq ?_
  simp only [ENNReal.mul_iSup, Pi.smul_apply, ← smul_sub, Algsuperdiff.Section5.Support.vecNorm_smul,
    abs_of_pos ha, mul_div_assoc, ENNReal.ofReal_mul ha.le]

/-- The comparison cube lies inside the parent cube. -/
theorem band_cell_subset {d : ℕ} {j c : ℤ} {z : Vec d}
    (hj : j < c) (hz : z ∈ cube 0 (c - 2)) : cube z j ⊆ cube 0 c := by
  intro x hx
  rw [Prelim.mem_cube_iff_coord] at hx hz ⊢
  have h₁ : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ (c - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hc : (3 : ℝ) ^ c = 9 * (3 : ℝ) ^ (c - 2) := by
    conv_lhs => rw [show c = c - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    ring_nf
  have hc' : (3 : ℝ) ^ (c - 1) = 3 * (3 : ℝ) ^ (c - 2) := by
    conv_lhs => rw [show c - 1 = c - 2 + 1 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    ring_nf
  intro i
  calc
    |x i - (0 : Vec d) i| = |(x i - z i) + (z i - (0 : Vec d) i)| := by congr 1; ring
    _ ≤ |x i - z i| + |z i - (0 : Vec d) i| := abs_add_le _ _
    _ < _ := by linarith only [hx i, hz i, h₁, hc, hc', zpow_pos (by norm_num : (0 : ℝ) < 3) (c - 2)]

/-- Proposition 8.4 (cell defect bound). For the comparison of unit affine data, the child defect is
bounded by the two affine oscillations and the drift of the normalized upper solution. -/
theorem affine_comparison_cell_defect_le_of_inputs {d : ℕ} (hd : 2 ≤ d) (M : ABKModel d)
    (γ q : ℝ) (hγ : 0 < γ) (hγ₁ : γ < 1) (_hq : 1 ≤ q)
    (c j : ℤ) (hgap : blockLength γ ≤ c - j) (z : Vec d) (hz : z ∈ cube 0 (c - 2))
    (D : (ℤ → ShellField d) → ℝ)
    (e_max_drift :
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function (cube 0 c)) (g : VectorL2 (cube 0 c)),
        IsNormalizedPair M c (cube 0 c) (coeffField M.nu c ω) u g →
        let V := cube z j
        let K := fun x ↦ coeffField M.nu c ω x - coeffField M.nu j ω x
        let g' := fun x ↦ g x + (u x - volumeAverage V u.toFun) • skewFieldDiv K x
        sizeDelta M j V (fun x ↦ g' x - g x) ≤ ENNReal.ofReal (Real.sqrt (q * γ) * D ω)) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
      let V := cube z j
      let u := harmonicCubeFun M 0 c ω ξ
      let v := harmonicCubeFun M z j ω ξ
      let K := fun x ↦ coeffField M.nu c ω x - coeffField M.nu j ω x
      let g' := fun x ↦ (u x - volumeAverage V u) • skewFieldDiv K x
      ENNReal.ofReal (oscillationScaled j V (fun x ↦ u x - v x)) + sizeDelta M j V g' ≤
        ENNReal.ofReal (oscillationScaled j V (fun x ↦ u x - vecDot ξ x) +
          oscillationScaled j V (fun x ↦ v x - vecDot ξ x)) +
        ENNReal.ofReal (Real.sqrt d * Real.sqrt (q * γ) * D ω) := by
  have hh : 0 < blockLength γ :=
    Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  let V := cube z j
  let W := cube (0 : Vec d) c
  have hVW : V ⊆ W := band_cell_subset (by omega) hz
  have hW := Maximal.affine_cube_domain (0 : Vec d) c
  have hV := Maximal.affine_cube_domain z j
  let : NeZero d := ⟨by omega⟩
  let : IsFiniteMeasure (volumeMeasureOn W) := hW.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  let s := Real.sqrt d
  let b := s⁻¹
  have hs : 0 < s := by dsimp only [s]; positivity
  have hb : 0 < b := inv_pos.mpr hs
  filter_upwards [e_max_drift] with ω hD
  intro ξ hξ uV u v K g'
  let a := coeffField M.nu c ω
  let a' := coeffField M.nu j ω
  obtain ⟨w, hw, _, hweak⟩ := Maximal.affine_solution_rep hW
    ⟨(Model.cube_isDomain (0 : Vec d) c).1, (Model.cube_isDomain (0 : Vec d) c).2.1⟩ a
    (coeffField_isUniformlyElliptic M.nu_pos c ω (Model.cube_isDomain (0 : Vec d) c).2.1) ξ
  obtain ⟨w', hw', _, _⟩ := Maximal.affine_solution_rep hV
    ⟨(Model.cube_isDomain z j).1, (Model.cube_isDomain z j).2.1⟩ a'
    (coeffField_isUniformlyElliptic M.nu_pos j ω (Model.cube_isDomain z j).2.1) ξ
  let F := H1Function.affineOnIsSobolevRegularDomain hW.isSobolevRegularDomain ξ + w.toH1Function
  let F' := H1Function.affineOnIsSobolevRegularDomain hV.isSobolevRegularDomain ξ + w'.toH1Function
  have hFu : F.toFun =ᵐ[volume.restrict W] u := hw
  have hFuV := ae_restrict_of_ae_restrict_of_subset hVW hFu
  have hFv : F'.toFun =ᵐ[volume.restrict V] v := hw'
  have hgzero : (↑(0 : VectorL2 W) : Vec d → Vec d) =ᵐ[volume.restrict W] 0 :=
    Lp.coeFn_zero (Vec d) 2 (volume.restrict W)
  have hzero : sizeDelta M c W (↑(0 : VectorL2 W) : Vec d → Vec d) = 0 := by
    rw [band_sizeDelta_congr_ae M c hgzero]
    have he : holderHalfSeminorm W 0 = 0 := by
      apply le_antisymm _ zero_le
      unfold holderHalfSeminorm
      refine iInf_le_of_le 0 (iInf_le_of_le Filter.EventuallyEq.rfl ?_)
      simp [vecNorm]
    rw [sizeDelta, he, mul_zero]
  have hnorm : IsNormalizedPair M c W a (b • F) 0 := by
    constructor
    · intro φ
      have hleft : (fun x ↦ vecDot (matVecMul (a x) ((b • F).grad x)) (φ.toH1Function.grad x)) =
          fun x ↦ b * vecDot (matVecMul (a x) (F.grad x)) (φ.toH1Function.grad x) := by
        funext x
        rw [H1Function.smul_grad]
        change vecDot (matVecMul (a x) (b • F.grad x)) _ = _
        rw [matVecMul_smul, vecDot_smul_left]
      rw [hleft, integral_const_mul, hweak φ]
      have hright : (∫ x in W, vecDot ((0 : VectorL2 W) x) (φ.toH1Function.grad x)) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hgzero] with x hx
        rw [hx, Pi.zero_apply, vecDot_zero_left]
        rfl
      rw [hright]
      simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, mul_zero]
    · have hM := Maximal.affine_solution_maximum M ω 0 c ξ
      have hsize : normalizedSize M c W F 0 ≤ ENNReal.ofReal s :=
        (le_max_left _ _).trans ((hM.2 F hw).trans (ENNReal.ofReal_le_ofReal (by simpa only [hξ, mul_one] using hM.1)))
      unfold normalizedSize at hsize ⊢
      rw [hzero, add_zero] at hsize ⊢
      rw [H1Function.smul_toFun]
      change ENNReal.ofReal (oscillationScaled c W (fun x ↦ b * F x)) ≤ _
      rw [band_oscillation_mul W c b hb.le, ENNReal.ofReal_mul hb.le]
      exact (mul_le_mul' le_rfl hsize).trans_eq (by
        rw [← ENNReal.ofReal_mul hb.le, show b * s = 1 from inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one])
  have hdrift := hD (b • F) 0 hnorm
  have hav : volumeAverage V ((b • F).toFun) = b * volumeAverage V u := by
    rw [H1Function.smul_toFun]
    rw [band_volumeAverage_mul]
    congr 1
    unfold volumeAverage
    rw [integral_congr_ae hFuV]
  let g (x : Vec d) := (0 : VectorL2 W) x +
    ((b • F) x - volumeAverage V (b • F).toFun) • skewFieldDiv K x - (0 : VectorL2 W) x
  have hgf : g =ᵐ[volume.restrict V] b • g' := by
    filter_upwards [hFuV] with x hx
    dsimp only [g]
    rw [add_sub_cancel_left, show (b • F) x = b * F x from rfl, hav, hx]
    change (b * u x - b * volumeAverage V u) • skewFieldDiv K x =
      b • ((u x - volumeAverage V u) • skewFieldDiv K x)
    rw [← mul_sub, mul_smul]
  change sizeDelta M j V g ≤ _ at hdrift
  have hd' : sizeDelta M j V (b • g') ≤ _ := (band_sizeDelta_congr_ae M j hgf).symm.le.trans hdrift
  have hd'' : sizeDelta M j V g' ≤ ENNReal.ofReal (s * Real.sqrt (q * γ) * D ω) := by
    have hg : s • (b • g') = g' := by rw [← mul_smul, show s * b = 1 from mul_inv_cancel₀ hs.ne', one_smul]
    calc
      _ = sizeDelta M j V (s • (b • g')) := congrArg (sizeDelta M j V) hg.symm
      _ ≤ ENNReal.ofReal s * sizeDelta M j V (b • g') := band_sizeDelta_smul_le M j V s hs (b • g')
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal (Real.sqrt (q * γ) * D ω) :=
        mul_le_mul' le_rfl hd'
      _ = _ := by rw [← ENNReal.ofReal_mul hs.le]; congr 1; ring
  let ell := H1Function.affineOnIsSobolevRegularDomain hV.isSobolevRegularDomain ξ
  have hℓ : MemLp (vecDot ξ) 2 (volume.restrict V) := by
    have h : ell.toFun = vecDot ξ := funext (H1Function.affineOnIsSobolevRegularDomain_apply _ _)
    rw [← h]
    exact ell.memL2
  have hu : MemLp u 2 (volume.restrict V) := by
    have hmem : MemLp F.toFun 2 (volume.restrict W) := F.memL2
    exact (memLp_congr_ae hFuV).mp (hmem.mono_measure (Measure.restrict_mono hVW le_rfl))
  have hv : MemLp v 2 (volume.restrict V) :=
    (memLp_congr_ae hFv).mp F'.memL2
  let f := fun x ↦ u x - vecDot ξ x
  let f' := fun x ↦ v x - vecDot ξ x
  have hf : MemLp f 2 (volume.restrict V) := hu.sub hℓ
  have hf' : MemLp f' 2 (volume.restrict V) := hv.sub hℓ
  have hfI : IntegrableOn f V volume := hf.integrable (by norm_num)
  have hfI' : IntegrableOn f' V volume := hf'.integrable (by norm_num)
  have hosc : oscillationScaled j V (fun x ↦ u x - v x) ≤
      oscillationScaled j V f + oscillationScaled j V f' := by
    have he : (fun x ↦ u x - v x) = fun x ↦ f x - f' x := by funext x; dsimp only [f, f']; ring
    rw [he]
    simp only [oscillationScaled, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact oscillation_sub_le hfI hfI' (hf.sub (memLp_const _)) (hf'.sub (memLp_const _)).neg
  exact add_le_add (ENNReal.ofReal_le_ofReal hosc) hd''

end

end AZCondensed.Slopes
